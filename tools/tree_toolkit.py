#!/usr/bin/env python3
"""tree_toolkit.py - the one recipe book for the owner's family tree master GEDCOM.

Replaces the pile of one-off fix scripts. Standard jobs are chapters
(subcommands); anything not covered is refused, never improvised.

Safety measures (the owner's design, 2026-11-24):
  - Every mutating command rehearses first: --dry-run prints exactly what
    would change and writes nothing.
  - A real run refuses to start if the file already fails `check`.
  - The batch chapter runs several mutating chapters against ONE
    parse of the file (one health gate, one backup, one write),
    for passes that seat a whole family at a time.
  - A real run makes a timestamped backup before touching anything.
  - The change is built in a temp file, re-checked there, and the counts
    delta must match the announced change before the original is replaced.
    On any failure the original is left byte-identical (rollback by design).
  - seat-child refuses to move a child who already has different parents.
    move-child is delegated (the owner, 2026-12-04) and merge-person is
    delegated when every auto-merge criterion passes (2026-12-01,
    extended 2026-12-03); a merge outside those criteria is flagged
    to the owner first. The criteria bind the operator, not the code:
    the chapter cannot verify identity evidence. It refuses
    anything it cannot carry without silently dropping
    information.
  - remove-family, unlink-spouse and remove-person require
    --approved <case-id> (the owner, 2026-12-19); the case id is recorded
    in the run report and the backup label. A batch containing any
    of them requires it too, per gated line or once on the batch
    command. It is an audit trail, not a lock.
  - marry refuses inverted-looking husband/wife sex by default;
    --allow-same-sex is the explicit override for a same-sex couple
    and is recorded in the report. merge-person takes the same flag
    so a duplicate in such a family is not blocked by its slot check.
  - Declined 2026-12-19: a missing-HEAD health gate (the master has
    no HEAD, so the gate would refuse the master itself) and file
    locking around the write pipeline (single operator; the hash
    checks and pre-change backup cover the realistic case).
  - Removed record ids stay retired: remove-person and remove-family
    name the id in a dedicated NOTE record in the file itself, so
    next_id never reissues it even on a HEAD-less master. The note
    record travels with the file; a sidecar would not. An id whose
    sole mention sat in detail another chapter drops (unlink-spouse,
    set-fact, dedupe-event, rename, merge-person) is retired the
    same way, not only reserved for the rest of the batch.
  - Direct Python callers: mutating chapters expect the ids main()
    and batch hand them (normalize_args, then _resolve_args), so a
    bare "I1" is not normalized inside a chapter; report chapters
    normalize their own id argument.
  - dedupe-event (added 2026-12-19) removes duplicate DATE/PLAC
    lines under one event and repeated event blocks only when
    removal is provably no-loss: normally the duplicate's values
    are contained in the first block's, and a bare or weaker
    first line is instead dropped for a later sourced or fuller
    duplicate that contains it (a repeated block's header value
    must match exactly). A removed duplicate carries no
    subordinate lines, except a bare first line dropped for its
    identical sourced copy; anything else is a refusal, and
    every removed line is named in the report.
  - set-fact and set-family-fact clear an existing DATE or PLAC
    with a "-" side (the owner, 2026-12-19): "1880|-" sets the date
    and clears the place, "-|Paris" clears the date and sets the
    place, "-|-" clears both and leaves the event header with its
    notes and sources. The sentinel is refused where a new event
    is being created (add-person, marry): there is nothing there
    to clear, and an empty side stays a refusal everywhere, so a
    typo cannot silently delete a value.
  - Note text keeps the master's single-@ convention: no @@
    escaping (the owner, 2026-12-19, "ok leave it"). The master carries
    zero @@ and merge and retirement notes name ids with single @,
    which next_id scans; escaping only new notes would split the
    convention. A leading @ on a continuation line is still refused.

Usage: python3 tree_toolkit.py <command> <file> [args]   (see --help per command)
"""
import argparse, copy, errno, hashlib, os, re, shutil, sys, tempfile, time, unicodedata, uuid
from collections import Counter, defaultdict
from datetime import datetime

BACKUP_CAP = 15
__version__ = "1.0.0"


class ToolkitError(Exception):
    pass


def _reject_nul_path(path, label):
    """A NUL in a path argument makes open()/os.path raise a
    bare ValueError ("embedded null byte") that names no path;
    caught generically in main it was mislabelled as the GEDCOM
    file even when --from-file carried it. Refuse early, naming
    the argument that actually carries it. The repr keeps the
    NUL visible as \\x00 instead of a raw control byte."""
    if isinstance(path, (str, bytes, os.PathLike)) \
            and "\x00" in os.fsdecode(os.fspath(path)):
        raise ToolkitError(
            f"{label} {path!r} contains a NUL byte; "
            "that is not a path.")
# Leading blanks are spaces/tabs only: \s would also swallow
# Unicode line separators (\u2028 and friends) that _load
# deliberately does not split on, hiding them inside notes
LINE_RE = re.compile(r"^[ \t]*([0-9]+)[ \t]+(?:(@[^@]+@)[ \t]+)?(\S+)(?:[ \t](.*))?$")
# Xref boundary, one documented split: XREF_VALUE_RE is the broad
# GEDCOM pointer shape (any non-space, non-@ run between @s) and
# is the one shape for pointer classification, so the parser,
# health gate and removal scans cannot drift on what counts as a
# bare cross-reference value. The allocator shapes are narrower:
# a letters prefix plus a number is what next_id can reissue or
# retire, so ALLOC_* never matches a broad pointer like @I-1@.
# _xref_key is neither: it only normalizes case and exporter
# padding for comparison, it validates nothing.
XREF_VALUE_RE = re.compile(r"@[^@\s]+@")
ALLOC_XREF_RE = re.compile(r"@([A-Za-z]+)([0-9]+)@")
ALLOC_TOKEN_RE = re.compile(r"@[A-Za-z]+[0-9]+@")
# Name suffixes rename recognises in trailing NAME text and
# preserves as NSFX; any other trailing qualifier refuses, so
# prose is never minted into a structured suffix.
RECOGNISED_SUFFIXES = ("jr", "sr", "ii", "iii", "iv", "v",
                       "esq", "md", "phd")
POINTER_TAGS = {"FAMC", "FAMS", "HUSB", "WIFE", "CHIL"}
# Non-family pointer tags and the record type each must resolve
# to. One definition feeds both the parser's value stripping and
# the health gate, so adding a tag here cannot drift the two.
NON_FAMILY_POINTER_TYPES = {"SOUR": "SOUR", "REPO": "REPO",
                            "OBJE": "OBJE", "NOTE": "NOTE",
                            "SNOTE": "SNOTE",
                            "ALIA": "INDI", "ASSO": "INDI",
                            "SUBM": "SUBM", "SUBN": "SUBN"}
# Tags whose value is a cross-reference when it is shaped like one.
# Extra spaces around such a value ("1 FAMC  @F1@") are exporter
# noise, not a different pointer, so the parser strips them and
# every later comparison sees the bare xref. Inline text under
# NOTE or SOUR is not pointer-shaped and is left exactly as read.
POINTER_VALUE_TAGS = POINTER_TAGS | set(NON_FAMILY_POINTER_TYPES)
EVENT_TAGS = {"BIRT", "CHR", "DEAT", "BURI", "MARR"}
# Person events: EVENT_TAGS without the family event, one
# definition so dedupe, set-fact and merge cannot drift apart
PERSON_EVENT_TAGS = EVENT_TAGS - {"MARR"}
# Ordered form for messages and reports; defined with the set
# so no chapter depends on a later section having loaded
PERSON_EVENTS = tuple(sorted(
    PERSON_EVENT_TAGS, key=("BIRT", "CHR", "DEAT", "BURI").index))
# Family events whose detail may carry level-2 HUSB/WIFE age
# headers ("2 HUSB" then "3 AGE 30y"), not spouse pointers.
FAMILY_EVENT_TAGS = {"ANUL", "CENS", "DIV", "DIVF", "ENGA", "MARR",
                     "MARB", "MARC", "MARL", "MARS"}
MONTH_ABBR = ("JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG",
              "SEP", "OCT", "NOV", "DEC")
MONTHS = {m: i + 1 for i, m in enumerate(MONTH_ABBR)}
# February's 28 is never read: _days_in_month special-cases
# month 2 for the leap rules. The table stays the plain
# non-leap lengths so no reader takes 29 as the February length.
DAYS_IN_MONTH = (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
# One definition of where an audit finding's tail starts: the
# last colon before a known finding shape. _flag_key and
# _audit_tail both read it, so a new finding prefix cannot
# drift between new-flag detection and audit grouping.
_AUDIT_TAIL_RE = re.compile(
    r": (?=(?:impossible|unreadable|death before|baptism|"
    r"burial|lived|divorce|marriage|born|mother |father |"
    r"duplicate|multiple|"
    r"(?:BIRT|CHR|DEAT|BURI) date in the future))")


def _non_apostrophe_quotes(text):
    """Quote marks in text, apostrophes between alphanumerics
    (O'Brien) excluded: one definition for every parity count
    in _audit_tail_match, so the branches cannot drift."""
    return sum(1 for i, c in enumerate(text) if c == "'"
               and not (i and text[i - 1].isalnum()
                        and i + 1 < len(text)
                        and text[i + 1].isalnum()))


def _audit_tail_match(message):
    """The match where an audit finding's tail starts: the last
    colon before a known finding shape, except that a quoted
    date payload at the end of an impossible/unreadable finding
    is data, not a finding: a date value carrying ": born"
    inside its quotes must not steal the tail from the real
    ": impossible BIRT date '...'" before it."""
    tails = list(_AUDIT_TAIL_RE.finditer(message))
    if not tails:
        return None
    # A parent-age finding has a fixed shape ending the message;
    # a parent name carrying ": death before birth" must not
    # steal the tail from the real ": mother @I2@ ..." before it
    _pas = list(re.finditer(
        r": (?=(?:mother|father) @[^@\s]+@ .* was at "
        r"(?:least|most) about \d+ at the birth$)", message))
    # a surname-marked shaped tail before an unmarked
    # parent-age/duplicate phrase inside the second person's
    # name is the real finding ("/Doe/: born before mother
    # @I2@ Mum: mother @I9@ ... was at least about 60"):
    # the fake phrase must not steal it (review74)
    _shaped_pre = [tail for tail in tails if re.match(
        r": (?:(?:marriage|divorce) (?:before|after) "
        r"(?:birth|death) of @[^@\s]+@"
        r"|born before (?:mother|father) @[^@\s]+@"
        r"|born (?:after mother's death|over a year after "
        r"father's death) \(@[^@\s]+@)",
        message[tail.start():])]
    def _marked_at(m):
        return bool(re.search(r"/[^/]*/(?:\s+\S+)*\s*$",
                              message[:m.start()]))
    _shaped_first = bool(_shaped_pre and _marked_at(_shaped_pre[0])
                         and (not _pas or _shaped_pre[0].start()
                              < _pas[0].start()))
    if _pas and not _shaped_first:
        # a child's name can itself carry ": mother @I9@ ... was
        # at least about n at the birth" before the real finding,
        # and a parent's name can carry it after. The real colon
        # follows the child's surname markers ("/Doe/:" or
        # "/Doe/ Jr.:"), so the last surname-marked candidate
        # wins; with none marked, the earliest stands as before
        _marked = [m for m in _pas if re.search(
            r"/[^/]*/(?:\s+\S+)*\s*$", message[:m.start()])]
        # first marked, not last: the real colon follows the
        # child's surname, and a parent name carrying its own
        # fake parent-age phrase after that must not steal it.
        # (A child name carrying the phrase before its surname
        # leaves the fake unmarked, so it cannot win either.)
        # But a slashless child ("@I1@ John: mother @I2@ Mary
        # /Smith/: mother @I9@ ...") leaves the real colon
        # unmarked and the fake inside the parent's name marked
        # by the parent's surname. The fake-in-the-child-name
        # shape carries its whole "was at least about n at the
        # birth" before the child's surname markers; the real
        # slashless shape has no such phrase before the
        # parent's markers, it is still ahead in the finding.
        if _marked and _marked[0].start() != _pas[0].start() \
                and not re.search(
                    r"was at (?:least|most) about \d+ at the birth",
                    message[_pas[0].start():_marked[0].start()]):
            return _pas[0]
        return _marked[0] if _marked else _pas[0]
    # A quoted date value carrying its own ": impossible BIRT
    # date '...'" shape inside the quotes also fullmatches to
    # the end of the message, and so does a name carrying that
    # phrase before the real finding. Quote parity tells them
    # apart: a candidate inside the outer date quotes has an
    # odd number of quote marks before it, while the name
    # phrase's quotes are balanced before the real tail. The
    # last even-parity fullmatch is the real tail; with no
    # even candidate the earliest fullmatch stands. An
    # apostrophe between letters (O'Brien) is not a quote
    # mark for this count.
    # Findings naming a second person after the colon
    # (marriage/divorce of a spouse, born before a parent,
    # born after a parent's death): that person's name can
    # carry ": born" and steal tails[-1]. The real tail
    # matches the fuller shape with the second xref; a fake
    # of that shape inside the subject name sits before the
    # subject's surname markers, the real one after them.
    # a duplicate-id finding has a fixed shape ending the
    # message; the id value itself can carry ": born" or
    # ": multiple" and steal tails[-1] from the real colon.
    # The earliest duplicate colon is the real one: a fake
    # duplicate phrase inside the value sits after it
    _dup = [tail for tail in tails if re.match(
        r": duplicate (?:_UID|_FSFTID) .* "
        r"(?:repeated on|also on) @[^@\s]+@ "
        r"\(occurrence \d+\)$",
        message[tail.start():])]
    if _dup and not (_shaped_pre and _marked_at(_shaped_pre[0])
                     and _shaped_pre[0].start() < _dup[0].start()
                     and not _marked_at(_dup[0])):
        return _dup[0]
    _shaped = [tail for tail in tails if re.match(
        r": (?:(?:marriage|divorce) (?:before|after) "
        r"(?:birth|death) of @[^@\s]+@"
        r"|born before (?:mother|father) @[^@\s]+@"
        r"|born (?:after mother's death|over a year after "
        r"father's death) \(@[^@\s]+@)",
        message[tail.start():])]
    # a shaped phrase inside a quoted impossible/unreadable
    # date payload ("... date '30 FEB 1880: born before
    # mother @I2@'") is date text, not the finding: the
    # full date tail spans to the end of the message, so a
    # shaped candidate after its colon sits inside the
    # quotes and the full logic below decides. A shaped
    # candidate before any full date colon is untouched
    _full_pre = [tail for tail in tails if re.fullmatch(
        r": (?:impossible|unreadable) \w+ date '.*'"
        r"(?:; chronology not assessed)?",
        message[tail.start():], re.S)]
    # only a shaped candidate inside the date quotes is date
    # text: the segment from the full colon to it holds the
    # opening quote (odd count). A fake full phrase inside
    # the subject name closes its quotes before the real
    # shaped finding (even count) and must not cancel it
    def _inside_date_quotes(m):
        for fp in _full_pre:
            if fp.start() < m.start():
                seg = message[fp.start():m.start()]
                quotes = _non_apostrophe_quotes(seg)
                if quotes % 2 == 1:
                    return True
                # a clean impossible payload closed right before
                # the shaped colon ("... date '30 FEB 1880': born
                # before mother ...") is a fake phrase inside a
                # slashless subject name, not date text: a real
                # impossible payload carrying the shaped phrase
                # inside its quotes would not parse as the clean
                # impossible date the segment shows. The paired-
                # quote payload shape ("'30 FEB '80: born ...")
                # does not close before the colon, so it stays
                # inside below
                if re.fullmatch(
                        r": (?:impossible \w+ date '[^']*'"
                        r"(?:; chronology not assessed)?"
                        r"|unreadable \w+ date '[^']*'"
                        r"; chronology not assessed)",
                        seg):
                    continue
                # paired quotes inside the payload ("'30 FEB
                # '80: born before mother ...'") flip parity
                # back to even, but the candidate still sits
                # inside the full match's quoted span, which
                # runs to the message end. A fake full phrase
                # in the subject name is told apart by the
                # subject surname markers standing between it
                # and the real shaped finding; with no markers
                # between, the full date tail owns the rest
                if not re.search(r"/[^/]*/(?:\s+\S+)*\s*$",
                                 seg.rstrip(": ")):
                    return True
        return False
    if _shaped and _full_pre:
        _shaped = [m for m in _shaped
                   if not _inside_date_quotes(m)]
    if _shaped:
        # multi-word trailing qualifier ("/Doe/ the Elder:")
        # still marks the subject surname; one word only left
        # a fake shaped phrase inside that name winning. A
        # trailing space in the NAME value ("/Doe/ :") marks
        # it too: the marker patterns allow \s* before $
        _marked = [m for m in _shaped if re.search(
            r"/[^/]*/(?:\s+\S+)*\s*$", message[:m.start()])]
        # a family finding's first shaped colon follows the
        # bare record label ("@F1@:" / "FAM:"): it cannot sit
        # inside a subject name, and a fake shaped phrase in
        # the spouse's name after their surname markers and a
        # qualifier ("Mary /Smith/ Jr.: born before...") must
        # not steal it through the marked branch below
        if re.fullmatch(r"@[^@\s]+@|FAM|INDI",
                        message[:_shaped[0].start()]):
            return _shaped[0]
        if _marked:
            # slashless subject, second person named with a
            # given name before their surname markers
            # ("@I1@ John: born before mother @I2@ Mary
            # /Smith/: born before mother @I9@"): the markers
            # are the second person's, not the subject's, and
            # the earliest shaped colon is the real finding.
            # A fake shaped phrase inside the subject's given
            # name runs straight from its xref to the subject
            # surname markers with no given name between, so
            # only that shape lets the marked colon win. (The
            # mirror, a fake carrying a given name before the
            # subject surname, is structurally identical to
            # the slashless shape and cannot both win.)
            if _marked[0].start() != _shaped[0].start():
                _seg = message[_shaped[0].start():_marked[0].start()]
                _xm = re.search(r"@[^@\s]+@([^/]*)/[^/]*/"
                                r"((?:\s+\S+)*)\s*$", _seg)
                # a qualifier after the markers ("/Doe/ the
                # Elder:") is the subject's own trailing text,
                # the pinned fake-in-the-name shape; the
                # slashless shape's second-person surname sits
                # bare against the fake colon
                if _xm and _xm.group(1).strip() \
                        and not _xm.group(2).strip():
                    return _shaped[0]
            return _marked[0]
        # an unmarked shaped phrase inside the subject's given
        # name, before its surname markers and a later real
        # tail ("/Doe/: death before birth"), is name text,
        # not the finding; discard it and fall through
        # a family finding's prefix is just the record label
        # ("@F1@:" or "FAM:"), so its shaped phrase cannot sit
        # inside a subject name; the surname-colon after it is
        # the spouse's own name carrying a fake phrase, and
        # rejecting the real tail there hands it to tails[-1]
        _live = [m for m in _shaped
                 if not re.search(
                     r"/[^/]*/(?:\s+\S+)*: ", message[m.end():])]
        if _live:
            return _live[0]
    full = [tail for tail in tails if re.fullmatch(
        r": (?:impossible|unreadable) \w+ date '.*'"
        r"(?:; chronology not assessed)?",
        message[tail.start():], re.S)]
    # a surname-marked candidate is the real tail even when
    # an unmatched quote in the name breaks parity counting
    # (Kid 's: impossible ... 'foo' /Doe/: impossible ...):
    # the fake inside the name and a fake inside the quoted
    # date both sit before any surname marker at the colon
    _marked_full = [tail for tail in full if re.search(
        r"/[^/]*/(?:\s+\S+)*\s*$", message[:tail.start()])]
    if _marked_full:
        # slashless subject whose quoted date itself carries
        # /.../ and a fake finding ("@I1@ John: impossible
        # BIRT date '30 FEB /foo/ Jr.: impossible BIRT date
        # 'bar''"): the markers sit inside the open quote, so
        # the segment from the real colon to the marked fake
        # holds an odd number of quote marks. A fake inside
        # the subject name closes its quoted payload before
        # the subject surname markers (even count), and only
        # that shape lets the marked colon win.
        if _marked_full[-1].start() != full[0].start():
            _seg = message[full[0].start():_marked_full[-1].start()]
            if _non_apostrophe_quotes(_seg) % 2 == 1:
                return full[0]
        return _marked_full[-1]
    if len(full) > 1:
        # paired quotes in the payload ("date 'foo': unreadable
        # CHR date 'bar'") make the inner fake look even-parity;
        # the earliest full tail owns the quoted span to the
        # message end unless subject surname markers between it
        # and the later candidate mark it as name text
        _seg = message[full[0].start():full[-1].start()]
        # the clean-impossible-payload shape above, full against
        # full: a slashless name carrying ": impossible BIRT
        # date '30 FEB 1880'" before the real DEAT finding
        # closes its quotes before the real colon, so the
        # parity loop below picks the later tail. An unreadable
        # payload can carry anything, so its paired-quote shape
        # ("'foo': unreadable CHR date 'bar'") keeps the
        # earliest tail owning the span
        if re.fullmatch(
                r": (?:impossible \w+ date '[^']*'"
                r"(?:; chronology not assessed)?"
                r"|unreadable \w+ date '[^']*'"
                r"; chronology not assessed)",
                _seg) and _non_apostrophe_quotes(
                    message[:full[0].start()]) % 2 == 1:
            # slashless name with an unbalanced quote carrying a
            # clean forged impossible finding before the real
            # tail: parity is odd at both colons, so the parity
            # loop below would fall back to the forged prefix.
            # A genuine payload carrying that shape has even
            # parity before its colon and is untouched (review75)
            return full[-1]
        if not re.search(r"/[^/]*/(?:\s+\S+)*\s*$",
                         _seg.rstrip(": ")) and not re.fullmatch(
                             r": (?:impossible \w+ date '[^']*'"
                             r"(?:; chronology not assessed)?"
                             r"|unreadable \w+ date '[^']*'"
                             r"; chronology not assessed)",
                             _seg):
            return full[0]
    for tail in reversed(full):
        _pre = message[:tail.start()]
        _quotes = _non_apostrophe_quotes(_pre)
        if _quotes % 2 == 0:
            return tail
    return full[0] if full else tails[-1]
MAX_LINE_BYTES = 255
MAX_VALUE_BYTES = 240
# Tags the toolkit reads by exact uppercase name. A lowercase or
# mixed-case spelling ("1 famc @F1@") is invisible to every reader
# and reciprocal check, so it would dangle unseen: the health
# gate names it instead. Master scan 2026-12-19: all 32 distinct
# tags uppercase, zero non-uppercase, so this cannot refuse it.
RESERVED_TAGS = POINTER_TAGS | set(NON_FAMILY_POINTER_TYPES) | \
    EVENT_TAGS | FAMILY_EVENT_TAGS | {
        "HEAD", "TRLR", "INDI", "FAM", "NAME", "GIVN", "SURN",
        "NSFX", "NPFX", "SPFX", "CHAR", "SEX", "DATE", "PLAC", "NOTE", "CONT",
        "CONC", "CHAN", "TIME", "PAGE", "TYPE", "NICK", "AGE", "ADOP",
        "MAP", "LATI", "LONG", "PHRASE", "REFN", "RIN", "_UID",
        "_FSFTID"}


def _event_detail_exempt(block, lv, t, v, parent_tag):
    """The two valid event-detail shapes exempt from the level-1
    relationship-pointer rule, one definition for the health
    gate and the pointer classifier so they cannot drift: a
    level-2 FAMC under BIRT/CHR/ADOP naming that event's family,
    and a level-2 HUSB/WIFE age header under a family event,
    which carries no pointer value (an xref-shaped value there
    is not an age header)."""
    return (
        (block.type.upper() == "INDI" and lv == 2
         and t.upper() == "FAMC"
         and (parent_tag or "").upper() in ("BIRT", "CHR", "ADOP"))
        or (block.type.upper() == "FAM" and lv == 2
            and t.upper() in ("HUSB", "WIFE")
            and (parent_tag or "").upper() in FAMILY_EVENT_TAGS
            and not XREF_VALUE_RE.fullmatch(v.strip())))


def _gedcom_date(day):
    """A date as GEDCOM writes it: 5 MAY 1880."""
    return f"{day.day} {MONTH_ABBR[day.month - 1]} {day.year}"


def _is_control_char(c):
    """One definition of a character that cannot be written raw:
    C0/C1 controls and the Unicode line/paragraph separators.
    clean_value refuses them in operator text; merge sanitizes
    them out of loser facts it quotes into its note."""
    o = ord(c)
    return o < 32 or 127 <= o <= 159 or o in (0x2028, 0x2029)


# Terminal safety for printed untrusted GEDCOM text. This is a
# print-boundary mask only: the model, file writes and the data
# the read-only chapters return or group by keep the original
# text, so report semantics do not change. Terminated ANSI/OSC/
# DCS-style sequences (ESC and 8-bit C1 forms) go whole, or the
# payload ("[31m", a hyperlink target) would be left as noise;
# an unterminated sequence keeps its payload visible and inert
# with only the introducer masked, so one bad field cannot
# swallow the rest of a report the way a terminal would.
_TERMINAL_ESCAPE_RE = re.compile(
    r"\x1b\[[0-?]*[ -/]*[@-~]"                       # CSI
    r"|\x1b\][^\x07\x1b\x9c]*(?:\x07|\x1b\\|\x9c)"  # OSC
    r"|\x1b[PX^_][^\x1b\x9c]*(?:\x1b\\|\x9c)"       # DCS/SOS/PM/APC
    r"|\x1b[ -/]+[0-~]"                              # charset etc.
    r"|\x1b[@-Z\\^_`a-z{|}~]"                        # single-char ESC
    r"|\x9b[0-?]*[ -/]*[@-~]"                        # C1 CSI
    r"|\x9d[^\x07\x9c]*(?:\x07|\x9c)"                # C1 OSC
    r"|[\x90\x98\x9e\x9f][^\x9c\x1b]*(?:\x9c|\x1b\\)")
# Bidi embeddings, overrides, isolates and directional marks:
# invisible in the file, they reorder what the terminal shows.
_BIDI_CONTROL_CODEPOINTS = frozenset(
    (0x061c, 0x200e, 0x200f, 0x202a, 0x202b, 0x202c, 0x202d,
     0x202e, 0x2066, 0x2067, 0x2068, 0x2069))


def _terminal_safe(text):
    """Mask terminal controls in text about to be printed.

    ANSI escapes are stripped whole; remaining C0 controls
    (tab and newline excepted, so note layout survives), DEL,
    C1 controls, Unicode line/paragraph separators and bidi
    controls become U+FFFD, visible evidence of the tampering
    instead of a silent join of the surrounding words.
    Ordinary text, accents included, passes through unchanged.
    """
    text = _TERMINAL_ESCAPE_RE.sub("", text)
    return "".join(
        c if c in "\t\n" or (
            ord(c) >= 32 and not 127 <= ord(c) <= 159
            and ord(c) not in (0x2028, 0x2029)
            and ord(c) not in _BIDI_CONTROL_CODEPOINTS)
        else "\ufffd"
        for c in text)


def _xref_key(x):
    """Comparison key for a pointer value: exporter spaces and
    case are noise, the same reading has1 and the line-match
    helper already give. Raw .lower() comparisons in move and
    merge missed a spaced pointer a direct caller built."""
    return x.strip().lower() if isinstance(x, str) else x


def _norm_name(name):
    """Name comparison key: surname slashes out, whitespace folded,
    NFC so composed and decomposed accents match, casefold so
    sharp-s and friends fold the way lower() cannot."""
    return " ".join(unicodedata.normalize(
        "NFC", name.replace("/", " ")).split()).casefold()


# ---------- parsing ----------

def _parse_raw_line(raw):
    """One raw GEDCOM line as (level, xref, tag, value), value
    normalized the parser's way, or None when unparseable. One
    definition for the parser and verify_model's canonical
    form, so the two cannot drift on what a line says."""
    m = LINE_RE.match(raw)
    if not m:
        return None
    # canonical level token only: "01" or a 3-digit level is
    # not GEDCOM (levels run 0-99, no leading zero), and
    # int() alone let both pass hierarchy checks (review74).
    # Master scan 2026-12-23: level tokens 0-3 only.
    if len(m.group(1)) > 2 or (len(m.group(1)) == 2
                               and m.group(1)[0] == "0"):
        return None
    level, xref, tag, val = (int(m.group(1)), m.group(2),
                             m.group(3), m.group(4) or "")
    if not val.strip() and tag not in ("CONC", "CONT"):
        val = ""
    # a whitespace-only CONC/CONT payload is a word-boundary
    # space in an external file, not absence: collapsing it
    # glued the words it separated in notes and re-renders
    elif level >= 1 and tag in POINTER_VALUE_TAGS \
            and XREF_VALUE_RE.fullmatch(val.strip()):
        val = val.strip()
    return level, xref, tag, val


def _blank_owner_entry(lines, idx, anchor):
    """A blank anchor's owner record: the line, its anchor, its
    position, and the neighbouring line objects. The neighbours
    are what prove a replacement after an edit that also
    deletes or inserts lines before it and shifts its index:
    the replacement stands between the same neighbours, where
    a bare position equality read the shift as a deletion."""
    # the parent header too: a dead owner at the end of its
    # subtree (next neighbour None) plus an unrelated insert
    # of the same tag under a later header satisfied the
    # neighbour slot check and stole the blank; the parent
    # line object tells the two subtrees apart
    _parent = None
    for _j in range(idx - 1, -1, -1):
        if lines[_j][0] < lines[idx][0]:
            _parent = lines[_j]
            break
    return (lines[idx], anchor, idx,
            lines[idx - 1] if idx > 0 else None,
            lines[idx + 1] if idx + 1 < len(lines) else None,
            _parent)


class Block:
    """One level-0 record: header info plus its raw lines as tuples.
    Untouched blocks render from their original raw text (line endings
    are normalized to the file's first ending on write)
    (the master file contains blank lines the parser does not model);
    only blocks a chapter actually changed are re-rendered."""
    def __init__(self, xref, rtype):
        self.xref = xref          # '@I123@' or None
        self.type = rtype         # 'INDI', 'FAM', 'TRLR', ...
        self.lines = []           # list of [level, tag, value]
        self.raw = []             # original lines verbatim, incl. blanks
        # interior blank lines, anchored to the parsed line that
        # followed them: {(level, tag, occurrence): [blanks]}
        # occurrence counts lines of that level and tag, value
        # excluded, so editing the anchored line's value keeps its
        # blank instead of swallowing it on a dirty re-render.
        # The owner map remembers which line object each anchor
        # belongs to (holding a reference, so its id cannot be
        # reused): inserting a new line of the same level and tag
        # before the owner renumbers occurrences, and without the
        # owner the blank would jump to the inserted line.
        self.blanks = {}
        self._blank_owners = {}
        # how many lines of each anchored (level, tag) stood when
        # the anchor was last confirmed against a live owner: a
        # dead owner with the count down is a deletion (its blank
        # drops with it, never shifting onto the next line), a
        # dead owner with the count held is a replacement line in
        # its slot (the blank transfers to it)
        self._blank_key_counts = {}
        # line objects standing at the last confirmation, held
        # by reference so their ids cannot be reused: a blank
        # transfers only to a genuinely new line in the owner's
        # slot, never to a pre-existing line that shifted there
        # after a delete plus an unrelated insert elsewhere
        self._known_lines = []
        self.dirty = False

    def _prune_blank_owners(self):
        owners = self._blank_owners
        if not owners:
            self._known_lines = list(self.lines)
            return
        counts = {}
        at_anchor = {}
        for line in self.lines:
            key = (line[0], line[1])
            occ = counts.get(key, 0)
            counts[key] = occ + 1
            at_anchor[key + (occ,)] = line
        live = {id(ln) for ln in self.lines}
        positions = {id(ln): i for i, ln in enumerate(self.lines)}
        known_ids = {id(ln) for ln
                     in getattr(self, "_known_lines", [])}
        baselines = getattr(self, "_blank_key_counts", {})
        # read pre-edit baselines throughout: updating in place
        # lets a live owner lower the baseline before a dead
        # owner of the same key is judged, leaking its blank
        # onto the line that shifted into its occurrence
        new_baselines = dict(baselines)
        # a live owner may have shifted occurrence since its
        # anchor was recorded (an insert of the same tag before
        # it): its anchor must follow it, or a later replacement
        # of that owner is judged at the old occurrence, where
        # the inserted line stands, and the blank drops. Remap
        # blanks two-phase so two shifted owners cannot
        # overwrite each other's blank mid-move.
        _occ = {}
        _live_anchor = {}
        for line in self.lines:
            _k = (line[0], line[1])
            _o = _occ.get(_k, 0)
            _occ[_k] = _o + 1
            _live_anchor[id(line)] = _k + (_o,)
        _remapped = {}
        for _own in owners.values():
            if id(_own[0]) in live:
                _new_anchor = _live_anchor[id(_own[0])]
                if _new_anchor != _own[1] and _own[1] in self.blanks:
                    _remapped[_new_anchor] = self.blanks.pop(_own[1])
        kept = {}
        for _oid, _own in owners.items():
            owner, anchor = _own[0], _own[1]
            owner_pos = _own[2] if len(_own) > 2 else None
            key = anchor[:2]
            if id(owner) in live:
                # keyed by the owner's own id, not the map key a
                # direct caller may have filed it under; anchor
                # recomputed at its current occurrence (above)
                kept[id(owner)] = _blank_owner_entry(
                    self.lines, positions[id(owner)],
                    _live_anchor[id(owner)])
                new_baselines[key] = counts.get(key, 0)
                continue
            target = at_anchor.get(anchor)
            # count held alone cannot tell a replacement in the
            # owner's slot from a delete plus an unrelated insert
            # of the same tag elsewhere: the target must also
            # stand in the owner's slot, between the owner's
            # surviving neighbours (an edit that deletes an
            # earlier line and replaces this one shifts the
            # index, so position equality alone dropped the
            # blank). Legacy owners with no neighbours recorded
            # keep the position rule.
            if target is not None and len(_own) > 4:
                _tpos = positions[id(target)]
                _slot = all(
                    nb is None or id(nb) not in live
                    or (positions[id(nb)] < _tpos) == (side == 0)
                    for side, nb in enumerate(_own[3:5]))
                # a surviving parent header must still parent
                # the target: delete-plus-insert under a
                # different header is not a replacement, even
                # when the neighbour slot reads satisfied
                if _slot and len(_own) > 5 and _own[5] is not None \
                        and id(_own[5]) in live:
                    _tparent = None
                    for _j in range(_tpos - 1, -1, -1):
                        if self.lines[_j][0] < target[0]:
                            _tparent = self.lines[_j]
                            break
                    _slot = _tparent is _own[5]
            else:
                _slot = owner_pos is None or (
                    target is not None
                    and positions[id(target)] == owner_pos)
            # a proven slot (a surviving neighbour on the right
            # side, parent checked above) stands even when a
            # second line of the same key was deleted in the
            # same edit and the whole-block count dropped
            _slot_proven = len(_own) > 4 and _slot and any(
                nb is not None and id(nb) in live
                for nb in _own[3:5])
            if anchor in self.blanks and key in baselines \
                    and (counts.get(key, 0) >= baselines[key]
                         or _slot_proven) \
                    and target is not None \
                    and id(target) not in known_ids \
                    and _slot \
                    and id(target) not in kept:
                kept[id(target)] = _blank_owner_entry(
                    self.lines, positions[id(target)], anchor)
                new_baselines[key] = counts.get(key, 0)
            else:
                # deleted owner (or no baseline to prove a
                # replacement): the blank drops with its line
                # instead of leaking onto whichever line shifts
                # into its occurrence, CHAN stamp included
                self.blanks.pop(anchor, None)
        for _anchor, _blanks in _remapped.items():
            # a live owner's blanks win over a stale un-owned
            # entry already sitting at the shifted anchor
            self.blanks[_anchor] = _blanks
        self._blank_owners = kept
        self._blank_key_counts = new_baselines
        self._known_lines = list(self.lines)

    def touch(self):
        """Stamp CHAN last, dated today, dropping the old DATE subtree."""
        if self.type in ("HEAD", "TRLR"):
            return
        # touch mutates lines; render() trusts dirty to decide
        # between raw and re-render, so stamp implies dirty even
        # for a direct caller who never set it
        self.dirty = True
        # prune owners whose line a direct caller replaced or
        # removed outside touch/render: a stale entry holds the
        # dead line alive and its anchor claimed forever
        self._prune_blank_owners()
        chan = [i for i, (lv, t, _v) in enumerate(self.lines)
                if lv == 1 and t == "CHAN"]
        if not chan:
            # An orphaned blank anchor (its owner line deleted by
            # the edit, say a cleared BIRT DATE) must not leak
            # onto the fresh stamp: the new CHAN DATE lands on
            # the deleted line's occurrence and render would
            # emit the blank inside CHAN. Drop only unclaimed
            # anchors the stamp lines themselves will occupy;
            # a replacement line elsewhere still inherits its
            # predecessor's blank by occurrence, as render does.
            # owners were pruned to live lines just above
            claimed = {_own[1] for _own
                       in self._blank_owners.values()}
            for key in ((1, "CHAN"), (2, "DATE"), (3, "TIME")):
                occ = sum(1 for ln in self.lines
                          if (ln[0], ln[1]) == key)
                if key + (occ,) not in claimed:
                    self.blanks.pop(key + (occ,), None)
            now = datetime.now()
            dat = _gedcom_date(now.date())
            self.lines.extend([[1, "CHAN", ""], [2, "DATE", dat],
                               [3, "TIME", now.strftime("%H:%M:%S")]])
            # known lines confirm at touch, not only at the next
            # render: a direct caller who deletes or inserts a
            # line between touch and render must be judged
            # against the post-touch line set, stamp included
            self._known_lines = list(self.lines)
            return
        # Interior blanks are keyed by (level, tag, occurrence),
        # and relocating CHAN to the end renumbers occurrences:
        # a blank before a BIRT DATE after the old CHAN would land
        # before the new CHAN DATE, and vice versa. Track each
        # line's origin index through the move and re-anchor its
        # blanks to the same line in its new position. The fresh
        # DATE/TIME inherit the blanks of the stamp lines they
        # replace, and a folded extra CHAN header's blanks join
        # the kept header; blanks before genuinely deleted detail
        # drop with it, as elsewhere.
        old_blanks = {}
        seen = {}
        owners = self._blank_owners
        live = {id(ln) for ln in self.lines}
        claimed = {_own[1] for _own in owners.values()
                   if id(_own[0]) in live}
        for idx, line in enumerate(self.lines):
            lv, t, v = line
            key = (lv, t)
            occ = seen.get(key, 0)
            seen[key] = occ + 1
            own = owners.get(id(line))
            if own is not None and own[0] is line:
                if own[1] in self.blanks:
                    old_blanks[idx] = list(self.blanks[own[1]])
            elif key + (occ,) not in claimed and \
                    key + (occ,) in self.blanks:
                old_blanks[idx] = list(self.blanks[key + (occ,)])
        dropped = []  # (tag, origin) of replaced stamp lines
        kept = []

        def fold_chan_span(span, base):
            # DATE and any TIME (under DATE, or a stale level-2
            # sibling some exporters write) are replaced wholesale;
            # keeping an old TIME beside the new stamp would leave
            # two conflicting times on one CHAN. Every replaced
            # stamp line is recorded: a blank before that TIME
            # belongs to the fresh TIME, not to the deleted
            # subtree as a whole. Detail under the old DATE (a
            # NOTE, say) is not the stamp: keep it, relevelled
            # under CHAN. A deeper DATE or TIME under the stamp
            # is detail too, grouped under the fresh DATE or
            # TIME it belongs to: left in encounter order after
            # a promoted NOTE it either jumped levels (2 NOTE
            # then 4 TIME) or re-parented onto that NOTE. One
            # helper for the primary CHAN and folded extra CHAN
            # blocks, so they cannot drift.
            k = 1
            while k < len(span):
                e = _span_end(span, k, span[k][0])
                if span[k][1] in ("DATE", "TIME") \
                        and span[k][0] in (2, 3):
                    stamps = []
                    bump = bump_lv = 0
                    detail_group = detail_lv = None
                    other_lv = None
                    for m in range(k, e):
                        lv, t, v = span[m]
                        while stamps and stamps[-1][0] >= lv:
                            stamps.pop()
                        if bump_lv and lv <= bump_lv:
                            bump = bump_lv = 0
                        if other_lv is not None and lv <= other_lv:
                            other_lv = None
                        if lv == 2 and t in ("DATE", "TIME") or \
                                lv == 3 and t == "TIME" and stamps \
                                and stamps[-1] == (2, "DATE"):
                            # only the standard stamp drops: a
                            # level-3 DATE under the DATE, or a
                            # level-3 TIME under a level-2 TIME,
                            # is detail _chan_detail also keeps,
                            # grouped under the fresh stamp below
                            dropped.append((t, base + m))
                            stamps.append((lv, t))
                            detail_group = detail_lv = None
                            other_lv = None
                        elif stamps:
                            promoted = 2 + lv - stamps[-1][0] - 1 + bump
                            if other_lv is not None and lv > other_lv:
                                # detail under a NOTE (say) stays
                                # with that NOTE; a TIME nested
                                # there is not stamp detail and
                                # must not re-parent onto the
                                # fresh CHAN TIME
                                detail_group = detail_lv = None
                                group = None
                            elif detail_group and lv > detail_lv:
                                # nested under a detail DATE/TIME
                                # (a 4 TIME under a detail 3 DATE):
                                # it belongs to that detail line,
                                # not to the fresh stamp group its
                                # own tag names, or the pair splits
                                group = detail_group
                            elif t in ("DATE", "TIME"):
                                # detail, not the stamp: a DATE
                                # sits under the fresh DATE at
                                # level 3, a TIME under the fresh
                                # TIME at level 4, never beside
                                # either stamp line as a second
                                # DATE or TIME
                                _target = 4 if t == "TIME" else 3
                                if promoted < _target:
                                    bump += _target - promoted
                                    bump_lv = lv
                                    promoted = _target
                                detail_group, detail_lv = t, lv
                                group = t
                            else:
                                detail_group = detail_lv = None
                                other_lv = lv
                                group = None
                            kept.append((base + m,
                                         [promoted, t, v], group))
                        else:
                            kept.append((base + m, span[m], None))
                else:
                    kept.extend((base + m, span[m], None)
                                for m in range(k, e))
                k = e

        i = chan[0]
        j = _span_end(self.lines, i, 1)
        span = self.lines[i:j]
        kept.append((i, span[0], None))
        fold_chan_span(span, i)
        now = datetime.now()
        dat = _gedcom_date(now.date())
        # A record carries one CHAN. Extra CHAN blocks (an exporter
        # artifact) are folded into the fresh stamp: their DATE/TIME
        # are stale and go, any other detail line is kept, so no
        # second stale stamp trails the new one.
        rest, seen_chan = [], False
        k = 0
        while k < len(self.lines):
            if self.lines[k][0] == 1 and self.lines[k][1] == "CHAN":
                start = k
                k = _span_end(self.lines, k, 1)
                if seen_chan:
                    dropped.append(("CHAN", start))
                    fold_chan_span(self.lines[start:k], start)
                seen_chan = True
            else:
                rest.append((k, self.lines[k], None)); k += 1
        # stamp detail groups under its fresh stamp line,
        # before the ordinary CHAN detail, in encounter order
        _detail = {g: [e for e in kept[1:] if e[2] == g]
                   for g in ("DATE", "TIME")}
        _other = [e for e in kept[1:] if e[2] is None]
        kept = ([kept[0], (None, [2, "DATE", dat], None)]
                + _detail["DATE"]
                + [(None, [3, "TIME", now.strftime("%H:%M:%S")],
                    None)]
                + _detail["TIME"] + _other)
        final = rest + kept
        new_blanks = {}
        new_owners = {}
        seen = {}
        final_lines = [ln for _o, ln, _g in final]
        for _pos, (origin, line, _group) in enumerate(final):
            lv, t, v = line
            key = (lv, t)
            occ = seen.get(key, 0)
            seen[key] = occ + 1
            blanks = list(old_blanks.get(origin, [])) \
                if origin is not None else []
            if origin is None or origin == chan[0]:
                # the fresh stamp lines and the kept CHAN header
                # inherit blanks from the lines they replace
                for tag, do in dropped:
                    if tag == t:
                        blanks.extend(old_blanks.get(do, []))
            if blanks:
                new_blanks[key + (occ,)] = blanks
                new_owners[id(line)] = _blank_owner_entry(
                    final_lines, _pos,
                    key + (occ,))
        self.lines = final_lines
        self.blanks = new_blanks
        self._blank_owners = new_owners
        self._blank_key_counts = {
            anchor[:2]: sum(1 for ln in self.lines
                             if (ln[0], ln[1]) == anchor[:2])
            for anchor in new_blanks}
        self._known_lines = list(self.lines)

    def render(self):
        if not self.dirty and self.raw:
            return list(self.raw)
        out = []
        seen = {}
        # anchors whose owner line still stands in this record:
        # an inserted line of the same level and tag that lands
        # on the owner's old occurrence must not steal its blank,
        # while a replacement line (the owner gone, a new line in
        # its slot) still inherits by occurrence
        # same prune as touch: a deleted line's blank drops with
        # it, a replacement line inherits, and a dead owner entry
        # must not accumulate across direct-caller edits
        self._prune_blank_owners()
        owners = self._blank_owners
        line_ids = {id(ln) for ln in self.lines}
        claimed = {_own[1] for _own in owners.values()
                   if id(_own[0]) in line_ids}
        for line in self.lines:
            level, tag, val = line
            key = (level, tag)
            occ = seen.get(key, 0)
            seen[key] = occ + 1
            anchor = key + (occ,)
            own = owners.get(id(line))
            if own is not None and own[0] is line:
                out.extend(self.blanks.get(own[1], []))
            elif anchor not in claimed:
                out.extend(self.blanks.get(anchor, []))
            if level == 0 and self.xref:
                out.append(f"0 {self.xref} {tag}" + (f" {val}" if val else ""))
            else:
                out.append(f"{level} {tag}" + (f" {val}" if val else ""))
        if self.raw:
            i = len(self.raw)
            while i > 0 and not self.raw[i - 1].strip(" \t"):
                i -= 1
            out.extend(self.raw[i:])
        return out

    def get1(self, tag):
        return [v for lv, t, v in self.lines if lv == 1 and t == tag]

    def has1(self, tag, value=None):
        # pointer values compare stripped and case-insensitively:
        # the parser strips exporter spaces, and a direct caller
        # building lines by hand gets the same resilience
        return any(lv == 1 and t == tag and (
            value is None or v == value
            or (tag == "SEX" and isinstance(value, str)
                and v.strip().upper() == value.strip().upper())
            or (isinstance(value, str)
                and value.strip().startswith("@")
                and _xref_key(v) == _xref_key(value)))
            for lv, t, v in self.lines)


def _last_issued(head, prefix):
    """HEAD high-water mark for a prefix: _LAST<prefix> is the last
    id issued, _NEXT<prefix> the next one to issue (so last issued
    is one less; treating _NEXT as _LAST would skip an id forever).
    Returns the highest last-issued number, or None."""
    prefix = str(prefix).upper()
    # read case-insensitively: a lowercase _lasti mark is a
    # health-gate problem, but a direct next_id caller must not
    # reissue the id it was preserving (review76)
    vals = []
    for lv, t, v in head.lines:
        if lv != 1 or not re.fullmatch(r"[0-9]+", v.strip()):
            continue
        if t.upper() == f"_LAST{prefix}":
            vals.append(int(v))
        elif t.upper() == f"_NEXT{prefix}" and int(v) > 0:
            vals.append(int(v) - 1)
    return max(vals) if vals else None


def _record_last_issued(head, prefix, value):
    """Write _LAST<prefix> = max(existing mark, value), dropping
    any _NEXT<prefix> it supersedes."""
    prefix = str(prefix).upper()
    if value < 1:
        return  # ids start at 1; a 0 mark is no mark
    old = _last_issued(head, prefix)
    # repeated passes (add_block, then the post-op seed) must not
    # rewrite HEAD, move the mark line, or dirty the record when
    # the standing mark already covers the value
    _marks = (f"_LAST{prefix}", f"_NEXT{prefix}")
    # _last_issued reads marks case-insensitively, so dropping
    # must too: a lowercase _lasti/_nexti left behind beside the
    # fresh mark would resurrect the superseded value on the
    # next read (direct callers; CLI health gate refuses them)
    _present = [(t, v) for lv, t, v in head.lines
                if lv == 1 and t.upper() in _marks]
    if old is not None and old >= value and \
            _present == [(f"_LAST{prefix}", str(old))]:
        return
    # detail under a superseded mark is not the mark: keep it
    # under the fresh mark instead of dropping it with the line
    detail = []
    kept = []
    i = 0
    while i < len(head.lines):
        lv, t, v = head.lines[i]
        if lv == 1 and t.upper() in _marks:
            j = _span_end(head.lines, i, 1)
            detail.extend(list(ln) for ln in head.lines[i + 1:j])
            i = j
        else:
            kept.append(head.lines[i])
            i += 1
    head.lines = kept
    head.lines.append([1, f"_LAST{prefix}",
                       str(max(value, old or 0))])
    head.lines.extend(detail)
    head.dirty = True


def _folded_line_texts(lines, cont_join=None):
    """(tag, text) per logical line with CONC payloads glued back
    onto the line they continue. CONT starts a new logical line
    unless cont_join is given, in which case its payload joins
    the previous text with that separator. One folding rule for
    every scanner that reads note text (next_id, merge-note
    retirement; free-text refs folds its classified lines by
    this same rule), so a wrapped xref cannot be seen by one
    and missed by another."""
    entries = []
    for _lv, t, v in lines:
        if t == "CONC" and entries:
            entries[-1][1] += v
        elif t == "CONT" and cont_join is not None and entries:
            entries[-1][1] += cont_join + v
        else:
            entries.append([t, v])
    return [(t, v) for t, v in entries]


def _span_end(lines, start, level, end=None):
    """End index (exclusive) of the subtree under lines[start],
    whose own level is `level`: the first later line at that
    level or shallower, bounded by `end`."""
    j = start + 1
    limit = len(lines) if end is None else end
    while j < limit and lines[j][0] > level:
        j += 1
    return j


class Gedcom:
    def __init__(self, path):
        self.path = path
        # newline="" disables universal-newline translation, so a CRLF
        # file stays CRLF; the BOM is detected and re-emitted on render.
        with open(path, encoding="utf-8", errors="strict", newline="") as f:
            text = f.read()
        self._load(text)

    @classmethod
    def from_text(cls, text, path="<memory>"):
        obj = cls.__new__(cls)
        obj.path = path
        obj._load(text)
        return obj

    def _load(self, text):
        self._by_id_lower = None
        self._next_cache = {}
        # canonical raw lines of blocks a chapter removed while
        # relocating their lines onto a survivor (merge), for
        # verify_model's over-long line pool
        self._relocated_raw_lines = []
        # (source block, canonical line) relocated while the
        # source stays in the file (move-child): credited only
        # once the source block itself leaves, or its raw pool
        # entry and this credit would double-count one line
        self._relocated_from_source = []
        self.bom = text.startswith("\ufeff")
        if self.bom:
            text = text[1:]
        # Split on real line endings only: str.splitlines() would also
        # split on U+2028, \x0b, \x85 and friends inside notes.
        endings = re.findall(r"\r\n|\r|\n", text)
        self.newline = endings[0] if endings else "\n"
        # render joins with the first ending; a mixed-ending file
        # would otherwise be normalized silently on any write
        self.mixed_newlines = len(set(endings)) > 1
        self.trailing_newline = text.endswith(("\n", "\r"))
        raw_lines = re.split(r"\r\n|\r|\n", text)
        if raw_lines and raw_lines[-1] == "":
            raw_lines.pop()
        self.blocks = []
        self.by_id = {}
        seen_lower = set()
        self.preamble = []
        cur = None
        pending_blanks = []
        line_counts = {}
        for raw in raw_lines:
            # blank means spaces/tabs only, matching LINE_RE: a
            # line holding only a Unicode separator is content
            # the parser must refuse, not a blank to swallow
            if not raw.strip(" \t") and cur is not None:
                pending_blanks.append(raw)
            if raw.strip(" \t"):
                parsed = _parse_raw_line(raw)
                if parsed is None:
                    raise ValueError(f"Unparseable line: {raw!r}")
                level, xref, tag, val = parsed
                if xref and level != 0:
                    raise ValueError(
                        f"Cross-reference {xref} on a level-{level} "
                        f"line: {raw!r}")
                if level == 0:
                    line_counts = {}
                    cur = Block(xref, tag)
                    self.blocks.append(cur)
                    if xref:
                        # case-variant duplicates (@I01@ / @i01@)
                        # are duplicates; the seen set keeps this
                        # linear on a 72k-record master instead of
                        # rebuilding a set per record
                        if xref.lower() in seen_lower:
                            raise ValueError(f"Duplicate record id {xref}")
                        seen_lower.add(xref.lower())
                        self.by_id[xref] = cur
                if cur is None:
                    raise ValueError("Content before first level-0 record")
                line = [level, tag, val]
                if pending_blanks and level != 0:
                    # interior blanks: anchor to this line so a
                    # dirty re-render puts them back (trailing
                    # blanks before the next record are already
                    # kept from raw in render)
                    occ = line_counts.get((level, tag), 0)
                    cur.blanks[(level, tag, occ)] = pending_blanks
                    cur._blank_owners[id(line)] = \
                        (line, (level, tag, occ), len(cur.lines))
                pending_blanks = []
                line_counts[(level, tag)] = \
                    line_counts.get((level, tag), 0) + 1
                cur.lines.append(line)
            if cur is not None:
                cur.raw.append(raw)
            else:
                # blank lines before the first record: kept so a write
                # does not silently swallow them
                self.preamble.append(raw)
        for block in self.blocks:
            # owners were recorded before their next neighbour
            # existed; confirm the full entry against the
            # finished line list
            _pos = {id(ln): i for i, ln in enumerate(block.lines)}
            block._blank_owners = {
                oid: _blank_owner_entry(block.lines, _pos[id(own[0])],
                                        own[1])
                for oid, own in block._blank_owners.items()
                if id(own[0]) in _pos}
            block._known_lines = list(block.lines)
            block._blank_key_counts = {
                anchor[:2]: sum(1 for ln in block.lines
                                 if (ln[0], ln[1]) == anchor[:2])
                for anchor in block.blanks}

    def resolve(self, xref):
        # by_id is maintained through add_block/forget; a direct
        # caller swapping keys in by_id itself (same length, new
        # id) is outside that contract, and detecting it would
        # mean rescanning every record on each resolve miss
        # a missing id (a direct caller passing None) resolves to
        # itself, so by_id.get(resolve(x)) is a clean miss instead
        # of an AttributeError on xref.lower()
        if not isinstance(xref, str):
            return xref
        # exporter padding around a pointer is not part of the id;
        # has1/_xref_key already strip, resolve must agree
        xref = xref.strip()
        if xref in self.by_id:
            return xref
        lower = getattr(self, "_by_id_lower", None)
        if lower is None or len(lower) != len(self.by_id):
            lower = self._by_id_lower = {k.lower(): k for k in self.by_id}
        canonical = lower.get(xref.lower(), xref)
        if xref.lower() in lower and canonical not in self.by_id:
            # a direct caller renamed a by_id key's casing without
            # forget(): the length guard cannot see it, but the
            # stale canonical target can, so rebuild once
            lower = self._by_id_lower = {k.lower(): k for k in self.by_id}
            canonical = lower.get(xref.lower(), xref)
        return canonical

    def forget(self, xref):
        """Drop a deleted record from the id indexes in place.
        Clearing _by_id_lower instead would force the next resolve()
        to rebuild it over every record in the file."""
        if isinstance(xref, str):
            xref = self.resolve(xref)
        self.by_id.pop(xref, None)
        lower = getattr(self, "_by_id_lower", None)
        if lower is not None and isinstance(xref, str):
            lower.pop(xref.lower(), None)

    def head_block(self):
        return next((b for b in self.blocks if b.type == "HEAD"), None)

    def counts(self):
        indi = sum(1 for b in self.blocks if b.type == "INDI")
        fam = sum(1 for b in self.blocks if b.type == "FAM")
        return indi, fam

    def _seed_next_cache(self, prefix):
        # prefix reaches a regex below: validate it here, not
        # only in next_id, so a direct caller passing a pattern
        # cannot seed the allocator from a partial match. The
        # compiled pattern itself needs no cache of our own:
        # re caches compiled patterns internally.
        prefix = str(prefix).upper()
        if not re.fullmatch(r"[A-Z]+", prefix):
            raise ToolkitError(
                f"REFUSED: id prefix {prefix!r} is not letters only.")
        cache = getattr(self, "_next_cache", None)
        if cache is None:
            cache = self._next_cache = {}
        if prefix in cache:
            return cache
        mx = 0
        id_re = re.compile(rf"@{prefix}(\d+)@", re.I | re.ASCII)
        for x in self.by_id:
            m = id_re.fullmatch(x)
            if m:
                mx = max(mx, int(m.group(1)))
        # ids named in note text (merge and removal notes) stay
        # retired. A wrapped note can split the xref itself across
        # a CONC join ("...merged @" / "CONC I99@ away"), so CONC
        # payloads are glued back onto the line they continue
        # before scanning; CONT payloads stand alone and are
        # scanned as their own text.
        for b in self.blocks:
            for _t, text in _folded_line_texts(b.lines):
                for m in id_re.finditer(text):
                    mx = max(mx, int(m.group(1)))
        head = self.head_block()
        if head is not None:
            last = _last_issued(head, prefix)
            if last is not None:
                mx = max(mx, last)
        cache[prefix] = mx
        return cache

    def next_id(self, prefix):
        # _seed_next_cache validates the prefix itself, so a
        # second check here would only drift from it
        prefix = str(prefix).upper()
        cache = self._seed_next_cache(prefix)
        cache[prefix] += 1
        return f"@{prefix}{cache[prefix]}@"

    def reserve_ids_in_lines(self, lines):
        """Keep ids named only in lines about to be dropped from
        being reissued later in the same batch. Unlike
        reserve_named_ids this seeds the allocator for each named
        prefix first: the dropped text is leaving the file, so a
        later next_id scan would never see it."""
        live = {x.lower() for x in self.by_id}
        # cont_join=" " here (and in remove-person's merged-note
        # scan) because a CONT is a word break in prose; the
        # allocator seed scan leaves CONT lines standing alone.
        # An xref cannot contain a space either way, so the two
        # readings agree on every id token.
        for _t, text in _folded_line_texts(lines, cont_join=" "):
            for m in ALLOC_XREF_RE.finditer(text):
                if m.group(0).lower() in live:
                    continue
                pfx = m.group(1).upper()
                cache = self._seed_next_cache(pfx)
                cache[pfx] = max(cache[pfx], int(m.group(2)))

    def reserve_named_ids(self, text):
        """Keep a seeded next_id cache ahead of ids newly named in
        text (an add-note naming @I99@, a retirement of an id the
        allocator never saw). The cache is seeded by a full scan
        once, then only increments, so without this a batch that
        allocates, then names a future id, then allocates again
        would reissue the named id. Only seeded prefixes move:
        seeding a prefix here from one mention would let next_id
        skip its full scan and collide with a higher existing id,
        and an unseeded prefix's scan will see the mention anyway."""
        cache = getattr(self, "_next_cache", None)
        if not cache or not isinstance(text, str):
            return
        for m in ALLOC_XREF_RE.finditer(text):
            pfx = m.group(1).upper()
            if pfx in cache:
                cache[pfx] = max(cache[pfx], int(m.group(2)))

    def add_block(self, block):
        """Insert before TRLR if present, else append."""
        if block.xref:
            lower = getattr(self, "_by_id_lower", None)
            if lower is None or len(lower) != len(self.by_id):
                lower = self._by_id_lower = {
                    k.lower(): k for k in self.by_id}
            if block.xref.lower() in lower:
                raise ToolkitError(f"REFUSED: duplicate record id {block.xref}")
            self.by_id[block.xref] = block
            lower[block.xref.lower()] = block.xref
            m = ALLOC_XREF_RE.fullmatch(block.xref)
            # keep the id allocator ahead of any externally-numbered
            # block, so a later next_id cannot reissue its number
            cache = getattr(self, "_next_cache", None)
            if m and cache is not None:
                pfx = m.group(1).upper()
                if pfx in cache:
                    cache[pfx] = max(cache[pfx], int(m.group(2)))
            head = self.head_block()
            if m and head is not None:
                _record_last_issued(head, m.group(1).upper(),
                                    int(m.group(2)))
        for i, b in enumerate(self.blocks):
            if b.type == "TRLR":
                self.blocks.insert(i, block)
                return
        self.blocks.append(block)

    def render_all(self, block_lines=None):
        # block_lines lets verify_model render each block once and
        # reuse those exact lines for its line-length check, instead
        # of rendering every dirty block a second time
        lines = list(self.preamble)
        if block_lines is None:
            block_lines = [b.render() for b in self.blocks]
        for rendered in block_lines:
            lines.extend(rendered)
        return ("\ufeff" if self.bom else "") + self.newline.join(lines) + (self.newline if self.trailing_newline else "")


RETIRED_NOTE_MARKER = "tree_toolkit retired record ids (do not reuse):"


def _retire_chunks(xref):
    """Chunks retire_ids would write for one xref, refusing a
    chunk-edge space/@ before any caller mutates the model."""
    _chunks = wrap_note_text(f"retired {xref}")
    if any(c.startswith(("@", " ")) for c in _chunks):
        raise ToolkitError(
            f"REFUSED: retiring {xref} would start a "
            "continuation line with a space or @; flag it "
            "to the owner instead.")
    return _chunks


def retire_ids(ged, xrefs):
    """Name removed record ids in a dedicated NOTE record in the
    file, so next_id (which scans note text) never reissues them.
    The master has no HEAD to hold a high-water mark, and a sidecar
    file would not travel with copies of the GEDCOM; a NOTE record
    does, and deleting that one record reverses the whole scheme.
    Returns the NOTE record's xref, or None for an empty list:
    retiring nothing must not create an empty NOTE record."""
    xrefs = list(xrefs)
    if not xrefs:
        return None
    # validate every wrap before touching the model, so a
    # refusal leaves a direct caller's Gedcom unmutated
    _all_chunks = {x: _retire_chunks(x) for x in xrefs}
    note = None
    for b in ged.blocks:
        if b.type == "NOTE" and b.xref and b.lines and \
                b.lines[0][2].startswith(RETIRED_NOTE_MARKER):
            note = b
            break
    if note is None:
        note_id = ged.next_id("N")
        # The record being retired may itself hold an N id, and it
        # is already deleted when this runs, so the allocator scan
        # no longer sees it and would hand that same id to the
        # retirement NOTE: the id would be reissued in the act of
        # retiring it. Step past every id being retired here.
        retired_lower = {_xref_key(x) for x in xrefs}
        live_lower = {_xref_key(x) for x in ged.by_id}
        while _xref_key(note_id) in retired_lower or \
                _xref_key(note_id) in live_lower:
            m = re.fullmatch(r"@N(\d+)@", note_id)
            if not m:
                raise ToolkitError(
                    f"REFUSED: allocator returned {note_id!r}, "
                    "not an @N<number>@ id for the retirement note.")
            note_id = f"@N{int(m.group(1)) + 1}@"
        # the bump stepped past the allocator's own number:
        # sync the seeded cache to the bumped id explicitly, so
        # a later next_id in this run cannot reissue it even if
        # add_block's cache update is ever narrowed
        ged.reserve_named_ids(note_id)
        note = Block(note_id, "NOTE")
        note.lines.append([0, "NOTE", RETIRED_NOTE_MARKER])
        # a fresh record is a change even before its first CONT
        # lands (an empty retire list must not render as raw)
        note.dirty = True
        ged.add_block(note)
    already = {_xref_key(m.group(0))
               for _t, text in _folded_line_texts(note.lines)
               for m in XREF_VALUE_RE.finditer(text)}
    for xref in xrefs:
        if _xref_key(xref) in already:
            continue
        # CONT lines belong with the note text, before any other
        # level-1 line (a CHAN stamp, or a SOUR an external edit
        # added): _note_record_text stops at the first non-CONT/
        # CONC tag, so appending after one would hide the entry
        # from that reader even though next_id's folded scan
        # would still see it
        pos = next((i for i, (lv, t, _v) in enumerate(note.lines)
                    if lv == 1 and t not in ("CONT", "CONC")),
                   len(note.lines))
        # a long xref wraps like note text: one CONT verbatim
        # would mint a line over the 255-byte cap verify_model
        # refuses, and the folded scan glues CONC back together
        _chunks = _all_chunks[xref]
        for _j, _chunk in enumerate(_chunks):
            note.lines.insert(
                pos + _j,
                [1, "CONT" if _j == 0 else "CONC", _chunk])
        already.add(_xref_key(xref))
        note.dirty = True
    # an id retired here may be one the allocator never saw (named
    # in a note added earlier in the same batch); keep any seeded
    # cache ahead of it so it is not reissued later in the run
    for xref in xrefs:
        ged.reserve_named_ids(xref)
    return note.xref


def _sex_set(block):
    """Recorded SEX values, stripped and uppercased, blanks out:
    one reading for marry, merge and the audit parent role."""
    return {x.strip().upper() for x in block.get1("SEX")
            if x.strip()}


def _collect_retired_ids(lines, exclude_keys=(), active_keys=()):
    """Dead ids named in lines, folded so a CONC-split xref
    reconstructs: merge-note ids (non-standard shapes included)
    and allocator-shaped tokens, deduped, live and excluded ids
    out. One collector for remove-person, remove-family, merge
    and _retire_dropped_ids, so the scans cannot drift."""
    seen = set(exclude_keys) | set(active_keys)
    out = []
    folded = _folded_line_texts(lines, cont_join=" ")
    # two scans over the same folded texts, for different id
    # shapes: _merged_note_ids catches non-standard merged ids
    # inside merge-note clauses, while the allocator-token scan
    # restricts ordinary prose to ids next_id could reissue
    for _t, text in folded:
        for xref in _merged_note_ids(text):
            if _xref_key(xref) not in seen:
                out.append(xref)
                seen.add(_xref_key(xref))
    for _t, text in folded:
        for m in ALLOC_TOKEN_RE.finditer(text):
            if _xref_key(m.group(0)) not in seen:
                out.append(m.group(0))
                seen.add(_xref_key(m.group(0)))
    return out


def _ids_gone_from_file(ged, candidates):
    """Candidates no longer named anywhere in ged.blocks: an id
    already in the retirement NOTE, or still mentioned in a
    surviving record, was not newly retired by this removal and
    must not be reported as noted with it."""
    seen = {_xref_key(x) for x in candidates}
    remaining = set()
    for b in ged.blocks:
        for _t, text in _folded_line_texts(b.lines,
                                           cont_join=" "):
            for m in XREF_VALUE_RE.finditer(text):
                if _xref_key(m.group(0)) in seen:
                    remaining.add(_xref_key(m.group(0)))
    return [x for x in candidates
            if _xref_key(x) not in remaining]


def _retire_dropped_ids(ged, lines):
    """Retire ids whose sole mention sat in lines a chapter just
    dropped, across runs, not only in this batch's allocator
    cache. Call after the drop: a candidate still named anywhere
    in the remaining file (another note, the retirement record
    itself) or still a live record is left alone. Returns the
    ids retired."""
    if not lines:
        return []
    live = {_xref_key(x) for x in ged.by_id}
    candidates = _collect_retired_ids(lines, active_keys=live)
    if not candidates:
        return []
    ged.reserve_ids_in_lines(lines)
    gone = _ids_gone_from_file(ged, candidates)
    if gone:
        retire_ids(ged, gone)
    return gone


# ---------- health check ----------

def run_check(ged):
    """Return a list of problems; empty means healthy.

    Family pointers resolve both ways, and non-family pointers
    (SOUR, REPO, OBJE, NOTE, SNOTE, ALIA, ASSO, SUBM, SUBN at
    any level
    whose value is shaped like a pointer) resolve to a record of
    the matching type.
    Inline text under those tags is not a pointer and is left
    alone. The widened rules were measured read-only against the
    master on 2026-12-15 before joining this gate: the master
    carries no such pointers and raised zero problems."""
    problems = []
    # Missing HEAD is allowed by decision (the master has none);
    # duplicate or misplaced HEAD is not. Master scan 2026-12-19:
    # zero HEAD records, so this gate cannot refuse it.
    # One preliminary pass collects HEAD/TRLR positions, record
    # shape problems, xref-shape problems and missing ids; the
    # lists are emitted in the old category order, so merging
    # the passes changes no report ordering.
    heads, trlrs = [], []
    shape_problems, xref_problems, no_id_problems = [], [], []
    for i, b in enumerate(ged.blocks):
        if b.type == "HEAD":
            heads.append(i)
        elif b.type == "TRLR":
            trlrs.append(i)
        if b.type.startswith("@"):
            # "0 @I1@INDI" (no space after the xref) parses as a
            # record whose tag is the whole "@I1@INDI" token; no
            # other check sees it, since it is neither INDI nor
            # FAM and carries no xref
            shape_problems.append(
                f"record tag {b.type} starts with @; a level-0 "
                "line is '0 @xref@ TAG', with a space after the "
                "xref")
        elif not re.fullmatch(r"[A-Za-z0-9_]+", b.type):
            shape_problems.append(
                f"record tag {b.type!r} is not a GEDCOM tag "
                "(letters, digits and underscores only)")
        elif len(b.type) > 31:
            # GEDCOM tag limit; master max tag is 7 chars
            # (scan 2026-12-23), so this cannot refuse it
            shape_problems.append(
                f"record tag {b.type!r} is over the GEDCOM "
                "31-character tag limit")
        _hdr = b.lines[0][2] if b.lines else ""
        if b.type not in ("NOTE", "SNOTE") and _hdr.strip():
            # only a NOTE or SNOTE record carries text on its
            # level-0 line (GEDCOM 7 SNOTE is the shared-note
            # form of NOTE, text included); a value on
            # INDI/FAM/SOUR is invisible to every reader and
            # deletion chapters would drop it unnamed. Master
            # scan 2026-12-20: level-0 values only on its one
            # NOTE; scan 2026-12-23: zero SNOTE lines at all,
            # so admitting SNOTE text cannot refuse it
            shape_problems.append(
                f"{b.xref or b.type}: level-0 line carries value "
                f"{_hdr.strip()!r}; only a NOTE or SNOTE record may")
        if b.type in ("HEAD", "TRLR") and b.xref:
            shape_problems.append(
                f"{b.type} record carries xref {b.xref}; "
                "GEDCOM gives the header and trailer no xref.")
        if b.type == "TRLR":
            sub = [f"{lv} {t} {v}".rstrip()
                   for lv, t, v in b.lines if lv > 0]
            if sub:
                shape_problems.append(
                    "TRLR record carries subordinate lines "
                    f"({'; '.join(sub)}); nothing may hang under "
                    "the trailer.")
        # GEDCOM xrefs are ASCII letters, digits and underscores.
        # Anything else (a sharp s, a Kelvin sign that lowercases
        # to k) makes case-insensitive identity comparisons
        # ambiguous, so the file is unhealthy rather than editable.
        if b.xref and not re.fullmatch(r"@[A-Za-z0-9_]+@", b.xref):
            xref_problems.append(
                f"{b.xref}: record id is not a GEDCOM xref "
                "(ASCII letters, digits and underscores only)")
        elif b.xref and len(b.xref) > 22:
            # GEDCOM xref limit is 22 chars including both @;
            # master max is 8 (scan 2026-12-23). The charset
            # stays narrower than some exporters (no hyphen):
            # that is the documented identity rule above, and
            # the allocator shapes are narrower still.
            xref_problems.append(
                f"{b.xref}: record id is over the GEDCOM "
                "22-character xref limit")
        if b.type in ("INDI", "FAM") and not b.xref:
            no_id_problems.append(f"{b.type} record with no id")
    if len(heads) > 1:
        problems.append(f"{len(heads)} HEAD records: at most one, first "
                        "(a missing HEAD is allowed).")
    elif heads and heads[0] != 0:
        problems.append("HEAD record is not the first record.")
    if not trlrs:
        problems.append("No TRLR record: the file looks truncated.")
    elif len(trlrs) > 1:
        problems.append(f"{len(trlrs)} TRLR records: exactly one, last.")
    elif trlrs[0] != len(ged.blocks) - 1:
        problems.append("Records after the TRLR record.")
    problems.extend(shape_problems)
    problems.extend(xref_problems)
    parents = {}
    for b in ged.blocks:
        # the same pointer written twice in one record is a duplicate
        # link, and one person cannot be both spouses of a family
        seen_ptrs = set()
        seen_custom_ptrs = set()
        parent_tag = None
        # stack of (level, line index) ancestors, so a custom
        # pointer's context is its whole parent chain: two
        # sibling citations under one event are two contexts,
        # not one level-1 span
        parent_stack = []
        prev = 0
        hierarchy_problems = []
        for _li, (lv, t, v) in enumerate(b.lines):
            while parent_stack and parent_stack[-1][0] >= lv:
                parent_stack.pop()
            # malformed hierarchy: a level jump over one orphans
            # the deeper lines onto the wrong parent in other
            # readers; collected here and emitted after the line
            # loop, preserving the old problem order
            if lv > prev + 1:
                hierarchy_problems.append(
                    f"{b.xref or b.type}: level jumps {prev} to {lv} "
                    f"at {t} (malformed hierarchy)")
            prev = lv
            if lv == 0:
                parent_tag = None
            elif lv == 1:
                parent_tag = t
            if t != t.upper() and (t.upper() in RESERVED_TAGS
                    or re.fullmatch(r"_(?:LAST|NEXT)[A-Z]+",
                                    t.upper())):
                problems.append(
                    f"{b.xref or b.type}: tag {t} is not uppercase; "
                    f"GEDCOM tags are uppercase and every reader "
                    f"here matches {t.upper()} exactly, so this "
                    "line would be invisible to the checks")
            if lv >= 1 and not re.fullmatch(r"[A-Za-z0-9_]+", t):
                problems.append(
                    f"{b.xref or b.type}: tag {t!r} is not a GEDCOM "
                    "tag (letters, digits and underscores only)")
            elif lv >= 1 and len(t) > 31:
                problems.append(
                    f"{b.xref or b.type}: tag {t!r} is over the "
                    "GEDCOM 31-character tag limit")
            # unsafe controls in an existing value (NUL, C1,
            # line separators; tab excepted as separator
            # noise) passed health and survived verified
            # writes (review74). Master scan 2026-12-23:
            # zero such characters, so this cannot refuse it.
            if isinstance(v, str) and any(
                    _is_control_char(c) and c != "\t" for c in v):
                problems.append(
                    f"{b.xref or b.type}: {t} value carries a "
                    "control character; GEDCOM text cannot "
                    "hold it raw")
            # case-insensitive tag match, as the non-family
            # pointer check below: a lowercase "1 famc" is
            # already named for its casing above, and must
            # also take part in the duplicate and context
            # diagnostics instead of skipping them entirely
            if lv == 1 and t.upper() in POINTER_TAGS:
                if (t.upper(), _xref_key(v)) in seen_ptrs:
                    problems.append(
                        f"{b.xref or b.type}: duplicate {t} "
                        f"{v or '(empty)'} line")
                seen_ptrs.add((t.upper(), _xref_key(v)))
            # Reserved relationship pointers are only meaningful at
            # level 1 on the matching record type; anywhere else (a
            # FAMC nested under NOTE, say) no reciprocal check ever
            # sees them, so they would dangle invisibly. Two valid
            # event-detail shapes are exempt: a level-2 FAMC under
            # BIRT/CHR/ADOP naming the family of that event, and a
            # level-2 HUSB/WIFE age header under a family event,
            # which carries no pointer value. Master scan
            # 2026-12-19: neither shape present, zero invalid
            # contexts, so the exemption changes nothing there.
            event_detail = _event_detail_exempt(
                b, lv, t, v, parent_tag)
            if event_detail and t.upper() == "FAMC":
                tgt = ged.by_id.get(ged.resolve(v.strip()))
                if tgt is None:
                    problems.append(
                        f"{b.xref or b.type}: {parent_tag} FAMC points "
                        f"at missing family {v.strip()}")
                elif tgt.type != "FAM":
                    problems.append(
                        f"{b.xref or b.type}: {parent_tag} FAMC points "
                        f"at {v.strip()}, a {tgt.type} record, not a "
                        "family")
            if t.upper() in POINTER_TAGS and not event_detail and not (
                    lv == 1 and ((t.upper() in ("FAMC", "FAMS")
                                  and b.type == "INDI")
                                 or (t.upper() in ("HUSB", "WIFE", "CHIL")
                                     and b.type == "FAM"))):
                problems.append(
                    f"{b.xref or b.type}: {t} {v} at level {lv} on a "
                    f"{b.type} record (relationship pointers belong "
                    "at level 1 on "
                    + ("INDI" if t.upper() in ("FAMC", "FAMS")
                       else "FAM")
                    + " records)")
            if lv >= 1 and t.startswith("_") \
                    and XREF_VALUE_RE.fullmatch(v.strip()):
                # a custom extension tag carrying a bare xref is a
                # pointer (the removal scans already treat it as
                # one); dangling or duplicated, it must not pass
                # the gate invisibly. Master scan 2026-12-20: zero
                # such lines, so this cannot refuse it.
                # context matters: two events, or two sibling
                # citations under one event, citing the same
                # custom pointer are two citations, not a
                # duplicate; the same parent twice is
                key = (tuple(i for _plv, i in parent_stack),
                       lv, t, _xref_key(v))
                if key in seen_custom_ptrs:
                    problems.append(
                        f"{b.xref or b.type}: duplicate {t} {v} line")
                seen_custom_ptrs.add(key)
                if ged.by_id.get(ged.resolve(v.strip())) is None:
                    problems.append(
                        f"{b.xref or b.type}: {t} points at missing "
                        f"record {v.strip()}")
            # case-insensitive tag match, as _is_pointer_line
            # classifies it: a lowercase "1 sour @S999@" is
            # already named for its casing above, and must
            # also name its missing target instead of
            # skipping this diagnostic entirely
            if lv >= 1 and t.upper() in NON_FAMILY_POINTER_TYPES \
                    and XREF_VALUE_RE.fullmatch(v.strip()):
                want = NON_FAMILY_POINTER_TYPES[t.upper()]
                tgt = ged.by_id.get(ged.resolve(v.strip()))
                if tgt is None:
                    problems.append(
                        f"{b.xref or b.type}: {t} points at missing {want} "
                        f"record {v.strip()}")
                elif tgt.type != want:
                    problems.append(
                        f"{b.xref or b.type}: {t} points at {v.strip()}, a "
                        f"{tgt.type} record, not {want}")
            parent_stack.append((lv, _li))
        problems.extend(hierarchy_problems)
        # a record with no id is already named in no_id_problems;
        # messages here label it by type, never "None", and the
        # reciprocal checks below skip it: has1(tag, None) is a
        # wildcard match, so they would flag noise or pass blind
        label = b.xref or b.type
        if b.type == "FAM":
            for tag in ("HUSB", "WIFE"):
                distinct = {ged.resolve(x) for x in b.get1(tag) if x.strip()}
                if len({x.lower() for x in distinct}) > 1:
                    problems.append(
                        f"{label}: multiple distinct {tag} entries "
                        f"({', '.join(sorted(distinct))})")
            # case-insensitive: a missing target resolves to the
            # caller's spelling, so @i1@ HUSB and @I1@ WIFE are
            # one person in both slots, not two
            _husb = {ged.resolve(x).lower(): ged.resolve(x)
                     for x in b.get1("HUSB") if x.strip()}
            _wife = {ged.resolve(x).lower()
                     for x in b.get1("WIFE") if x.strip()}
            for x in sorted(_husb[k] for k in _husb.keys() & _wife):
                problems.append(f"{label}: {x} is listed as both HUSB and WIFE")
        if b.type == "INDI":
            # Conflicting SEX lines are an identity conflict merge
            # already refuses; marry must not wave them through
            # with --allow-same-sex either. Master scan 2026-12-19:
            # zero duplicate distinct SEX, so this gate cannot
            # refuse it. Duplicate identical SEX is redundant, not
            # conflicting, and stays allowed.
            sexes = {x.strip().upper() for x in b.get1("SEX")
                     if x.strip()}
            for _sx in sorted(sexes - {"M", "F", "U"}):
                problems.append(
                    f"{label}: invalid SEX value {_sx!r} "
                    "(M, F or U)")
            if len(sexes) > 1:
                problems.append(
                    f"{label}: conflicting SEX lines "
                    f"({', '.join(sorted(sexes))})")
            _famc = {ged.resolve(x).lower(): ged.resolve(x)
                     for x in b.get1("FAMC") if x.strip()}
            _fams = {ged.resolve(x).lower()
                     for x in b.get1("FAMS") if x.strip()}
            for fam_ref in sorted(_famc[k] for k in _famc.keys() & _fams):
                problems.append(f"{label}: both child (FAMC) and spouse "
                                f"(FAMS) in {fam_ref}")
            if b.xref:
                ps = []
                for fam_ref in b.get1("FAMC"):
                    fam = ged.by_id.get(ged.resolve(fam_ref))
                    if fam is not None and fam.type == "FAM":
                        ps.extend(_xref_key(x) for x in
                                  fam.get1("HUSB") + fam.get1("WIFE")
                                  if x.strip())
                parents[_xref_key(b.xref)] = ps
            for tag in ("FAMC", "FAMS"):
                for ref in b.get1(tag):
                    tgt = ged.by_id.get(ged.resolve(ref))
                    if tgt is None:
                        problems.append(f"{label}: {tag} points at missing family {ref}")
                    elif tgt.type != "FAM":
                        problems.append(f"{label}: {tag} points at {ref}, a {tgt.type} record, not a family")
                    elif tag == "FAMC" and b.xref and not tgt.has1("CHIL", b.xref):
                        problems.append(f"{label}: FAMC {ref} but family does not list CHIL")
                    elif tag == "FAMS" and b.xref and not (tgt.has1("HUSB", b.xref) or tgt.has1("WIFE", b.xref)):
                        problems.append(f"{label}: FAMS {ref} but family does not list as spouse")
        elif b.type == "FAM":
            for tag, back in (("HUSB", "FAMS"), ("WIFE", "FAMS"), ("CHIL", "FAMC")):
                for ref in b.get1(tag):
                    tgt = ged.by_id.get(ged.resolve(ref))
                    if tgt is None:
                        problems.append(f"{label}: {tag} points at missing person {ref}")
                    elif tgt.type != "INDI":
                        problems.append(f"{label}: {tag} points at {ref}, a {tgt.type} record, not a person")
                    elif b.xref and not tgt.has1(back, b.xref):
                        problems.append(f"{label}: {tag} {ref} but person lacks {back} {b.xref}")
    problems.extend(no_id_problems)
    # ancestry cycles: SCC over child -> parents edges collected
    # in the main loop above, instead of an ancestor walk per
    # person (quadratic on a 72k master)
    # strongly connected components (Kosaraju, iterative): a
    # grey-path DFS marks only the segment closing each back
    # edge, so a cycle member reached by a side branch
    # (A parents B and C, B parent A, C parent B) went unnamed
    order, seen = [], set()
    for start in parents:
        if start in seen:
            continue
        stack = [(start, iter(parents[start]))]
        seen.add(start)
        while stack:
            node, it = stack[-1]
            advanced = False
            for nxt in it:
                if nxt in parents and nxt not in seen:
                    seen.add(nxt)
                    stack.append((nxt, iter(parents[nxt])))
                    advanced = True
                    break
            if not advanced:
                order.append(node)
                stack.pop()
    children = {x: [] for x in parents}
    for child, ps in parents.items():
        for par in ps:
            if par in children:
                children[par].append(child)
    cyclic, assigned = set(), set()
    for start in reversed(order):
        if start in assigned:
            continue
        comp, stack = [], [start]
        assigned.add(start)
        while stack:
            node = stack.pop()
            comp.append(node)
            for nxt in children[node]:
                if nxt not in assigned:
                    assigned.add(nxt)
                    stack.append(nxt)
        if len(comp) > 1 or comp[0] in parents[comp[0]]:
            cyclic.update(comp)
    for x in sorted(cyclic):
        problems.append(f"{ged.resolve(x)}: ancestry cycle (own ancestor)")
    return problems


# ---------- backup ----------

def list_backups(path):
    d = os.path.dirname(os.path.abspath(path))
    base = os.path.basename(path)
    out = []
    for name in os.listdir(d):
        if name.startswith(base + ".bak-"):
            p = os.path.join(d, name)
            # a directory (or broken link) wearing a backup name
            # is not a backup; counting it could push a real
            # backup past the cap report
            if os.path.isfile(p):
                out.append((os.path.getmtime(p), p))
    def stamp_of(p):
        # the filename stamp breaks mtime ties (copied backups can
        # share an mtime): label text sorts before the stamp, so
        # a plain path sort is not chronological within a tie
        # greedy .* so the final 20-digit stamp wins: a label
        # ending in 20 digits would otherwise be read as the
        # stamp and the real stamp as its collision suffix
        m = re.search(r".*-(\d{20})(?:-(\d+))?$", p)
        return (m.group(1), int(m.group(2) or 1)) if m else ("", 0)
    # filename stamp first: it is the creation stamp make_backup
    # wrote, while mtime moves when a backup is copied or touched
    # and would reorder retention; unstamped names sort oldest,
    # mtime only breaks stamp ties
    out.sort(key=lambda item: (stamp_of(item[1]), item[0], item[1]))
    return [p for _, p in out]


def make_backup(path, label):
    label = re.sub(r"[^A-Za-z0-9_-]", "-", label or "")
    if not label.strip("-"):
        # an empty or punctuation-only --label would mint
        # "<file>.bak--<stamp>"; fall back to the default
        label = "manual"
    # cap the label so the backup filename stays well under the
    # 255-byte filesystem limit however many approved case ids a
    # batch joined into it; a short hash keeps truncated labels
    # from different batches distinguishable
    # Budget in bytes, not characters, and clamp it: a long base
    # name can make room negative, and an unclamped max(8, ...)
    # then still emits a label that pushes the backup name past
    # the 255-byte filesystem limit. Reserve the stamp, the
    # separators and a collision suffix. If even a hash-only
    # label cannot fit beside the full base name (list_backups
    # keys on that prefix), refuse cleanly before any write
    # instead of crashing with a filename-too-long OSError.
    try:
        name_max = os.pathconf(os.path.dirname(os.path.abspath(path)),
                               "PC_NAME_MAX")
    except (OSError, ValueError, AttributeError):
        name_max = 255
    if name_max <= 0:
        # PC_NAME_MAX can report -1 where no fixed limit applies
        name_max = 255
    room = min(250, name_max - 5) - len(os.fsencode(os.path.basename(path))) \
        - len(".bak-") - 1 - 20 - 4
    if room < 1:
        raise ToolkitError(
            "REFUSED: the file name is too long to make a backup "
            "beside it within filesystem name limits; rename the "
            "file shorter first. Nothing was changed.")
    if len(label) > room:
        digest = hashlib.sha256(label.encode()).hexdigest()[:8]
        if room <= 9:
            label = digest[:room]
        else:
            label = label[:room - 9] + "-" + digest
    stamp = datetime.now().strftime("%Y%m%d%H%M%S%f")
    src_hash = sha256(path)
    # exclusive create: two backups in the same microsecond must
    # never overwrite each other, the earlier one is the safety net
    dest = f"{path}.bak-{label}-{stamp}"
    n = 2
    while True:
        try:
            with open(path, "rb") as src, open(dest, "xb") as dst:
                shutil.copyfileobj(src, dst)
                dst.flush()
                os.fsync(dst.fileno())
            break
        except FileExistsError:
            dest = f"{path}.bak-{label}-{stamp}-{n}"
            n += 1
        except BaseException:
            # a partial backup must not sit beside the real ones
            # looking complete; remove it and let the failure speak
            try:
                os.unlink(dest)
            except OSError:
                pass
            raise
    try:
        shutil.copystat(path, dest)
        if os.name == "nt":
            # copystat copies a read-only source's attribute
            # onto dest, and Windows then refuses utime (and
            # unlink in the cleanup below) on it; a backup
            # that cannot be stamped or removed is worse than
            # one that is merely writable
            os.chmod(dest, 0o600)
        os.utime(dest, None)  # fresh backup sorts newest regardless of source mtime
        if sha256(dest) != src_hash:
            raise ToolkitError(
                "Backup verification failed: the copy does not match "
                "the original. Nothing was changed.")
    except BaseException:
        # metadata or verification failure after the copy: the file
        # beside the real backups would look complete, so it goes
        # the same way a partial copy does
        try:
            os.unlink(dest)
        except OSError:
            # a read-only dest (Windows, copystat above) refuses
            # unlink until the attribute is cleared
            try:
                os.chmod(dest, 0o600)
                os.unlink(dest)
            except OSError:
                pass
        raise
    backs = list_backups(path)
    excess = backs[:-BACKUP_CAP] if len(backs) > BACKUP_CAP else []
    return dest, excess


# ---------- the safe pipeline ----------

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def _model_diff_problems(ged, check_ged):
    """How a re-parsed copy differs from the in-memory model, as a
    list of problem strings (empty when identical block by block and
    line by line). Shared by verify_model and the post-write disk
    check in apply_changes, so the two comparisons cannot drift."""
    if check_ged.counts() != ged.counts() \
            or len(check_ged.blocks) != len(ged.blocks):
        return ["The re-parsed copy's counts do not match the model."]
    # type rides in lines[0] for a parsed record, but a model
    # whose Block.type was changed without its header line would
    # render the old type while counting the new one; compare it
    # explicitly so a swapped pair cannot pass on equal counts
    if any(a.xref != b.xref or a.type != b.type or a.lines != b.lines
           for a, b in zip(check_ged.blocks, ged.blocks)):
        return ["The re-parsed copy differs from the model inside "
                "at least one record."]
    return []


def _canonical_raw(raw):
    parsed = _parse_raw_line(raw)
    if parsed is None:
        return raw
    level, xref, tag, val = parsed
    if level == 0 and xref:
        return f"0 {xref} {tag}" + (f" {val}" if val else "")
    return f"{level} {tag}" + (f" {val}" if val else "")


def verify_model(ged):
    """Render the in-memory model, encode it, re-parse it, and compare
    the re-parse against the model block by block and line by line.
    Returns (rendered_text, problems). This is the single verification
    path shared by dry runs and real runs, so a rehearsal cannot pass
    what a real run would fail."""
    block_lines = [b.render() for b in ged.blocks]
    rendered = ged.render_all(block_lines)
    try:
        rendered.encode("utf-8")
    except UnicodeEncodeError as e:
        return rendered, [f"The change contains text that cannot be "
                          f"encoded as UTF-8 ({e})."]
    try:
        check_ged = Gedcom.from_text(rendered)
    except ValueError as e:
        return rendered, [f"The rendered change does not re-parse ({e})."]
    problems = run_check(check_ged)
    problems += _model_diff_problems(ged, check_ged)
    # GEDCOM lines cap at 255 bytes. The master already carries
    # longer lines, so a blanket gate would refuse it; only a
    # line this change introduces is refused, so no chapter or
    # direct caller can write a new over-long line past the
    # value caps. The pool is file-wide, not per block: merge
    # and move-child relocate a pre-existing over-long NOTE
    # onto another record, and relocation introduces nothing.
    # Untouched blocks consume their own lines from the pool
    # first, so a dirty copy beside the untouched original is
    # still a second copy and refused.
    raw_counts = Counter()
    for b, rendered_lines in zip(ged.blocks, block_lines):
        if b.dirty and b.raw:
            # a dirty block credits only raw lines it still
            # renders: a deleted over-long line must not leave
            # pool credit a new identical line elsewhere in the
            # same run could consume
            _raw_c = Counter(_canonical_raw(r) for r in b.raw)
            _ren_c = Counter(_canonical_raw(r)
                             for r in rendered_lines)
            raw_counts.update(
                {k: min(n, _ren_c[k]) for k, n in _raw_c.items()
                 if _ren_c[k]})
        else:
            raw_counts.update(_canonical_raw(r) for r in b.raw)
    # a deleted block (merge loser) is not in ged.blocks, so
    # its raw lines never entered the pool above; chapters
    # that relocate lines record them on the Gedcom for this
    # gate (see _relocated_raw_lines)
    # entries are (destination block, canonical line); a bare
    # string from a direct caller counts unkeyed
    raw_counts.update(
        e[1] if isinstance(e, tuple) else e
        for e in getattr(ged, "_relocated_raw_lines", ()))
    # move-child credits count whether or not the source stays:
    # the source is dirty and no longer renders the moved line,
    # so its raw pool above no longer supplies the credit, and
    # counting the relocation only after source removal would
    # refuse a plain move. Chapters that later drop the line
    # drop the credit with it (_drop_relocated_credits)
    # an entry whose destination is its own source (round-trip
    # move back) earns no second credit: the source block is
    # dirty and renders the line again, so its raw pool above
    # already credits it once
    raw_counts.update(
        e[-1] for e in
        getattr(ged, "_relocated_from_source", ())
        if not (len(e) == 3 and e[0] is not None
                and e[0] is e[1]))
    for b, rendered_lines in zip(ged.blocks, block_lines):
        if not b.dirty and b.raw:
            for line in rendered_lines:
                # untouched blocks render raw verbatim, pool keys
                # are canonical: deduct the canonical form, or a
                # tab/doubled-space over-long line leaves phantom
                # credit a dirty block's new copy could consume
                _cline = _canonical_raw(line)
                if raw_counts[_cline] > 0:
                    raw_counts[_cline] -= 1
    for b, rendered_lines in zip(ged.blocks, block_lines):
        if not b.dirty and b.raw:
            continue
        # a new block (no raw original) is checked even when a
        # direct caller left dirty unset: its lines are all new.
        # Raw lines count in the canonical form render emits:
        # a pre-existing over-long line written with a tab or
        # doubled spaces after the level (LINE_RE accepts both)
        # renders single-spaced, and exact-match counting would
        # refuse an unrelated edit for introducing it.
        for line in rendered_lines:
            # count, not membership: a second copy of a pre-existing
            # over-long line is still a new over-long line. Pool
            # keys are canonical, so deduct the canonical form
            # here too, as the untouched pass above does
            _cline = _canonical_raw(line)
            if raw_counts[_cline] > 0:
                raw_counts[_cline] -= 1
                continue
            if len(line.encode("utf-8")) > MAX_LINE_BYTES:
                problems.append(
                    f"{b.xref or b.type}: new line over "
                    f"{MAX_LINE_BYTES} bytes: {line[:60]}...")
    return rendered, problems


def apply_change(path, label, mutate, expect_d_indi=0, expect_d_fam=0,
                 dry_run=False, backup_label=None):
    return apply_changes(path, [(label, mutate, expect_d_indi,
                                 expect_d_fam)], dry_run=dry_run,
                         backup_label=backup_label)


def _flag_key(e):
    # xref plus message tail, so a rename does not make an old flag
    # new. Names ride in the tail too ("born before mother @I2@
    # Mum /B/", "... (@I2@ Mum /B/)", "mother @I2@ Mum /B/ was at
    # least about 60"), so strip the name after every xref in the
    # tail, not only the subject name before the colon.
    # the isolated-people warning is one aggregate flag: seating
    # one of them (or adding another) changes the count and the
    # listed ids, but the flag itself already existed, so neither
    # is identity. It only reads as new when none existed before.
    if re.match(r"\d+ person\(s\) with no family links at all"
                r"(?::|$)", e):
        return ("", "person(s) with no family links at all")
    # an xref-less FAM/INDI finding ("FAM: ...") normalizes like any
    # other: raw return left its counts and parent names as
    # flag identity, so an increment read as a brand-new flag
    m = re.match(r"(@[^@\s]+@|FAM|INDI)(?=:| )", e)
    if not m:
        return e
    # the subject name may itself carry a colon ("A: B /C/"), so
    # the tail starts at the last colon before a known finding
    # shape, not the first colon in the message
    _tail = _audit_tail_match(e)
    if _tail is None:
        return e
    _tail_text = e[_tail.end():]
    # duplicate-id and quoted-date tails are identity whole:
    # check before the name strip below, or an @xref@ token
    # inside the id/date payload lets the strip eat the words
    # after it out of the payload ('see @I2@ foo' keyed the
    # same as 'see @I2@ bar', suppressing the new-flag note)
    if re.match(r"duplicate (?:_UID|_FSFTID) ", _tail_text):
        _dtail = re.sub(r" \(occurrence \d+\)$", "", _tail_text)
        return (m.group(1), " ".join(_dtail.split()))
    if re.match(r"(?:impossible|unreadable) \w+ date '",
                _tail_text):
        return (m.group(1), " ".join(_tail_text.split()))
    # the name group is lazy-optional so the lookahead can stop
    # at " was at " immediately: a plain lazy [^()]+? has to eat
    # at least one character, so on the second pass below (name
    # already gone) it ate "was at least/most about n at the
    # birth" whole, merging the too-old and too-young flags for
    # the same child and parent into one key. Name tokens may
    # include a parenthesised number ("Mum (2) /B/"): that is
    # name text, not an aggregate count (the second pass below
    # sees it already normalized to "(n)" when a nickname chunk
    # beside it was dropped first, so that spelling is a name
    # token here too), and a strip that stops
    # at its "(" leaves the whole name in the key, so a rename
    # reads as a new flag. A bare count elsewhere in the tail
    # still normalizes below, untouched by this strip.
    _name_strip = (r"(@[^@\s]+@)(?:\s+(?:[^()\s]+|\(\d+\)|\(n\)))*?"
                   r"(?=\)|$|\s+was at (?:least|most) about "
                   r"(?:\d+|n))")
    tail = re.sub(_name_strip, r"\1", _tail_text)
    # a name carrying parentheses ("Jane (Jenny) /Doe/") stops the
    # strip above at its first "("; a parenthesised chunk that is
    # not a bare count is name text, so drop it too, then strip
    # again for the surname after it. A bare "(3)" is an aggregate
    # count (duplicate lines, multiple events): the flag existed
    # at 2 and still exists at 3, so the count is not identity
    # either and normalizes away, or every increment reads as a
    # brand-new flag. A parenthesised xref "(@I2@)" is not name
    # text: it is which parent the flag is about (parent-death
    # messages), so it stays, or moving a child between two
    # deceased mothers reads as the same flag, and a parenthesised
    # nickname in the name changes the key.
    # balanced scan, not one regex pass: a nested nickname
    # "(Jenny (1))" is name text whole, where the regex left
    # "(Jenny (n))" behind and the rename read as a new flag.
    # A bare "(3)" count and a parenthesised xref stay, as
    # the comment above gives.
    _out, _i = [], 0
    while _i < len(tail):
        if tail[_i] == "(":
            _depth, _j = 0, _i
            while _j < len(tail):
                if tail[_j] == "(":
                    _depth += 1
                elif tail[_j] == ")":
                    _depth -= 1
                    if not _depth:
                        break
                _j += 1
            if _j < len(tail):
                _inner = tail[_i + 1:_j]
                if not (re.fullmatch(r"\d+", _inner)
                        or re.match(r"@[^@\s]+@(?:\s|$)",
                                    _inner)):
                    _i = _j + 1
                    continue
        _out.append(tail[_i]); _i += 1
    tail = "".join(_out)
    # dropping a nickname chunk can strand a space before the
    # closing paren ("(@I2@ Mary /Smith/ (née Jones))" ->
    # "(@I2@ Mary /Smith/ )"), and the name strip below cannot
    # match across it, so the parent name stayed in the key
    # and renaming the nickname away read as a new flag
    tail = re.sub(r"\s+\)", ")", tail)
    tail = re.sub(r"\(\d+\)", "(n)", tail)
    tail = re.sub(r"(at (?:least|most) about )\d+", r"\1n", tail)
    tail = re.sub(_name_strip, r"\1", tail)
    return (m.group(1), " ".join(tail.split()))


def apply_changes(path, ops, dry_run=False, backup_label=None):
    """ops: [(label, mutate, expect_d_indi, expect_d_fam), ...], applied
    in order to ONE parse of the file. mutate(ged) -> list of
    human-readable change lines. Returns (ok, messages) for
    pipeline refusals (unreadable, unhealthy, no-op, counts,
    verification); a chapter's own ToolkitError propagates,
    labelled with its operation, since chapters refuse by
    raising everywhere else too and main() reports both shapes
    the same. The original
    file is replaced only after the rendered change re-parses,
    re-checks, matches the model line by line, and the file on disk is
    confirmed unchanged since it was read. Any operation producing no
    changes refuses the whole run; nothing is written. A mutate
    callable must set dirty on every block it changes (the
    chapters do): the final fingerprint preserves an unmarked
    in-place edit, but id reservation between operations reads
    dirty blocks, and fingerprinting 1.45M master lines per
    operation to catch a contract breach is not cheap. The
    Gedcom handed to mutate is this run's own parse and is
    consumed by it: chapters, CHAN stamps and verification
    mutate it in place even on a dry run or a refusal, so a
    mutate callable that captures it must not reuse it as a
    pristine model afterwards."""
    if not ops:
        return False, ["REFUSED: no operations given."]
    label = backup_label or ("batch" if len(ops) > 1 or ops[0][0].startswith("batch line") else ops[0][0])
    path = os.path.realpath(path)
    # Read the file exactly once: hash the very bytes that get parsed,
    # so no outside change can slip between the read and the hash and
    # later pass the final check with the newer file's hash.
    try:
        with open(path, "rb") as f:
            raw = f.read()
        orig_text = raw.decode("utf-8")
    except FileNotFoundError:
        return False, [f"REFUSED: no such file: {path}."]
    except (OSError, ValueError) as e:
        return False, [f"REFUSED: {path} cannot be read as UTF-8 ({e})."]
    start_hash = hashlib.sha256(raw).hexdigest()
    try:
        ged = Gedcom.from_text(orig_text)
    except ValueError as e:
        return False, [f"REFUSED: {path} does not parse ({e})."]
    problems = run_check(ged)
    if problems:
        return False, [f"REFUSED: {path} already fails its health check "
                       f"({len(problems)} problem(s)); fix that first."] + problems[:10]
    def _fingerprint(b):
        lines, i = [], 0
        while i < len(b.lines):
            if b.lines[i][0] == 1 and b.lines[i][1] == "CHAN":
                i = _span_end(b.lines, i, 1)
                continue
            lines.append(tuple(b.lines[i])); i += 1
        return (b.xref, b.type, tuple(lines))

    def _snap():
        return [_fingerprint(b) for b in ged.blocks]
    # Per-operation fingerprints, so a batch line that reports a
    # change it did not make (set-fact to the value already there)
    # is refused by name instead of hiding inside a batch whose
    # other lines did change something. Only dirty blocks are
    # re-fingerprinted per operation, plus the block identity set
    # for additions and removals, so this stays cheap on the
    # 72k master.
    # keyed by the block objects themselves, never id(): a removed
    # block's id() can be reused by a new block in a later batch
    # line, and an id-keyed fingerprint would then compare the new
    # block against the dead one's print
    fingerprints = {b: _fingerprint(b) for b in ged.blocks}
    initial_fingerprints = dict(fingerprints)
    known_blocks = set(fingerprints)
    head0 = ged.head_block()
    def _seed_head_marks():
        if head0 is None:
            return
        # every prefix actually in the file, not only I/F: a
        # retirement NOTE is @N...@, and its high-water mark
        # belongs in HEAD too or a later deletion of that note
        # could let next_id reissue its number
        marks = {}
        for x in ged.by_id:
            m = ALLOC_XREF_RE.fullmatch(x)
            if m:
                pfx = m.group(1).upper()
                marks[pfx] = max(marks.get(pfx, 0), int(m.group(2)))
        for prefix, mx in sorted(marks.items()):
            cur = _last_issued(head0, prefix)
            if mx and (cur is None or cur < mx):
                _record_last_issued(head0, prefix, mx)
    _seed_head_marks()
    # snapshot after seeding: HEAD marks alone are not a change
    # the operations made, so a batch whose operations cancel
    # out is still a net no-op and writes nothing, marks included
    snap_before = _snap()
    if head0 is not None and head0.dirty:
        fingerprints[head0] = _fingerprint(head0)
        initial_fingerprints[head0] = fingerprints[head0]
    _errs, _warns = run_audit(ged)
    audit_before = {_flag_key(e) for e in _errs + _warns}
    before_i, before_f = ged.counts()
    prev_i, prev_f = before_i, before_f
    changes = []
    for op_label, op_mutate, expect_di, expect_df in ops:
        _shape_before = {b: (id(b.lines), len(b.lines))
                         for b in ged.blocks}
        try:
            got = op_mutate(ged)
        except ToolkitError as e:
            if len(ops) > 1 or op_label.startswith("batch line"):
                raise ToolkitError(f"{op_label}: {e}")
            raise
        except Exception as e:
            # an unexpected failure in a chapter is still that
            # operation's failure: name the batch line instead of
            # letting a bare traceback lose which line broke.
            # Nothing has been written at this point.
            raise ToolkitError(
                f"{op_label}: unexpected {type(e).__name__}: {e}; "
                "nothing was written.") from e
        if not got:
            if len(ops) == 1:
                return False, ["REFUSED: the chapter produced no changes; "
                               "nothing to do."]
            return False, [f"REFUSED: operation '{op_label}' produced no "
                           "changes; the whole batch was refused and "
                           "nothing was written."]
        current_blocks = set(ged.blocks)
        changed = current_blocks != known_blocks
        # a chapter that mutated a block without dirty, beside
        # another dirty block, escaped the dirty-only scan below
        # and its newly named ids were never reserved. A cheap
        # shape check (line-list identity and length) catches
        # appends, deletions and list replacement without
        # fingerprinting 72k blocks per operation
        for b in ged.blocks:
            if not b.dirty and b in _shape_before and \
                    _shape_before[b] != (id(b.lines), len(b.lines)):
                b.dirty = True
        for b in ged.blocks:
            if b.dirty:
                fp = _fingerprint(b)
                if fingerprints.get(b) != fp:
                    changed = True
                    # ids this operation newly named in text (a
                    # note, a place) stay retired for the rest of
                    # the batch: the allocator cache was seeded
                    # before they existed, so reserve them before
                    # a later line allocates again. Only a block
                    # whose fingerprint moved can name a new id;
                    # a block left dirty by an earlier line was
                    # already reserved then.
                    for _t, text in _folded_line_texts(b.lines):
                        ged.reserve_named_ids(text)
                fingerprints[b] = fp
        if not changed:
            # fallback, only on the would-be-refusal path: a
            # chapter that mutated without setting dirty still
            # counts as a change, and gets marked dirty so the
            # re-render cannot drop it
            for b in ged.blocks:
                fp = _fingerprint(b)
                if fingerprints.get(b) != fp:
                    changed = True
                    b.dirty = True
                    fingerprints[b] = fp
                    # same reservation the dirty path makes: ids
                    # this block newly names in text stay retired
                    # for later batch lines, dirty flag or not
                    for _t, text in _folded_line_texts(b.lines):
                        ged.reserve_named_ids(text)
        known_blocks = current_blocks
        if not changed:
            return False, [f"REFUSED: operation '{op_label}' reported a "
                           "change but left the file identical (a "
                           "no-op); the whole run was refused and "
                           "nothing was written."]
        # confirm blank anchors against this operation's line
        # set before the next one runs: an earlier line that
        # shifts indices (rename inserting GIVN/SURN) followed
        # by a later line replacing the blank-owning line left
        # the recorded owner position stale, and the end-of-run
        # prune read the replacement as a deletion beside an
        # unrelated insert and dropped the blank
        for b in ged.blocks:
            if b.dirty:
                b._prune_blank_owners()
        # per-operation counts, not only the batch total: one
        # line over-adding and another under-removing must not
        # cancel into a passing aggregate
        now_i, now_f = ged.counts()
        if (now_i - prev_i, now_f - prev_f) != (expect_di, expect_df):
            return False, [f"REFUSED: operation '{op_label}' changed "
                           f"counts by ({now_i - prev_i} people, "
                           f"{now_f - prev_f} families), not the "
                           f"announced ({expect_di}, {expect_df}); "
                           "the whole run was refused and nothing "
                           "was written."]
        prev_i, prev_f = now_i, now_f
        if len(ops) > 1:
            changes.append(f"[{op_label}]")
        changes.extend(got)
    # ids allocated by the operations themselves join the marks
    # too: seeding only before the ops left a new record's number
    # unrecorded, so deleting it outside the toolkit could let a
    # later allocation reissue it
    _seed_head_marks()
    expect_d_indi = sum(op[2] for op in ops)
    expect_d_fam = sum(op[3] for op in ops)
    after_i, after_f = ged.counts()
    if (after_i - before_i, after_f - before_f) != (expect_d_indi, expect_d_fam):
        return False, [f"REFUSED: counts delta ({after_i - before_i} people, "
                       f"{after_f - before_f} families) does not match the announced "
                       f"change ({expect_d_indi}, {expect_d_fam}). Original untouched."]
    if _snap() == snap_before:
        return False, ["REFUSED: the change would leave the file identical "
                       "(a no-op). Original untouched, no backup made."]
    # a chapter that mutated a block without setting dirty must
    # not lose the change to a raw re-render: any block whose
    # fingerprint moved is dirty, whatever the chapter remembered
    for b in ged.blocks:
        if not b.dirty and (b not in initial_fingerprints
                            or _fingerprint(b)
                            != initial_fingerprints[b]):
            # a block added by the operation is new even when the
            # chapter forgot dirty: without this it renders (raw
            # is empty) but skips touch, the line-length check in
            # verify_model, and the CHAN count
            b.dirty = True
    for b in ged.blocks:
        if b.dirty:
            b.touch()
    rendered, problems = verify_model(ged)
    if problems:
        return False, ["REFUSED: the change does not survive render and "
                       "re-parse verification. Original untouched."] + problems[:10]
    if rendered == orig_text:
        return False, ["REFUSED: the change would leave the file identical "
                       "(a no-op). Original untouched, no backup made."]
    _chars = head0.get1("CHAR") if head0 is not None else []
    declared = next((c for c in _chars
                     if c.strip() and c.strip().upper().replace("-", "")
                     not in ("UTF8", "UNICODE")), None)
    if declared and not rendered.isascii():
        # the whole file is written as UTF-8, so existing non-ASCII
        # text under a non-UTF-8 declaration garbles for readers of
        # that encoding just as newly introduced text would; the
        # master carries no HEAD and no CHAR, so this cannot refuse it
        where = ("introduces non-ASCII text into a file that has none"
                 if orig_text.isascii() else
                 "would rewrite existing non-ASCII text as UTF-8")
        return False, [f"REFUSED: the file declares CHAR {declared}, but "
                       f"the change {where}. Writing it as UTF-8 would "
                       "garble the text for readers of the declared "
                       "encoding; fix the CHAR declaration first. "
                       "Original untouched."]
    header = [f"{'REHEARSAL (dry run)' if dry_run else 'CHANGE'} on {os.path.basename(path)}:"]
    if head0 is not None and head0.dirty:
        header.append("  HEAD id high-water marks (_LAST<prefix>) "
                      + ("would be updated." if dry_run else "updated."))
    # the rehearsal names the CHAN restamp too: every changed
    # record is stamped at write time, which no chapter report
    # mentions, and a dry run claiming to print exactly what
    # would change must not leave it invisible
    stamped = [b for b in ged.blocks
               if b.dirty and b.type not in ("HEAD", "TRLR")]
    if stamped:
        header.append(
            f"  CHAN stamp {'would be ' if dry_run else ''}"
            f"updated on {len(stamped)} changed record(s).")
    header += [f"  - {c.lstrip()}" for c in changes]
    if dry_run and any("generated _UID " in c for c in changes):
        # the rehearsal generated that _UID in memory only; the
        # real run mints its own, so the value above is
        # provisional and will not match the written record
        header.append("  Generated _UID value(s) above are "
                      "provisional in a dry run; the real run "
                      "generates its own.")
    if getattr(ged, "mixed_newlines", False):
        header.append(
            "  WARNING: the file mixes line endings; this write "
            f"normalizes them all to {ged.newline!r}.")
    header.append(f"  People: {before_i} -> {after_i}; families: {before_f} -> {after_f}")
    _errs, _warns = run_audit(ged)
    new_flags = [e for e in _errs + _warns if _flag_key(e) not in audit_before]
    if new_flags:
        header.append("  New audit flags from this change (advisory):")
        header += [f"    ! {e}" for e in new_flags[:5]]
        if len(new_flags) > 5:
            header.append(f"    ! and {len(new_flags) - 5} more")
    # stale temp warning belongs in dry runs too: rehearsing is when
    # an operator can still clear a leftover before the real write
    d = os.path.dirname(os.path.abspath(path))
    tmp_prefix = f".{os.path.basename(path)}."
    try:
        stale = sorted(n for n in os.listdir(d)
                       if n.startswith(tmp_prefix)
                       and n.endswith(".tmp"))
    except OSError:
        stale = []
    if stale:
        header.append("  WARNING: stale toolkit temp file(s) beside "
                      "the GEDCOM, left untouched for manual review: "
                      + ", ".join(stale))
    if dry_run:
        return True, header + ["Dry run: rendered, encoded and re-checked in "
                               "memory; nothing was written."]
    backup_path, excess = make_backup(path, label)
    # not redundant with make_backup's own verify: that proves the
    # copy matches the file as it stood at backup time, this
    # proves it still matches the version the change was based on
    if sha256(backup_path) != start_hash:
        # the header must not still lead with "CHANGE on" when
        # nothing was applied
        header[0] = header[0].replace("CHANGE on", "ABORTED CHANGE on", 1)
        return False, header + ["ABORTED: the file changed on disk while the "
                                "change was being prepared, so the backup "
                                "does not match the version my change was "
                                "based on and it was not applied. The "
                                "backup of the newer on-disk version is "
                                f"kept as {os.path.basename(backup_path)} "
                                "for review."] + (
                                [f"  Backups beyond the newest {BACKUP_CAP} kept, oldest first, for the caller to trash: "
                                 + ", ".join(os.path.basename(p) for p in excess)]
                                if excess else [])
    header.append(f"  Backup made: {os.path.basename(backup_path)}")
    if excess:
        header.append(f"  Backups beyond the newest {BACKUP_CAP} kept, oldest first, for the caller to trash: "
                      + ", ".join(os.path.basename(p) for p in excess))
    fd, tmp = tempfile.mkstemp(dir=d, prefix=tmp_prefix, suffix=".tmp")
    _orig_mode = None
    _replaced = False
    def _restore_mode():
        # a failed or interrupted replace must leave the
        # original mode untouched too: the Windows chmod
        # below cleared read-only before the replace
        if os.name == "nt" and _orig_mode is not None \
                and not _replaced:
            try:
                os.chmod(path, _orig_mode)
            except OSError:
                pass

    def _unlink_tmp():
        # cleanup must never mask the real outcome: a temp that
        # cannot be removed stays for the stale-temp warning on
        # the next run to name. A read-only temp (Windows) is
        # made writable first or the unlink silently strands it.
        try:
            os.chmod(tmp, 0o600)
        except OSError:
            pass
        try:
            os.unlink(tmp)
        except OSError:
            pass
    try:
        try:
            stream = os.fdopen(fd, "wb")
        except BaseException:
            os.close(fd)
            raise
        with stream as f:
            f.write(rendered.encode("utf-8"))
            f.flush()
            os.fsync(f.fileno())
        # mode is copied after the replace, not onto the temp:
        # a read-only original would make the temp read-only,
        # and on Windows that blocks both the replace and the
        # cleanup unlink
        _orig_mode = os.stat(path).st_mode
        xattr_failures = []
        try:
            for attr in os.listxattr(path):
                try:
                    os.setxattr(tmp, attr, os.getxattr(path, attr))
                except OSError:
                    xattr_failures.append(attr)
        except (OSError, AttributeError):
            pass  # platform without xattrs; mode copied below
        check_ged = Gedcom(tmp)
        problems = run_check(check_ged)
        if problems:
            _unlink_tmp()
            header[0] = header[0].replace("CHANGE on", "FAILED CHANGE on", 1)
            return False, header + ["FAILED health check on the new copy; "
                                    "original left untouched."] + problems[:10]
        if _model_diff_problems(ged, check_ged):
            _unlink_tmp()
            header[0] = header[0].replace("CHANGE on", "FAILED CHANGE on", 1)
            return False, header + ["FAILED: the written copy does not match the "
                                    "verified change; original left untouched."]
        _mode_copied = False
        if os.name == "posix":
            # copy the mode onto the temp before the replace:
            # chmod after it left a window (or an interruption)
            # where the file stood at mkstemp's 0o600 instead of
            # the original mode. Windows keeps the post-replace
            # restore, a read-only temp blocks replace there
            try:
                os.chmod(tmp, _orig_mode)
                _mode_copied = True
            except OSError:
                pass
        if sha256(path) != start_hash:
            _unlink_tmp()
            header[0] = header[0].replace(
                "CHANGE on", "ABORTED CHANGE on", 1)
            return False, header + ["ABORTED at the last step: the file changed "
                                    "on disk during the write. Original left "
                                    "as the newer on-disk version."]
        if os.name == "nt":
            # a read-only destination blocks os.replace on
            # Windows; the write is authorized and backed up,
            # and the original mode is restored below
            try:
                os.chmod(path, 0o600)
            except OSError:
                pass
        for attempt in range(3):
            try:
                os.replace(tmp, path)
                _replaced = True
                break
            except PermissionError:
                # Windows: an indexer or antivirus holding the
                # file open can block the rename briefly
                if os.name != "nt" or attempt == 2:
                    _restore_mode()
                    _unlink_tmp()
                    header[0] = header[0].replace(
                        "CHANGE on", "FAILED CHANGE on", 1)
                    return False, header + [
                        "FAILED: the new copy could not replace "
                        "the original (permission denied, likely "
                        "another program holding it open); "
                        "original left untouched."]
                time.sleep(0.1 * (attempt + 1))
            except OSError as e:
                _restore_mode()
                _unlink_tmp()
                header[0] = header[0].replace(
                    "CHANGE on", "FAILED CHANGE on", 1)
                return False, header + [
                    f"FAILED: the new copy could not replace the "
                    f"original ({e}); original left untouched."]
        # post-replace restore only where the temp could not
        # carry the mode (Windows, or a failed pre-copy): on
        # POSIX with the mode already on the temp it is a
        # redundant second chmod
        if not _mode_copied:
            try:
                os.chmod(path, _orig_mode)
            except OSError:
                header.append(
                    "  WARNING: the written file's permissions "
                    "could not be restored to the original mode.")
        # fsync the directory so the rename itself survives a
        # power loss, not only the file contents (POSIX only;
        # Windows has no directory fd to sync)
        if os.name == "posix":
            try:
                dfd = os.open(d, os.O_RDONLY)
                try:
                    os.fsync(dfd)
                finally:
                    os.close(dfd)
            except OSError as e:
                if e.errno in (errno.EINVAL, errno.ENOTSUP,
                               errno.EOPNOTSUPP):
                    pass  # filesystem cannot sync directories
                else:
                    # the write already committed; name the weaker
                    # durability instead of hiding it
                    header.append(
                        "  WARNING: directory sync failed after the "
                        "write; the rename may not survive a power "
                        "loss.")
    except BaseException:
        _restore_mode()
        _unlink_tmp()
        raise
    if xattr_failures:
        header.append(
            "  WARNING: extended attributes not carried over: "
            + ", ".join(sorted(xattr_failures)))
    return True, header + ["Written and re-checked clean."]


# ---------- chapters (mutations) ----------

def _normalize_date_tokens(s):
    """Strip excess leading zeros from day and over-long year
    tokens ("005 MAY 1880" -> "5 MAY 1880", "00001" -> "1"),
    keeping a plain zero-padded year ("0880") as written."""
    out = []
    toks = s.upper().split()
    for i, tok in enumerate(toks):
        # a shorthand range bound is a day with no month after
        # it ("BET 05 AND 20 MAY 1880", "BET 15 MAY AND 05"):
        # the month-next test missed it and the zero-padded day
        # was written as-is, unlike "05 MAY 1880". Only a
        # one-or-two-digit token can be that day: a four-digit
        # token is a zero-padded year ("BET 0005 AND 0010",
        # "FROM 0020 TO 0030") and keeps its padding, like the
        # plain "0880" below.
        _shorthand_day = (
            len(tok) <= 2
            and re.fullmatch(r"0[0-9]+", tok)
            and 1 <= int(tok) <= 31
            and ((i > 0 and toks[i - 1] in ("BET", "FROM", "AND", "TO"))
                 or (i + 1 < len(toks)
                     and toks[i + 1] in ("AND", "TO"))))
        if re.fullmatch(r"0[0-9]+", tok) and (
                len(tok) > 4 or _shorthand_day
                or (i + 1 < len(toks) and toks[i + 1] in MONTHS)):
            tok = str(int(tok))
        out.append(tok)
    return " ".join(out)


def _date_identity_key(s):
    """Identity comparison for dedupe: _normalize_date_tokens
    keeps a plain zero-padded year ("0880") as written, which
    is right for writing but made "BEF 0880" not contained in
    "BEF 880" though both parse to the same interval. Strip
    excess leading zeros from every numeric token here."""
    return re.sub(r"\b0+(?=[0-9])", "",
                  _normalize_date_tokens(s or ""))


def _split_int_date(s):
    """INT <date> (<phrase>) -> (date, phrase or None), or None
    when s is not that shape. GEDCOM's interpreted date: the
    phrase is the original wording the date was interpreted
    from, so it is opaque like a date phrase and never
    uppercased or token-normalized. A bare INT <date> with no
    phrase is read leniently (exporters drop the phrase);
    an empty or nested phrase is malformed, not a phrase."""
    m = re.match(r"INT\s+(.+?)(?:\s*(\([^()]*\)))?$",
                 " ".join((s or "").split()), re.I)
    if not m:
        return None
    phrase = m.group(2)
    if phrase is not None and not phrase[1:-1].strip():
        return None
    return m.group(1).strip(), phrase


def check_date_input(s):
    """A date the toolkit writes must be one it can read back: a
    GEDCOM date its own parser understands (and a real calendar day),
    or a free phrase in parentheses. A parenthetical phrase is
    opaque: it is returned verbatim, case preserved, never
    uppercased like a real date. Anything else is refused rather
    than written neatly and wrongly."""
    if s is None:
        return None
    if not isinstance(s, str):
        raise ToolkitError(
            f"REFUSED: date {s!r} is not text.")
    s = s.strip()
    if not s:
        raise ToolkitError("REFUSED: date value is empty.")
    if _is_date_phrase(s):
        return s
    d = parse_ged_date(s)
    if _is_impossible(d):
        raise ToolkitError(
            f"REFUSED: '{s}' is not a real calendar date.")
    if d is not None:
        _int = _split_int_date(s)
        if _int is not None:
            # normalize the interpreted date, keep its phrase
            # verbatim: token normalization would uppercase the
            # original wording the phrase exists to preserve
            return _normalize_date_tokens(
                "INT " + _int[0]) + \
                (f" {_int[1]}" if _int[1] else "")
        # GEDCOM days carry no leading zero ("5 MAY 1880", never
        # "05 MAY 1880"); a zero-padded day typed by the operator
        # normalizes instead of being written as-is
        return _normalize_date_tokens(s)
    raise ToolkitError(
        f"REFUSED: '{s}' is not a date the toolkit can verify. Use a "
        "GEDCOM date (for example 5 MAY 1880, ABT 1880, "
        "INT 1880 (phrase), BEF 1900, "
        "BET 1880 AND 1890) or a phrase in parentheses.")


def parse_event(spec, allow_clear=False):
    """'DATE', 'DATE|PLACE' or '|PLACE' (place only) -> (date,
    place, clear_date, clear_place). Each part is sanitized
    on its own, so a leading @ in the place cannot slip past a check
    that only looked at the start of the whole string.

    A "-" side clears that element of an existing event, and is
    only accepted with allow_clear (set-fact, set-family-fact):
    a chapter creating a new event has nothing to clear, and
    writing "-" into PLAC would record the sentinel as a place.
    An empty side is never a clear: "1880|" stays a refusal, so
    a trailing-pipe typo cannot delete a place."""
    if spec is None:
        return None, None, False, False
    if isinstance(spec, str) and not spec.strip():
        # an empty spec is a typo, not the absence None means:
        # check_date_input refuses it, and so does this door
        raise ToolkitError("REFUSED: event value is empty.")
    if not isinstance(spec, str):
        raise ToolkitError(
            f"REFUSED: event value {spec!r} is not text.")
    # control characters refuse on the raw spec, before the
    # strip() calls below could silently eat a trailing tab or
    # newline a direct caller passed; plain spaces still trim
    clean_value("event", spec)
    if "|" in spec:
        d, p = spec.split("|", 1)
        if "|" in p:
            # one separator only: a second pipe is an operator
            # typo, not a place name, and writing it into PLAC
            # would record the typo as fact
            raise ToolkitError(
                "REFUSED: event value carries more than one '|'.")
        d, p = d.strip(), p.strip()
        if d == "-" and not p:
            raise ToolkitError(
                "REFUSED: '-|' clears the date but names no place; "
                "write '-|PLACE' to clear the date and set a place, "
                "or '-|-' to clear both.")
        if not d and p == "-":
            raise ToolkitError(
                "REFUSED: '|-' clears the place but names no date; "
                "write 'DATE|-' to clear the place and set a date, "
                "or '-|-' to clear both.")
        if (d and not p) or (not d and not p):
            raise ToolkitError(
                "REFUSED: event value has an empty side of '|'; "
                "write '-|PLACE', 'DATE|-' or '-|-' to clear.")
        clear_date, clear_place = d == "-", p == "-"
        if (clear_date or clear_place) and not allow_clear:
            raise ToolkitError(
                "REFUSED: '-' clears an existing date or place and "
                "belongs to set-fact or set-family-fact; this "
                "chapter creates a new event, so there is nothing "
                "to clear.")
        date = None if clear_date else check_date_input(
            clean_value("date", d) or None)
        place = None if clear_place else clean_value("place", p) or None
        return date, place, clear_date, clear_place
    if spec.strip() == "-":
        raise ToolkitError(
            "REFUSED: '-' alone clears nothing by itself; write "
            "'-|PLACE' to clear the date, 'DATE|-' to clear the "
            "place, or '-|-' to clear both.")
    return check_date_input(
        clean_value("date", spec.strip()) or None), None, False, False


def _event_lines_from_parsed(tag, date, place):
    # parse_event already caps each part; this is the write
    # point, so a direct caller handing parsed values in gets
    # the same cap instead of an over-long DATE/PLAC line
    for what, val in (("date", date), ("place", place)):
        if val and len(val.encode("utf-8")) > MAX_VALUE_BYTES:
            raise ToolkitError(
                f"REFUSED: {what} is over {MAX_VALUE_BYTES} bytes; "
                f"GEDCOM lines cap at {MAX_LINE_BYTES}.")
    lines = [[1, tag, ""]]
    if date:
        lines.append([2, "DATE", date])
    if place:
        lines.append([2, "PLAC", place])
    return lines



# clean_value length exemptions, by caller label. These are not
# uncapped values: note text is wrapped into CONT/CONC chunks by
# ch_add_note, and event/value/marriage specs are split by
# parse_event, whose date and place parts are capped there and
# again at the _event_lines_from_parsed write point. A new label
# belongs here only with that same downstream cap named.
_LENGTH_EXEMPT_WHATS = ("note text", "event", "value", "marriage")


def clean_value(what, s):
    """User-supplied text that will be written into the file. A newline
    or a leading @ could inject whole records into the render, and
    control characters or Unicode line separators break other tools,
    so all of them are refused outright."""
    if s is None:
        return None
    if not isinstance(s, str):
        raise ToolkitError(
            f"REFUSED: {what} must be text, got {type(s).__name__}.")
    # a lone surrogate is not writable text: utf-8 cannot encode
    # it, so note text (length-exempt here) carried one through
    # to a UnicodeEncodeError at write time instead of a clean
    # refusal, and a capped value crashed on the length encode
    # below. Name the code points only; embedding the raw text
    # would put the surrogate in the refusal itself.
    _surrogates = sorted({f"U+{ord(c):04X}" for c in s
                          if 0xD800 <= ord(c) <= 0xDFFF})
    if _surrogates:
        raise ToolkitError(
            f"REFUSED: {what} contains a lone surrogate "
            f"({', '.join(_surrogates)}), which cannot be "
            "written safely as UTF-8 text.")
    # note text may carry newlines: ch_add_note turns them into
    # CONT paragraph lines, never writes them raw
    bad = [c for c in s if _is_control_char(c)
           and not (what == "note text" and c in "\r\n")]
    if what not in _LENGTH_EXEMPT_WHATS and len(s.encode("utf-8")) > MAX_VALUE_BYTES:
        raise ToolkitError(
            f"REFUSED: {what} is over {MAX_VALUE_BYTES} bytes; "
            f"GEDCOM lines cap at {MAX_LINE_BYTES}.")
    if bad:
        names = {"\t": "TAB", "\r": "CR", "\n": "LF", "\x0b": "VT",
                 "\x0c": "FF", "\x85": "NEL", "\u2028": "line separator",
                 "\u2029": "paragraph separator"}
        named = ", ".join(sorted(
            {f"{names.get(c, 'control character')} (U+{ord(c):04X})"
             for c in bad}))
        raise ToolkitError(
            f"REFUSED: {what} contains a control character that "
            f"cannot be written safely: {named}: {s!r}")
    if s.strip().startswith("@"):
        raise ToolkitError(
            f"REFUSED: {what} contains a leading @, which cannot "
            f"be written safely: {s!r}")
    return s


def check_name_part(what, part):
    """A name part the toolkit writes into a NAME line. A slash
    would break the surname markers, and an @ anywhere in the part
    reads as a cross-reference token to other tools (GEDCOM wants
    a literal @ doubled, and no real name carries one), so both
    are refused rather than written into the name."""
    if part and "/" in part:
        raise ToolkitError(
            f"REFUSED: the {what} contains a slash, which GEDCOM "
            "uses to mark off the surname and would corrupt the name.")
    if part and "@" in part:
        raise ToolkitError(
            f"REFUSED: the {what} contains an @, which GEDCOM uses "
            "to mark cross-references and would corrupt the name.")


def _line_value_matches(v, value):
    """One matching rule for drop_lines_with_subtrees and
    _subtrees_under, so the lines a caller names are exactly the
    lines the drop removes: an xref value compares stripped and
    case-insensitively, any other value exactly."""
    if value is None:
        return True
    if isinstance(value, str) and value.strip().startswith("@"):
        return _xref_key(v) == _xref_key(value)
    return v == value


def drop_lines_with_subtrees(lines, level, tag, value):
    """Remove every (level, tag, value) line together with the lines
    subordinate to it (level greater, up to the next line of level
    less or equal). Removing a bare level-1 line alone would orphan
    its children onto the previous line."""
    out = []
    i = 0
    while i < len(lines):
        lv, t, v = lines[i]
        if lv == level and t == tag and _line_value_matches(v, value):
            i = _span_end(lines, i, level)
            continue
        out.append(lines[i])
        i += 1
    return out


def _subtrees_under(lines, level, tag, value=None):
    """[(header line, subordinate lines)] for EVERY line matching
    (level, tag, value). Duplicate link lines are a health-gate
    problem, but a direct chapter caller can still meet them, and
    drop_lines_with_subtrees removes every copy: a caller naming
    or carrying the detail under a link must see all copies, not
    break after the first and drop the rest unreported."""
    out = []
    i = 0
    while i < len(lines):
        lv, t, v = lines[i]
        if lv == level and t == tag and _line_value_matches(v, value):
            j = _span_end(lines, i, level)
            out.append((list(lines[i]),
                        [list(ln) for ln in lines[i + 1:j]]))
            i = j
        else:
            i += 1
    return out


_NONBIO_VALUES = ("adopted", "adoptive", "adoption",
                  "foster", "fostered")


def _nonbio_text(text):
    """Canonical PEDI/_FREL/_MREL value, mirroring gedcom_check:
    "Adopted", " adopted ", "adoptive", "fostered", "adopted."
    and CONC-split forms are the same fact; exact matching read
    those as biological."""
    text = " ".join((text or "").split()).casefold().strip(" .,;:")
    first = text.split(" ", 1)[0].strip(" .,;:") if text else ""
    return first in _NONBIO_VALUES


def _subtree_tag_values(sub, tag):
    """Values of tag lines in a subordinate-line list, CONC/CONT
    continuations folded back in."""
    out = []
    for i, (lv, t, v) in enumerate(sub):
        if t != tag:
            continue
        parts = [v]
        for lv2, t2, v2 in sub[i + 1:]:
            if lv2 <= lv:
                break
            if t2 == "CONC":
                parts.append(v2)
            elif t2 == "CONT":
                parts.append(" " + v2)
        out.append("".join(parts))
    return out


def _is_nonbio_child(child, fam, parent_tag=None):
    """Adopted or foster in this family, optionally for one
    parent slot only, mirroring gedcom_check.is_nonbio: PEDI
    under the FAMC link to it (both parents), an ADOP event
    naming it (its FAMC ADOP subtag HUSB, WIFE or BOTH says
    which parent adopted; absent means both), or the
    family-side _FREL/_MREL under the CHIL line (that slot).
    An ADOP naming no family exempts nothing here."""
    def slot_ok(slots):
        return parent_tag is None or parent_tag in slots
    for header, sub in _subtrees_under(child.lines, 1, "FAMC"):
        if _xref_key(header[2]) != _xref_key(fam.xref):
            continue
        if any(_nonbio_text(v)
               for v in _subtree_tag_values(sub, "PEDI")):
            return True
    for _header, sub in _subtrees_under(child.lines, 1, "ADOP"):
        for i, (lv, t, v) in enumerate(sub):
            if t != "FAMC" or _xref_key(v) != _xref_key(fam.xref):
                continue
            # fold CONC/CONT on the 3 ADOP value like PEDI and
            # _FREL/_MREL (and gedcom_check.is_nonbio): a slot
            # split as HUS + CONC B read raw names no slot and
            # exempted both parents
            _seg = []
            for _ln in sub[i + 1:]:
                if _ln[0] <= lv:
                    break
                _seg.append(_ln)
            _who_vals = _subtree_tag_values(_seg, "ADOP")
            who = " ".join(_who_vals[0].split()).upper() \
                .strip(" .,;:") if _who_vals else ""
            slots = {"HUSB", "WIFE"} if who not in ("HUSB", "WIFE") \
                else {who}
            if slot_ok(slots):
                return True
    for header, sub in _subtrees_under(
            fam.lines, 1, "CHIL", child.xref):
        for tag, slot in (("_FREL", "HUSB"), ("_MREL", "WIFE")):
            if slot_ok({slot}) and any(
                    _nonbio_text(v)
                    for v in _subtree_tag_values(sub, tag)):
                return True
    return False


def _chan_detail(sub_lines):
    """Lines under a CHAN header that are not the standard stamp:
    DATE or TIME at level 2, and TIME at level 3 only when it
    sits under that DATE. A TIME under some other level-2 line
    is detail hanging under CHAN, not stamp noise, so removal
    chapters name it instead of exempting it by tag alone."""
    out = []
    parent = None
    for lv, t, v in sub_lines:
        if lv == 2:
            parent = t
            if t in ("DATE", "TIME"):
                continue
        elif lv == 3 and t == "TIME" and parent == "DATE":
            continue
        out.append((lv, t, v))
    return out


def _note_spans(lines):
    """Copies of every level-1 NOTE block with its subordinate
    lines, in file order. One collector for merge pre-validation
    and the mutation itself, so the notes predicted are the
    notes moved."""
    out = []
    i = 0
    while i < len(lines):
        if lines[i][0] == 1 and lines[i][1] == "NOTE":
            j = _span_end(lines, i, 1)
            out.append([list(ln) for ln in lines[i:j]])
            i = j
        else:
            i += 1
    return out


def _level1_spans(lines):
    """[(header, subordinate lines)] for every level-1 line, in
    file order. One span walker for the merge inventory and the
    remove-person report, so both name the same subtrees."""
    out = []
    for i, ln in enumerate(lines):
        if ln[0] == 1:
            j = _span_end(lines, i, 1)
            out.append((ln, lines[i + 1:j]))
    return out


def ch_add_person(ged, a):
    # type-check before stripping: a direct caller passing a
    # non-string gets the clean refusal, not an AttributeError
    clean_value("given name", a.given)
    clean_value("surname", a.surname)
    clean_value("FamilySearch id", a.fsid)
    if a.fsid is not None and not a.fsid.strip():
        raise ToolkitError(
            "REFUSED: --fsid value is empty; omit it or give "
            "the FamilySearch id.")
    # normalized copies only: a direct caller's namespace is
    # theirs, and rewriting it in place surprises a caller who
    # reuses it for the next add
    given = (a.given or "").strip()
    surname = (a.surname or "").strip() or None
    fsid = a.fsid.strip() if a.fsid is not None else None
    if fsid is not None and not re.fullmatch(
            r"[A-Za-z0-9]{4}-[A-Za-z0-9]{3}", fsid):
        raise ToolkitError(
            f"REFUSED: --fsid {fsid!r} is not a FamilySearch id "
            "(four letters/digits, hyphen, three letters/digits).")
    sex = a.sex
    for part, what in ((given, "given name"), (surname, "surname")):
        check_name_part(what, part)
    for spec in (a.birth, a.baptism, a.death, a.burial):
        clean_value("event", spec)
    if not given and not surname:
        raise ToolkitError("REFUSED: a new person needs at least a given "
                           "name or a surname.")
    if sex is not None:
        # an explicit empty sex refuses like an empty fsid,
        # instead of silently meaning "not recorded"
        sex = str(sex).strip().upper()
        if sex not in ("M", "F", "U"):
            raise ToolkitError(
                f"REFUSED: sex {sex!r} is not M, F or U; "
                "omit it or give M, F or U.")
    # INDI/FAM only, as run_audit's duplicate check reads it:
    # a stray _FSFTID on a NOTE or SOUR record is not a shared
    # identity and must not refuse a new person
    if fsid and any(fsid.upper() == v.strip().upper()
                    for b in ged.blocks if b.type in ("INDI", "FAM")
                    for v in b.get1("_FSFTID")):
        raise ToolkitError(f"REFUSED: FamilySearch id {fsid} already in file.")
    if given and surname:
        name = f"{given} /{surname}/"
    elif surname:
        name = f"/{surname}/"
    else:
        name = given
    if len(name.encode("utf-8")) > MAX_VALUE_BYTES:
        raise ToolkitError(f"REFUSED: the combined NAME line is over {MAX_VALUE_BYTES} bytes.")
    # parse each event spec once, before allocating the id: a
    # refused spec must not burn an id in a direct caller's
    # allocator cache. The lines, the duplicate-birth check
    # and the report summary all read the same parsed value
    parsed_events = []
    for tag, flag, spec in (("BIRT", "--birth", a.birth),
                            ("CHR", "--baptism", a.baptism),
                            ("DEAT", "--death", a.death),
                            ("BURI", "--burial", a.burial)):
        if spec is not None and not spec.strip():
            raise ToolkitError(
                f"REFUSED: {flag} value is empty; "
                "omit it or give a date or place.")
        if spec:
            date, place, *_clear = parse_event(spec)
            parsed_events.append((tag, date, place))
    new_id = ged.next_id("I")
    b = Block(new_id, "INDI")
    b.lines.append([0, "INDI", ""])  # header rendered from xref
    b.lines.append([1, "NAME", name])
    if given:
        b.lines.append([2, "GIVN", given])
    if surname:
        b.lines.append([2, "SURN", surname])
    if sex:
        b.lines.append([1, "SEX", sex])
    new_uid = uuid.uuid4().hex.upper()
    b.lines.append([1, "_UID", new_uid])
    if fsid:
        b.lines.append([1, "_FSFTID", fsid.upper()])
    for tag, date, place in parsed_events:
        b.lines.extend(_event_lines_from_parsed(tag, date, place))
    b.dirty = True
    # warn, never refuse: same-name overlapping-birth people are real
    # (twins, cousins), but a re-run script creating a twin record
    # should say so in the report instead of passing silently
    warn = []
    _plain_warn = False
    _birth_interval = False
    birth = next(((d, p) for t, d, p in parsed_events
                  if t == "BIRT"), None)
    if birth:
        new_date = birth[0]
        parsed = parse_ged_date(new_date) if new_date else None
        _birth_interval = bool(parsed and len(parsed) == 3)
        if _birth_interval:
            norm = _norm_name(name)
            for other in ged.blocks:
                if other.type != "INDI":
                    continue
                if norm not in {_norm_name(n)
                                for n in other.get1("NAME")}:
                    continue
                # every BIRT block, not only the first: an
                # undated first BIRT must not hide a dated
                # second one from the duplicate warning
                _obs = []
                _cur = False
                for _lv, _t, _v in other.lines:
                    if _lv == 1:
                        _cur = (_t == "BIRT")
                    elif _lv == 2 and _cur and _t == "DATE":
                        _obs.append(parse_ged_date(_v))
                _intervals = [ob for ob in _obs
                              if ob and len(ob) == 3]
                if not _intervals:
                    # either side lacking a birth interval warns:
                    # the new record is dated but this same-name
                    # record is not (no BIRT, undated, or a date
                    # phrase), so no overlap test can clear it,
                    # mirroring the undated-new-record fallback
                    # below instead of passing silently
                    _w = other.xref or "(record with no id)"
                    if _w not in warn:
                        warn.append(_w)
                    _plain_warn = True
                for ob in _intervals:
                    # interval overlap, open ends included:
                    # BEF 1900 overlaps an 1850 birth, not
                    # only a 1900 one
                    lo = max([d for d in (parsed[0], ob[0])
                              if d], default=None)
                    hi = min([d for d in (parsed[1], ob[1])
                              if d], default=None)
                    if lo is None or hi is None or lo <= hi:
                        _w = other.xref or "(record with no id)"
                        if _w not in warn:
                            warn.append(_w)
    if not _birth_interval:
        # no birth interval to overlap (no birth, a place only,
        # or a date phrase like "(spring 1880)" that parses to
        # no interval): a same-name record is still
        # worth naming, a re-run script's twin has no date either
        _norm = _norm_name(name)
        warn = [o.xref or "(record with no id)" for o in ged.blocks
                if o.type == "INDI" and _norm in
                {_norm_name(n) for n in o.get1("NAME")}]
        _same_name_only = bool(warn)
    else:
        # a warning earned by a missing interval on the other
        # side is a same-name warning, not an overlap one; the
        # message must not claim an interval test that never ran
        _same_name_only = _plain_warn
    ged.add_block(b)
    out = [f"Add person {new_id}: {name}"]
    # dry-run report names every supplied fact, not only the name:
    # rehearsing is when the operator checks the details
    details = [f"generated _UID {new_uid}"]
    if sex:
        details.append(f"sex {sex}")
    if fsid:
        details.append(f"FamilySearch ID {fsid.upper()}")
    for tag, d, pl in parsed_events:
        # report what will be written, not the raw typing:
        # the date normalizes (case, zero-padded day) on the
        # way in, and a rehearsal showing the raw spec would
        # not match the written record
        shown = d or ""
        if pl:
            shown = f"{shown}|{pl}" if shown else f"|{pl}"
        details.append(f"{tag} {shown}")
    out.append(f"  with {'; '.join(details)}")
    if warn:
        out.append(f"  WARNING: possible duplicate of "
                   f"{', '.join(warn)} (same name"
                   + ("" if _same_name_only else
                      " and overlapping birth-date interval")
                   + "); added anyway, review before linking")
    return out


OWNER_GATED_CHAPTERS = {"remove-family", "unlink-spouse", "remove-person"}


def require_approved(a, chapter):
    """the owner-gated chapters require --approved <case-id>: the audit
    trail for a case he flagged and approved. Returns the case id."""
    case = getattr(a, "approved", None)
    if case is None or not str(case).strip():
        raise ToolkitError(
            f"REFUSED: {chapter} is the owner-gated and requires "
            "--approved <case-id> naming the case the owner approved.")
    case = str(case).strip()
    clean_value("approval case id", case)
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", case):
        raise ToolkitError(
            "REFUSED: the approval case id must start with a "
            "letter or digit and carry only letters, digits, "
            "underscore, dot or hyphen; a flag-shaped value "
            "like --dry-run is a misplaced flag, not a case.")
    if len(case) > 64:
        raise ToolkitError(
            "REFUSED: the approval case id is over 64 characters; "
            "use a short case name.")
    return case


def ch_marry(ged, a):
    for _what, _who in (("husband", a.husband), ("wife", a.wife)):
        if not isinstance(_who, str) or not _who.strip():
            raise ToolkitError(
                f"REFUSED: --{_what} must be a person id, "
                f"got {_who!r}.")
    clean_value("marriage", a.marriage)
    if a.marriage is not None and not a.marriage.strip():
        raise ToolkitError(
            "REFUSED: --marriage value is empty; omit it or "
            "give a date or place.")
    # resolved compare, not string identity: a direct caller who
    # bypasses _resolve_args can pass @i1@ and @I1@ for one person
    if _xref_key(ged.resolve(a.husband)) == _xref_key(ged.resolve(a.wife)):
        raise ToolkitError("REFUSED: husband and wife are the same person.")
    h_id, w_id = ged.resolve(a.husband), ged.resolve(a.wife)
    husb, wife = ged.by_id.get(h_id), ged.by_id.get(w_id)
    if husb is None or husb.type != "INDI":
        raise ToolkitError(f"No such person: {a.husband}")
    if wife is None or wife.type != "INDI":
        raise ToolkitError(f"No such person: {a.wife}")
    h_sex, w_sex = _sex_set(husb), _sex_set(wife)
    for _who, _sexes in ((husb, h_sex), (wife, w_sex)):
        if len(_sexes) > 1:
            raise ToolkitError(
                f"REFUSED: {_who.xref} carries conflicting sex "
                f"lines ({', '.join(sorted(_sexes))}); which one "
                "is right is an identity question, and "
                "--allow-same-sex does not settle it. Flag the "
                "record to the owner.")
    inverted = "F" in h_sex or "M" in w_sex
    same_sex_override = False
    if inverted:
        # both slots inverted is a swapped husband/wife pair, not a
        # same-sex couple; the override never seats that
        if "F" in h_sex and "M" in w_sex:
            raise ToolkitError(
                "REFUSED: husband/wife sex looks inverted for the "
                "slots; swap --husband and --wife.")
        if not getattr(a, "allow_same_sex", False):
            raise ToolkitError(
                "REFUSED: husband/wife sex looks inverted for the "
                "slots. For a same-sex couple, pass "
                "--allow-same-sex explicitly.")
        # the override asserts a same-sex couple; with one sex
        # unknown or U it cannot tell that from a swapped pair
        # whose other record simply never recorded a sex, and
        # seating that would wave the swapped-pair guard through
        if not (h_sex and h_sex == w_sex and h_sex <= {"M", "F"}):
            raise ToolkitError(
                "REFUSED: --allow-same-sex needs both sexes "
                f"recorded and the same (husband "
                f"{', '.join(sorted(h_sex)) or 'unknown'}, wife "
                f"{', '.join(sorted(w_sex)) or 'unknown'}); with "
                "one unknown it cannot tell a same-sex couple "
                "from a swapped husband/wife pair. Record the "
                "missing sex first, or swap the slots.")
        same_sex_override = True
    for f in ged.blocks:
        if f.type == "FAM":
            pair = {_xref_key(ged.resolve(x))
                    for x in f.get1("HUSB") + f.get1("WIFE")
                    if x.strip()}
            if {_xref_key(h_id), _xref_key(w_id)} <= pair:
                raise ToolkitError(
                    f"REFUSED: {h_id} and {w_id} already have a "
                    f"family together: {f.xref}.")
    # warn, never refuse: cousin marriages are ordinary history and
    # share ancestors without either spouse descending from the
    # other, but a spouse who is the other's ancestor is almost
    # certainly a seating error, so it is named in the report
    # instead of passing silently
    warn = None
    shared_famc = {_xref_key(ged.resolve(x))
                   for x in husb.get1("FAMC") if x.strip()} & \
        {_xref_key(ged.resolve(x))
         for x in wife.get1("FAMC") if x.strip()}
    if shared_famc:
        warn = (f"{h_id} and {w_id} share childhood family "
                f"{ged.resolve(sorted(shared_famc)[0])} "
                "(siblings or half-siblings)")
    elif _xref_key(h_id) in ancestor_ids(ged, w_id):
        warn = f"{h_id} is an ancestor of {w_id}"
    elif _xref_key(w_id) in ancestor_ids(ged, h_id):
        warn = f"{w_id} is an ancestor of {h_id}"
    # parse before allocating: a refused marriage spec must
    # not burn a family id in a direct caller's cache
    marriage_date = marriage_place = None
    if a.marriage:
        # a.marriage is non-empty here and parse_event refuses
        # empty or clear sides, so at least one of date/place
        # is always set; no separate empty check is reachable
        marriage_date, marriage_place, *_clear = \
            parse_event(a.marriage)
    fid = ged.next_id("F")
    fam = Block(fid, "FAM")
    fam.lines = [[0, "FAM", ""], [1, "HUSB", h_id], [1, "WIFE", w_id]]
    if a.marriage:
        fam.lines.extend(_event_lines_from_parsed(
            "MARR", marriage_date, marriage_place))
    fam_uid = uuid.uuid4().hex.upper()
    fam.lines.append([1, "_UID", fam_uid])
    ged.add_block(fam)
    fam.dirty = True
    for person in (husb, wife):
        person.lines.append([1, "FAMS", fid])
        person.dirty = True
    out = [f"Add family {fid}: {h_id} + {w_id}",
           f"  generated _UID {fam_uid}"]
    if a.marriage:
        _md, _mp = marriage_date or "", marriage_place or ""
        shown = f"{_md}|{_mp}" if _md and _mp else \
            f"|{_mp}" if _mp else _md
        out.append(f"  marriage {shown}")
    if same_sex_override:
        out.append("  same-sex override used (--allow-same-sex)")
    if warn:
        out.append(f"  WARNING: {warn}; married anyway, "
                   "review the seating")
    return out


def check_child_seating(ged, child_id, fam):
    """Refusals shared by seat-child and move-child: the child must not
    be a spouse of the family, and must not be an ancestor of either
    spouse (which would make a parent-child cycle)."""
    if fam.has1("HUSB", child_id) or fam.has1("WIFE", child_id):
        raise ToolkitError(
            f"REFUSED: {child_id} is a spouse in {fam.xref}; a spouse "
            "cannot also be seated as its child.")
    # one walk per distinct spouse: the same person listed in
    # both slots (an unhealthy file) needs no second walk, and
    # a blank slot names nobody
    spouses = list({_xref_key(x): x
                    for x in fam.get1("HUSB") + fam.get1("WIFE")
                    if x.strip()}.values())
    ancestors = {_xref_key(x) for x in spouses}
    for sp in spouses:
        ancestors |= ancestor_ids(ged, sp)
    if _xref_key(child_id) in ancestors:
        raise ToolkitError(
            f"REFUSED: {child_id} is an ancestor of a spouse in "
            f"{fam.xref}; seating them as its child would make a cycle.")


def ch_seat_child(ged, a):
    child, fam = ged.by_id.get(ged.resolve(a.child)), ged.by_id.get(ged.resolve(a.family))
    if child is None or child.type != "INDI":
        raise ToolkitError(f"No such person: {a.child}")
    if fam is None or fam.type != "FAM":
        raise ToolkitError(f"No such family: {a.family}")
    existing = child.get1("FAMC")
    if child.has1("FAMC", fam.xref):
        raise ToolkitError(f"{child.xref} already names {fam.xref} as "
                           "their childhood family.")
    if existing:
        raise ToolkitError(
            f"REFUSED: {child.xref} already has parents in "
            f"{', '.join(ged.resolve(x) for x in existing)}. Moving a "
            "child between families is the move-child chapter "
            "(delegated), not seat-child.")
    check_child_seating(ged, child.xref, fam)
    if fam.has1("CHIL", child.xref):
        raise ToolkitError(f"{child.xref} is already seated in {fam.xref}.")
    fam.lines.append([1, "CHIL", child.xref])
    fam.dirty = True
    child.lines.append([1, "FAMC", fam.xref])
    child.dirty = True
    return [f"Seat {child.xref} as child of family {fam.xref}"]


def _value_tokens(value):
    """Ordered comparison tokens for dedupe-event: NFC, casefolded,
    split on punctuation and spaces. Order matters: a duplicate
    place must appear as a contiguous run inside the kept place
    ("Exampletown" inside "St. Andrew's United Cemetery,
    Exampletown, Pontiac"), never as a bag of words that
    happens to share tokens in another order or arrangement."""
    # an @xref@ token stays whole: "Town @I99@" is not the
    # place "Town I99", and stripping the @ signs called the
    # pointer duplicate contained in the bare word
    return re.findall(
        r"@[^@\s]+@|[^\W_]+",
        unicodedata.normalize("NFC", value or "").casefold())


def _place_identity_key(value):
    """Identity comparison for a sourced duplicate PLAC in
    dedupe-event: NFC, casefolded, whitespace folded and comma
    spacing normalized, but every punctuation mark and comma
    kept in place. Token identity alone called "Paris, ---"
    identical to "Paris" and "Paris, France" identical to
    "Paris France", so promoting the sourced copy silently
    dropped the punctuation-only component or the comma that
    split the place into components. Case, spacing and a
    decomposed accent are still the same place written two
    ways; punctuation is part of what was written."""
    return re.sub(
        r"\s*,\s*", ",",
        " ".join(unicodedata.normalize(
            "NFC", value or "").casefold().split()))


def ch_dedupe_event(ged, a):
    """Remove duplicate DATE/PLAC lines under one event, and
    repeated event blocks, when removal is provably no-loss.

    The first event block and, inside it, the first DATE and PLAC
    are what every toolkit reader already uses, so audit and
    reports read those until this repair runs. The kept line is
    normally that first one; a bare or weaker first line is the
    exception, dropped in favour of a later sourced or fuller
    duplicate that contains it. A duplicate line, or a whole
    repeated block, is removed only when the kept value already
    contains it (a DATE whose
    interval contains the kept date's interval, so a broader or
    equal duplicate; a PLAC whose whole comma components appear
    in order inside the kept place) and it carries no subordinate lines
    (no citations,
    no notes, no coordinates). A duplicate carrying detail, a
    value the kept line does not already contain, or any other
    level-2 tag in a repeated block is a refusal, never a quiet
    loss. Every removed line is named in the report."""
    record = ged.by_id.get(ged.resolve(a.record))
    if record is None or record.type not in ("INDI", "FAM"):
        raise ToolkitError(f"No such person or family: {a.record}")
    event = (a.event or "").strip().upper()
    allowed = ({"MARR", "DIV"} if record.type == "FAM"
               else PERSON_EVENT_TAGS)
    if event not in allowed:
        raise ToolkitError(
            f"REFUSED: dedupe-event covers "
            f"{', '.join(sorted(allowed))} on a {record.type} "
            f"record; got {a.event!r}.")
    lines = record.lines
    starts = [i for i, (lv, t, v) in enumerate(lines)
              if lv == 1 and t == event]
    if not starts:
        raise ToolkitError(
            f"REFUSED: {record.xref} has no {event} event to dedupe.")
    spans = [(s, _span_end(lines, s, 1)) for s in starts]

    def entries(span):
        """Level-2 entries of an event span as (index, end) pairs,
        end exclusive, subordinates included in the span."""
        s, e = span
        out = []
        i = s + 1
        while i < e:
            if lines[i][0] == 2:
                j = _span_end(lines, i, 2, e)
                out.append((i, j))
                i = j
            else:
                i += 1
        return out

    def subset_of(dup, kept, tag=None):
        if tag == "HEADER":
            # a repeated block's header value must match exactly:
            # an empty duplicate header is not contained in a kept
            # "Y" (nor the reverse), whatever the DATE/PLAC say
            return (dup or "").strip().upper() == \
                (kept or "").strip().upper()
        if tag in ("DATE", "PLAC") and not (dup or "").strip():
            # an empty duplicate says nothing the kept line does
            # not already say, whichever side it sits on, and two
            # empty lines are contained by identity
            return True
        if tag == "DATE":
            if _is_date_phrase(dup) or _is_date_phrase(kept):
                # a parenthetical phrase is opaque, as in
                # _apply_event: token normalization would
                # uppercase and strip leading zeros inside it
                # and call "(circa 05 MAY 1880)" identical to
                # "(CIRCA 5 MAY 1880)". Case and spacing only.
                return " ".join((dup or "").split()).casefold() == \
                    " ".join((kept or "").split()).casefold()
            _period_re = r"(FROM|TO)\b"
            if bool(re.match(_period_re, (dup or "").strip().upper())) != \
                    bool(re.match(_period_re,
                                  (kept or "").strip().upper())):
                # a FROM..TO period and a point/range date mean
                # different things: the period containing the
                # point is not a vaguer duplicate of it
                return False
            _int_phrase = re.match(
                r"INT\b.*\(\s*([^()]*\S)\s*\)\s*$",
                (dup or "").strip(), re.IGNORECASE)
            if _int_phrase and " ".join(
                    _int_phrase.group(1).split()).casefold() not in \
                    " ".join((kept or "").split()).casefold():
                # INT's parenthetical is provenance ("from
                # parish register"), not decoration: a plain
                # kept 1880 does not contain it, and dropping
                # the INT line would lose where the date came
                # from with no subordinate SOUR/NOTE to carry it
                return False
            if _date_identity_key(dup) == _date_identity_key(kept):
                # an identical duplicate is contained by identity,
                # zero-padded day and year included ("ABT 05 MAY"
                # is "ABT 5 MAY", "BEF 0880" is "BEF 880"); the
                # strict BEF/AFT boundary below would otherwise
                # refuse even BEF 1920 against BEF 1920
                return True
            # bag-of-words would call "1900" contained in
            # "ABT 1900" and drop the exact year for the vaguer
            # kept line. Removal is no-loss only when the
            # duplicate's interval contains the kept interval:
            # the duplicate says nothing the kept date does not
            # already pin down at least as tightly.
            if re.search(r"\b(ABT|EST|CAL|INT)\b",
                         (kept or "").upper()):
                # an approximate kept date anywhere (ABT 1900,
                # BET ABT 1900 AND 1910, BEF ABT 1920, AFT ABT
                # 1880) carries an audit tolerance, not proof of
                # containment: BEF ABT 1920 does not prove BEF
                # 1925 contained, however the tolerance interval
                # compares. Identical text already returned True.
                return False
            if re.search(r"\b(BET|FROM|TO)\b.*\b(ABT|EST|CAL|INT)\b",
                         (dup or "").upper()):
                # an approximate bound in the duplicate likewise
                return False
            # an approximate duplicate is contained only when
            # the kept interval lies inside its nominal period
            # (the year, month or day it names), never merely
            # inside parse_ged_date's two-year audit tolerance:
            # ABT 1880 against a kept BET 1878 AND 1882 would
            # otherwise drop on the tolerance span alone, ABT
            # MAY 1880 against BET APR 1880 AND JUN 1880 would
            # lose the May estimate to a wider range, and ABT
            # 12 JUN 1880 would vanish into 5 MAY 1880. A kept
            # date the nominal period pins down (1880, MAY 1880
            # or 5 MAY 1880 against ABT 1880) still dedupes.
            _qm = re.match(r"(ABT|EST|CAL|INT)\s+(.+)$",
                           (dup or "").strip().upper())
            if _qm:
                # INT carries its phrase in parentheses; the
                # nominal period is the date before it
                _nominal = _period(re.sub(
                    r"\s*\([^()]*\)\s*$", "",
                    _qm.group(2).strip()))
                _kd = parse_ged_date(kept)
                if not _nominal or len(_nominal) != 3 \
                        or _nominal[0] == "IMPOSSIBLE" \
                        or not _kd or len(_kd) != 3 \
                        or _kd[0] is None or _kd[1] is None \
                        or _kd[0] < _nominal[0] \
                        or _kd[1] > _nominal[1]:
                    return False
            dd, kd = parse_ged_date(dup), parse_ged_date(kept)
            if dd and kd and len(dd) == 3 and len(kd) == 3:
                lo_ok = dd[0] is None or \
                    (kd[0] is not None and dd[0] <= kd[0])
                hi_ok = dd[1] is None or \
                    (kd[1] is not None and dd[1] >= kd[1])
                if not (lo_ok and hi_ok):
                    return False
                # parse_ged_date widens BEF/AFT to include the
                # named period so audit stays quiet at boundaries;
                # dedupe deletes a line, so it needs the strict
                # reading: BEF 1920 does not contain a kept 1920,
                # it contradicts it, and removing it would hide
                # that conflict
                m = re.match(r"(BEF|AFT)\s+(.+)$",
                             (dup or "").strip().upper())
                if m:
                    # _qualified_period, not _period: BEF ABT 1920
                    # must not slip the strict boundary just because
                    # the bound carries a qualifier _period cannot
                    # read. The kept date must clear the whole
                    # qualified bound, tolerance included.
                    target = _qualified_period(m.group(2).strip())
                    if not target or len(target) != 3:
                        return False
                    if m.group(1) == "BEF":
                        return kd[1] is not None and \
                            kd[1] < target[0]
                    return kd[0] is not None and \
                        kd[0] > target[1]
                return True
            # identical text already returned True above; an
            # unreadable non-identical duplicate is not contained
            return False
        if tag == "PLAC":
            if ("?" in (dup or "") or "?" in (kept or "")) and \
                    " ".join((dup or "").split()).casefold() != \
                    " ".join((kept or "").split()).casefold():
                # "Paris?" is an uncertain place, not "Paris":
                # token containment would drop the certainty (or
                # the uncertainty) silently either way round
                return False
            if " ".join((dup or "").split()).casefold() == \
                    " ".join((kept or "").split()).casefold():
                # identical by identity, punctuation-only
                # included ("---" against "---"): the token
                # check below would refuse a duplicate that
                # says exactly what the kept line says
                return True
            dt = _value_tokens(dup)
            # Containment is by whole comma component, never a
            # bare token run: "York" is not contained in "New
            # York", "St" and "York" are not contained in
            # "St. Mary's Church, York", and "S" / "Bay" are not
            # contained in "Exampletown" (the possessive splits
            # into exampletown + s). A duplicate with no tokens at
            # all ("...", punctuation only) says something the
            # kept place does not, so it is not contained either.
            # What stays no-loss is the master-cleanup shape:
            # "Exampletown" inside "St. Andrew's United
            # Cemetery, Exampletown, Pontiac", whole components
            # in order.
            if not dt:
                return False
            _draw = (dup or "").split(",")
            if any(c.strip() and not _value_tokens(c) for c in _draw):
                # a punctuation-only component ("Paris, ---")
                # says something the kept place does not
                return False
            dcomp = [_value_tokens(c) for c in _draw]
            kcomp = [_value_tokens(c) for c in (kept or "").split(",")]
            dcomp = [c for c in dcomp if c]
            kcomp = [c for c in kcomp if c]
            # dt non-empty above guarantees a non-empty component
            return any(
                kcomp[i:i + len(dcomp)] == dcomp
                for i in range(len(kcomp) - len(dcomp) + 1))
        raise AssertionError(f"unexpected dedupe tag {tag!r}")

    first = spans[0]
    kept_value = {}
    remove = set()
    report = []

    # duplicate DATE/PLAC inside the kept event block
    kept_entry = {}
    for i, j in entries(first):
        _lv, t, v = lines[i]
        if t not in ("DATE", "PLAC"):
            continue
        if t not in kept_entry:
            kept_entry[t] = (i, j)
            kept_value[t] = v
            continue
        ki, kj = kept_entry[t]
        if subset_of(v, kept_value[t], t):
            if j > i + 1:
                # an identical duplicate carrying the citation,
                # after a bare first copy: dropping the bare copy
                # keeps value and citation both, where dropping
                # the duplicate would lose the citation and
                # refusing leaves the pair unrepairable. Identity
                # only, normalized the way each tag compares: a
                # broader sourced duplicate (BEF 1920 after an
                # exact 1900) must not replace the exact line.
                # identity the way subset_of compares each
                # tag: a date phrase is opaque (case/spacing
                # only, no token normalization inside it), and
                # a punctuation-only PLAC ("---") is identical
                # by text even with no tokens to compare, so
                # its sourced copy can replace the bare first;
                # a PLAC differing only in punctuation or
                # commas is not identical (see
                # _place_identity_key) and refuses below
                if t == "DATE":
                    _identical = (
                        " ".join(v.split()).casefold()
                        == " ".join(kept_value[t].split()).casefold()
                        if _is_date_phrase(v)
                        or _is_date_phrase(kept_value[t]) else
                        _date_identity_key(v)
                        == _date_identity_key(kept_value[t]))
                else:
                    # punctuation and commas are identity here,
                    # not token noise: "Paris, ---" is not
                    # "Paris" and "Paris, France" is not
                    # "Paris France", however their tokens
                    # compare, and promoting the sourced copy
                    # would drop what the bare first line wrote
                    _identical = (
                        _place_identity_key(v)
                        == _place_identity_key(kept_value[t]))
                if kj == ki + 1 and _identical:
                    remove.add(ki)
                    report.append(("bare", t, kept_value[t]))
                    kept_entry[t] = (i, j)
                    kept_value[t] = v
                    continue
                raise ToolkitError(
                    f"REFUSED: the duplicate {t} line {v!r} under "
                    f"{event} on {record.xref} carries subordinate "
                    "lines; dedupe-event will not drop them silently.")
            remove.add(i)
            report.append(("duplicate", t, v))
        elif kj == ki + 1 and v.strip() and (
                not kept_value[t].strip()
                or subset_of(kept_value[t], v, t)):
            # the first line is empty or weaker and the duplicate
            # already contains it (an exact date after ABT, a
            # fuller place after its town): removing the weaker
            # first line is the repair, and the stronger value
            # every reader should have seen stands
            remove.add(ki)
            report.append(("weaker", t, kept_value[t]))
            kept_entry[t] = (i, j)
            kept_value[t] = v
        else:
            raise ToolkitError(
                f"REFUSED: duplicate {t} {v!r} under {event} on "
                f"{record.xref} is not contained in the kept "
                f"{t} {kept_value[t]!r}; the values conflict "
                "beyond containment, so nothing was removed.")

    # repeated event blocks: the whole later block must already
    # be contained in the first, line for line in effect
    for s, e in spans[1:]:
        if not subset_of(lines[s][2], lines[first[0]][2], "HEADER"):
            raise ToolkitError(
                f"REFUSED: a repeated {event} block on "
                f"{record.xref} carries the value "
                f"{lines[s][2]!r}, which the kept {event} "
                f"{lines[first[0]][2]!r} does not contain; "
                "nothing was removed.")
        seen_level2 = False
        for lv, t, v in lines[s + 1:e]:
            if lv == 2:
                seen_level2 = True
            elif lv > 2 and not seen_level2:
                # entries() only yields level-2 spans, so a level-3
                # line hanging straight off the header would be
                # deleted with the block unexamined; the health
                # gate refuses such hierarchy, and dedupe refuses
                # it too rather than relying on that
                raise ToolkitError(
                    f"REFUSED: a repeated {event} block on "
                    f"{record.xref} carries an orphan level-{lv} "
                    f"{t} line ({v!r}) with no level-2 line above "
                    "it; dedupe-event will not drop it silently.")
        for i, j in entries((s, e)):
            _lv, t, v = lines[i]
            if t not in ("DATE", "PLAC"):
                raise ToolkitError(
                    f"REFUSED: a repeated {event} block on "
                    f"{record.xref} carries a {t} line "
                    f"({v!r}); dedupe-event removes only blocks "
                    "already contained in the first, so nothing "
                    "was removed.")
            if j > i + 1:
                raise ToolkitError(
                    f"REFUSED: the {t} line {v!r} in a repeated "
                    f"{event} block on {record.xref} carries "
                    "subordinate lines; dedupe-event will not "
                    "drop them silently.")
            if t not in kept_value:
                raise ToolkitError(
                    f"REFUSED: a repeated {event} block on "
                    f"{record.xref} carries {t} {v!r}, but the "
                    f"kept {event} has no {t}; removing it "
                    "would lose that fact, so nothing was removed.")
            if not subset_of(v, kept_value[t], t):
                raise ToolkitError(
                    f"REFUSED: {t} {v!r} in a repeated {event} "
                    f"block on {record.xref} is not contained in "
                    f"the kept {t} {kept_value[t]!r}; the values "
                    "conflict beyond a subset, so nothing was "
                    "removed.")
        for i in range(s, e):
            remove.add(i)
        removed_lines = "; ".join(
            f"{lv} {t} {v}".rstrip() for lv, t, v in lines[s:e])
        report.append(("repeated", event, removed_lines))

    # chained weaker lines (1880, then MAY 1880, then 5 MAY 1880)
    # name the final kept value, not the intermediate one that
    # was itself removed on the next step
    # one entry shape, formatted in one place: a future branch
    # appending a bare string would otherwise slip past the
    # kept-value naming below unformatted
    _kinds = {"duplicate": "duplicate line", "bare": "bare first line",
              "weaker": "weaker first line"}
    if not remove:
        raise ToolkitError(
            f"REFUSED: {record.xref} has no duplicate DATE/PLAC "
            f"lines or repeated {event} block to dedupe.")
    report = [f"  removed repeated {r[1]} block: {r[2]}"
              if r[0] == "repeated" else
              f"  removed {_kinds[r[0]]}: 2 {r[1]} {r[2]}".rstrip()
              + f" (kept: 2 {r[1]} {kept_value[r[1]]}".rstrip()
              + ")"
              for r in report]
    _removed = [lines[i] for i in sorted(remove)]
    for _rx in _collect_retired_ids(
            _removed, active_keys={_xref_key(x) for x in ged.by_id}):
        _retire_chunks(_rx)
    record.lines = [ln for i, ln in enumerate(lines)
                    if i not in remove]
    # a relocated over-long line removed here takes its
    # verify_model pool credit with it, as in the removal
    # chapters: a credit left behind would let a new identical
    # over-long line elsewhere in the batch consume it
    _drop_relocated_credits(ged, [(record, _removed)])
    # ids named only in removed lines stay retired across
    # runs, as in _apply_event
    _retire_dropped_ids(ged, _removed)
    record.dirty = True
    return [f"Dedupe {event} on {record.xref}: "
            f"{len(remove)} line(s) removed"] + report


def ch_set_fact(ged, a):
    # locals, not the caller's namespace: a direct caller reusing
    # its namespace across calls keeps what it passed, as in
    # ch_add_person
    event = (a.event or "").strip().upper()
    clean_value("value", a.value)
    person = ged.by_id.get(ged.resolve(a.person))
    if person is None or person.type != "INDI":
        raise ToolkitError(f"No such person: {a.person}")
    if event not in PERSON_EVENT_TAGS:
        raise ToolkitError(f"set-fact covers {', '.join(PERSON_EVENTS)}; got {event}")
    return _apply_event(person, event, a.value, person.xref, ged)


def ch_set_family_fact(ged, a):
    event = (a.event or "").strip().upper()
    clean_value("value", a.value)
    fam = ged.by_id.get(ged.resolve(a.family))
    if fam is None or fam.type != "FAM":
        raise ToolkitError(f"No such family: {a.family}")
    if event not in ("MARR", "DIV"):
        raise ToolkitError(
            f"set-family-fact covers MARR, DIV; got {event}")
    return _apply_event(fam, event, a.value, fam.xref, ged)


def _apply_event(record, event, value, label, ged=None):
    date, place, clear_date, clear_place = parse_event(
        value, allow_clear=True)
    # locate the event block inside the record; more than one event
    # with the same tag is ambiguous, so refuse rather than guess
    starts = [i for i, (lv, t, v) in enumerate(record.lines)
              if lv == 1 and t == event]
    if len(starts) > 1:
        raise ToolkitError(
            f"REFUSED: {label} has {len(starts)} {event} events; "
            "this chapter cannot tell which one to change.")
    idx = starts[0] if starts else None
    if idx is None and (clear_date or clear_place):
        # a clear asserts an existing event to clear from; adding
        # the other side anyway would paper over a wrong record
        # or wrong event tag in the command
        raise ToolkitError(
            f"REFUSED: {label} has no {event} event, so there is "
            f"nothing for {value!r} to clear. Check the record "
            "and event, or drop the '-' to add the event.")
    if idx is None and date is None and place is None:
        raise ToolkitError(
            f"REFUSED: the value {value!r} sets no date and no place; "
            f"give a date, a place, or both to add {event} on {label}.")
    if idx is None:
        # date/place were parsed and validated above; do not parse
        # the same spec a second time
        record.lines.extend(_event_lines_from_parsed(event, date, place))
        record.dirty = True
        new_bits = [f"{t} {v}" for t, v in
                    (("DATE", date), ("PLAC", place)) if v]
        return [f"{label}: add {event}: now "
                f"{'; '.join(new_bits)}"]
    if date is None and place is None \
            and not clear_date and not clear_place:
        # an empty value ("", "|") on an existing event would keep
        # every line and still report a change; refuse it by name
        # instead of letting the no-op surface as a misleading
        # success in a batch report or a bare identical-file refusal
        raise ToolkitError(
            f"REFUSED: the value {value!r} sets no date and no place; "
            f"on the existing {event} event on {label} that changes "
            "nothing. Give a date, a place, both, or '-' on a side "
            "to clear it.")
    # find the span of this event (until next level-1 line)
    end = _span_end(record.lines, idx, 1)
    span = record.lines[idx:end]
    old_bits = [f"{t} {v}".rstrip() for lv, t, v in span[1:]
                if lv == 2 and t in ("DATE", "PLAC")]
    if span[0][2].strip():
        old_bits.insert(0, f"{event} {span[0][2].strip()}")
    counts = {tag: sum(1 for lv, t, v in span
                        if lv == 2 and t == tag)
              for tag in ("DATE", "PLAC")}
    # "-|-" on a bare Y/N header with no DATE or PLAC clears
    # the header itself: remove-family exempts a bare header
    # but refuses MARR Y, and without this path no chapter
    # could clear that Y short of setting a dummy date first
    _bare_y = (clear_date and clear_place
               and not counts["DATE"] and not counts["PLAC"]
               and span[0][2].strip().upper() in ("Y", "N"))
    for tag, clearing in (("DATE", clear_date), ("PLAC", clear_place)):
        n = counts[tag]
        if n > 1:
            raise ToolkitError(
                f"REFUSED: the {event} event on {label} has {n} "
                f"{tag} lines; clean that up before setting a value.")
        if clearing and n == 0:
            # "-|-" names an end state, no date and no place, so
            # an element already absent is already clear when the
            # other element is there to clear (cleanup batches 4
            # to 6, 2026-12-20: marriages with DATE and no PLAC).
            # A one-sided clear of an absent element still means
            # the command names the wrong event or record, and
            # "-|-" on an event carrying neither clears nothing.
            other = "PLAC" if tag == "DATE" else "DATE"
            if _bare_y or (clear_date and clear_place
                           and counts[other]):
                continue
            raise ToolkitError(
                f"REFUSED: the {event} event on {label} has no "
                f"{tag} line, so there is nothing for '-' to clear.")
    # Rebuild the span. A replaced or cleared DATE or PLAC value
    # takes none of the old value's subordinate lines with it:
    # continuations, notes, times, phrases and coordinates all
    # describe the OLD value, so they are dropped and listed in
    # the report, never carried silently and never glued onto the
    # new value. The one exception is a SOUR citation, which is
    # evidence for the event and stays; under a cleared element
    # it is promoted to event level, since no DATE or PLAC line
    # remains to carry it. An element whose value is not actually
    # changing keeps its lines whole. Everything else in the span
    # (event-level notes and sources included) is kept verbatim,
    # so "-|-" leaves the header with its notes and sources. A
    # bare "Y" on the event header means "happened, no details",
    # so it is cleared when a date or place is added.
    header = list(span[0])
    # "-|-" names an end state with no date and no place, so
    # the Y/N header clears with it even when a DATE or PLAC
    # was there to clear first; leaving MARR Y behind forced
    # a second "-|-" before remove-family would take it.
    # Same when a one-sided clear leaves neither element.
    _end_date = bool(date) or (counts["DATE"] and not clear_date)
    _end_place = bool(place) or (counts["PLAC"] and not clear_place)
    cleared_y = bool(((date or place)
                      or not (_end_date or _end_place))
                     and header[2].strip().upper() in ("Y", "N"))
    _cleared_header = header[2].strip() if cleared_y else ""
    if cleared_y:
        # "DEAT N" beside a new DATE is a written contradiction,
        # the same shape a bare Y is cleared for
        header[2] = ""
    new_span = [header]
    kept_sour = kept_sour_detail = 0
    dropped = []
    _rekey_pairs = []  # (old line, new line) kept but rewritten
    # replaced/cleared DATE/PLAC lines ride in dropped in
    # encounter order, ahead of their own subordinate lines:
    # retiring from a separate reserve list glued a CONC under
    # the DATE onto the PLAC line instead, and an id split
    # across that CONC (@I9 / 9@) was lost and reissued
    reserve_lines = []
    i = 1
    have_date = have_place = False
    while i < len(span):
        lv, t, v = span[i]
        j = _span_end(span, i, lv)
        new_val = date if (lv == 2 and t == "DATE") else \
            place if (lv == 2 and t == "PLAC") else None
        clearing = (lv == 2 and t == "DATE" and clear_date) or \
            (lv == 2 and t == "PLAC" and clear_place)
        if lv == 2 and t == "DATE":
            have_date = True
        if lv == 2 and t == "PLAC":
            have_place = True
        # a case-only (or spacing-only) restatement is the same
        # value, not a replacement: its subordinate lines (a NOTE
        # under the DATE, coordinates under the PLAC) describe
        # that same value and stay, and the line itself is kept
        # as written rather than rewritten for casing alone
        def _same_norm(x):
            # date tokens normalize only for DATE: a place like
            # "01 May Road" is not the same place as "1 May Road".
            # A parenthetical date phrase is opaque text
            # check_date_input returns verbatim, so it compares
            # by case and spacing only, never token-normalized
            if t == "DATE" and not _is_date_phrase(x):
                return _normalize_date_tokens(x).casefold()
            return " ".join((x or "").split()).casefold()
        same_value = new_val is not None and \
            _same_norm(new_val) == _same_norm(v)
        if not clearing and (new_val is None or same_value):
            if same_value and t == "DATE" and \
                    not _is_date_phrase(v) and \
                    _normalize_date_tokens(v) != \
                    " ".join(v.upper().split()):
                # the one restatement that does rewrite the line:
                # excess leading zeros ("05 MAY 1880") are the
                # cleanup the operator asked for, so the DATE
                # line takes the normalized value while its
                # subordinate lines, describing that same date,
                # stay whole. Case or spacing alone still keeps
                # the line as written.
                new_span.append([2, t, new_val])
                _rekey_pairs.append((span[i], [2, t, new_val]))
                new_span.extend(span[i + 1:j])
            else:
                new_span.extend(span[i:j])
        else:
            # the replaced or cleared DATE/PLAC line itself may
            # be the sole mention of an id ("PLAC Town @I99@"):
            # reserve it like dropped detail, or a later batch
            # line allocates the id it named
            reserve_lines.append(span[i])
            dropped.append(span[i])
            if not clearing:
                new_span.append([2, t, new_val])
            k = i + 1
            while k < j:
                e = _span_end(span, k, span[k][0], j)
                if span[k][1] == "SOUR":
                    # a citation under the OLD value is evidence
                    # for the event, not for the new date/place:
                    # promote to event level on replace as on
                    # clear, or "register says 1885" ends up
                    # attached directly under 1902
                    # promote to event level: the cleared
                    # DATE/PLAC line no longer carries it.
                    # Land the SOUR at level 2 whatever depth
                    # it sat at, subtree relative levels kept,
                    # so a deep citation cannot promote into
                    # a level jump under the event header
                    drop = span[k][0] - 2
                    _promoted = [[slv - drop, st, sv]
                                 for slv, st, sv in span[k:e]]
                    # A relocated over-long citation line keeps
                    # its verify_model pool credit at its new
                    # level: keyed to the old level, the credit
                    # matched nothing and the promoted line read
                    # as newly introduced over-long.
                    _rekey_pairs.extend(zip(span[k:e], _promoted))
                    new_span.extend(_promoted)
                    kept_sour += 1
                    kept_sour_detail += e - k - 1
                else:
                    dropped.extend(span[k:e])
                k = e
        i = j
    if date and not have_date:
        new_span.insert(1, [2, "DATE", date])
    if place and not have_place:
        # Insert at an element boundary: right after the DATE element
        # (including its subtree) when one exists, else at the end of
        # the span. A fixed index can land inside another element's
        # subtree and re-parent its lines.
        pos = len(new_span)
        for k in range(1, len(new_span)):
            if new_span[k][0] == 2 and new_span[k][1] == "DATE":
                pos = _span_end(new_span, k, 2)
                break
        new_span.insert(pos, [2, "PLAC", place])
    if dropped and ged is not None:
        for _rx in _collect_retired_ids(
                dropped, active_keys={_xref_key(x) for x in ged.by_id}):
            _retire_chunks(_rx)
    record.lines[idx:end] = new_span
    if ged is not None:
        # Lines dropped here take any relocated-line pool
        # credit with them, as dedupe-event does: a credit
        # left behind would let a new identical over-long
        # line elsewhere in the batch consume it. Kept lines
        # rewritten in place (promoted citation, normalized
        # DATE) rekey their credit to the new form.
        if dropped:
            _drop_relocated_credits(ged, [(record, dropped)])
        if _rekey_pairs:
            _rekey_relocated_credits(ged, record, _rekey_pairs)
    if dropped and ged is not None:
        _retire_dropped_ids(ged, dropped)
    record.dirty = record.dirty or new_span != span
    # report the resulting event, not the raw input: a partial
    # update keeps the other element, and "now 1860" beside a
    # kept PLAC Paris read as if the place had been cleared
    # counts above refused duplicate DATE/PLAC, so each tag
    # appears at most once here
    new_bits = [f"{t} {v}".rstrip() for lv, t, v in new_span[1:]
                if lv == 2 and t in ("DATE", "PLAC")]
    verb = "set" if new_span != span else "unchanged"
    msg = (f"{label}: {verb} {event}: was "
           f"{'; '.join(old_bits) or 'no DATE/PLAC'}; now "
           f"{'; '.join(new_bits) or 'no DATE/PLAC'}")
    cleared = [t for t, c in (("DATE", clear_date), ("PLAC", clear_place))
               if c and counts[t]]
    if cleared:
        msg += f" (cleared {' and '.join(cleared)})"
    if cleared_y:
        msg += f" (cleared header {_cleared_header})"
    if kept_sour:
        msg += (f" (kept {kept_sour} citation(s)"
                + (f" with {kept_sour_detail} detail line(s)"
                   if kept_sour_detail else "")
                + " from under the old date or place)")
    _report_dropped = [ln for ln in dropped
                       if all(ln is not r for r in reserve_lines)]
    if _report_dropped:
        listing = "; ".join(f"{t} {v}".rstrip()
                            for _, t, v in _report_dropped)
        msg += f" (dropped from under the old date or place: {listing})"
    return [msg]


def ch_move_child(ged, a):
    """Delegated (the owner, 2026-12-04): reseat a child from one family to
    another. A delegated move that empties a family leaves the empty
    record in place and reports it; removing it stays the owner-gated."""
    child = ged.by_id.get(ged.resolve(a.child))
    old = ged.by_id.get(ged.resolve(a.from_family))
    new = ged.by_id.get(ged.resolve(a.to_family))
    if child is None or child.type != "INDI":
        raise ToolkitError(f"No such person: {a.child}")
    if old is None or old.type != "FAM":
        raise ToolkitError(f"No such family: {a.from_family}")
    if new is None or new.type != "FAM":
        raise ToolkitError(f"No such family: {a.to_family}")
    if _xref_key(ged.resolve(a.from_family)) == _xref_key(ged.resolve(a.to_family)):
        raise ToolkitError("Source and target family are the same.")
    famcs = child.get1("FAMC")
    if _xref_key(old.xref) not in [_xref_key(x) for x in famcs]:
        raise ToolkitError(
            f"REFUSED: {child.xref} is not seated in {old.xref} "
            f"(FAMC: {', '.join(famcs) or 'none'}).")
    if len(famcs) != 1:
        raise ToolkitError(
            f"REFUSED: {child.xref} carries {len(famcs)} FAMC "
            f"lines ({', '.join(famcs)}); move-child reseats a "
            "single seating, so which family is being left is "
            "ambiguous. Flag the record to the owner.")
    if not old.has1("CHIL", child.xref):
        raise ToolkitError(
            f"REFUSED: {old.xref} does not list {child.xref} as a child.")
    if new.has1("CHIL", child.xref):
        raise ToolkitError(f"{child.xref} is already seated in {new.xref}.")
    check_child_seating(ged, child.xref, new)
    # carry the CHIL line's own subtree (e.g. 2 _FREL Adopted) to the
    # new family instead of silently discarding it, under every
    # duplicate copy of the line too
    carried = [list(ln) for _header, sub in
               _subtrees_under(old.lines, 1, "CHIL", child.xref)
               for ln in sub]
    # a carried over-long line's pool credit lives in old.raw
    # while old stays in the file; if a later batch line
    # removes old, that credit leaves with it and the moved
    # line on new reads as newly introduced. Record the
    # relocation against its source block (capped by old.raw
    # copies, as merge caps by the loser raw) and verify_model
    # credits it only once old itself is gone, so the line is
    # never double-credited while old remains
    # a second move of the same carried line (F1 -> F2 -> F3):
    # its credit destination is still F2, which no longer holds
    # the line, so a later drop from F3 would not retire the
    # credit and a phantom copy could consume it. Rekey
    # existing credits keyed to old, count-capped by the lines
    # actually carried, as merge rekeys loser credits; only
    # carried lines with no existing credit take a fresh one
    # from old.raw below, so the total never doubles.
    _carried_pool = Counter(
        _canonical_raw(f"{lv} {t}" + (f" {v}" if v else ""))
        for lv, t, v in carried)
    _kept_sourced = []
    for _e in ged._relocated_from_source:
        if len(_e) == 3 and _e[1] is old \
                and _carried_pool[_e[2]] > 0:
            _carried_pool[_e[2]] -= 1
            if _e[0] is new:
                # round trip back to the source block, which
                # still holds the line in its raw pool and
                # renders it again: keeping the credit would
                # double-count it in verify_model
                continue
            _e = (_e[0], new, _e[2])
        _kept_sourced.append(_e)
    ged._relocated_from_source = _kept_sourced
    for _i, _e in enumerate(ged._relocated_raw_lines):
        if isinstance(_e, tuple) and _e[0] is old \
                and _carried_pool[_e[1]] > 0:
            _carried_pool[_e[1]] -= 1
            ged._relocated_raw_lines[_i] = (new, _e[1])
    _old_raw_pool = Counter(_canonical_raw(r) for r in old.raw)
    for lv, t, v in carried:
        _cline = _canonical_raw(f"{lv} {t}" + (f" {v}" if v else ""))
        if _carried_pool[_cline] <= 0:
            continue
        _carried_pool[_cline] -= 1
        if _old_raw_pool[_cline] > 0:
            _old_raw_pool[_cline] -= 1
            ged._relocated_from_source.append((old, new, _cline))
    old.lines = drop_lines_with_subtrees(old.lines, 1, "CHIL", child.xref)
    old.dirty = True
    # detail under the child's FAMC line (2 PEDI adopted, a note)
    # rides along to the new family with the pointer; name it,
    # since a pedigree marker for the old family may not describe
    # the new one. A birth pointer (2 FAMC under BIRT/CHR)
    # follows the move below; other nested pointers at the old
    # family (2 FAMC under ADOP, say) are not the seating link
    # and stay as written, named instead of left invisible.
    famc_detail = []
    event_refs = []
    birth_refs = []
    parent_tag = None
    for i, ln in enumerate(child.lines):
        if ln[0] == 1:
            parent_tag = ln[1]
        if ln[0] == 1 and ln[1] == "FAMC" and _xref_key(ln[2]) == _xref_key(old.xref):
            j = i + 1
            while j < len(child.lines) and child.lines[j][0] > 1:
                famc_detail.append(
                    f"{child.lines[j][1]} {child.lines[j][2]}".rstrip())
                j += 1
            ln[2] = new.xref
        elif ln[0] == 2 and ln[1] == "FAMC" \
                and parent_tag in ("BIRT", "CHR") \
                and _xref_key(ln[2]) == _xref_key(old.xref):
            # a birth family's pointer under BIRT/CHR names the
            # seating family; it follows the move, or the birth
            # fact points at the family the child just left
            ln[2] = new.xref
            birth_refs.append(parent_tag)
        elif ln[0] > 1 and ln[1] in ("FAMC", "FAMS") \
                and _xref_key(ln[2]) == _xref_key(old.xref):
            event_refs.append(
                f"{ln[0]} {ln[1]} {ln[2]} under {parent_tag}")
    child.dirty = True
    new.lines.append([1, "CHIL", child.xref])
    new.lines.extend(carried)
    new.dirty = True
    msg = f"Move {child.xref} from {old.xref} to {new.xref}"
    if not any(x.strip() for t in ("HUSB", "WIFE", "CHIL")
               for x in old.get1(t)):
        msg += (f" (WARNING: {old.xref} is now an empty family, "
                "left in place; removing it is remove-family, "
                "the owner-gated)")
    if carried:
        msg += (f" (carried with the child: "
                f"{'; '.join(f'{t} {v}' for _, t, v in carried)})")
    if famc_detail:
        msg += (f" (detail under the FAMC link carried to "
                f"{new.xref}: {'; '.join(famc_detail)}; check it "
                "still describes the new family)")
    if birth_refs:
        msg += (f" (birth-family pointer(s) under "
                f"{', '.join(birth_refs)} repointed to {new.xref})")
    if event_refs:
        msg += (f" (WARNING: nested pointer(s) still name "
                f"{old.xref}, left as written: "
                f"{'; '.join(event_refs)})")
    return [msg]


def _is_pointer_line(block, lv, t, v, parent_tag):
    """Whether a line's value is a live cross-reference, as opposed
    to prose that merely names an xref. One classification for
    every stray-pointer scan and the free-text warning, so the
    two cannot disagree: a CONT line whose whole text is "@I1@"
    is note prose (warn, do not refuse), while ASSO @I1@, a NOTE
    pointer, an event-level FAMC, and an unknown extension tag
    carrying a bare xref are pointers a removal would dangle.
    Reserved relationship tags in invalid contexts are pointers
    too: the health gate refuses such files, and a direct caller
    must not slip one past a removal."""
    # a level-2 HUSB/WIFE age header under a family event
    # carries no pointer value; prose there naming an xref is
    # free text. An xref-shaped value in that slot is not an
    # age header at all, so it stays a pointer below, matching
    # the health gate's exemption exactly
    if lv == 0:
        # a level-0 header value is the record's own content
        # (a NOTE record whose whole text is "@I1@" is prose
        # naming that person), never a pointer line: the
        # record's xref rides in the header, not the value
        return False
    if t.upper() in ("HUSB", "WIFE") and _event_detail_exempt(
            block, lv, t, v, parent_tag):
        return False
    if t.upper() in POINTER_TAGS:
        # a lowercase reserved tag is a health-gate problem, but
        # a direct removal caller must still see it as the live
        # pointer it plainly is, not as prose
        return True
    if XREF_VALUE_RE.fullmatch(v.strip()):
        return t.upper() in NON_FAMILY_POINTER_TYPES \
            or t.startswith("_")
    return False


def _classified_lines(block):
    """(level, tag, value, is_pointer) per line, tracking the
    level-1 parent tag the event-detail shapes depend on."""
    parent_tag = None
    for lv, t, v in block.lines:
        if lv == 0:
            parent_tag = None
        yield lv, t, v, _is_pointer_line(block, lv, t, v, parent_tag)
        if lv == 1:
            parent_tag = t


def _free_text_refs(ged, xref, skip=None):
    """Prose naming a retiring xref (a NOTE saying "see @I2@", or
    a CONT line that is exactly "@I2@") is not a pointer any check
    can see; never rewrite prose, but list every occurrence so it
    is not left dangling invisibly. Pointer lines are the
    caller's stray check, not this: the shared classification
    keeps an exact prose mention from being mistaken for one."""
    pat = re.compile(re.escape(xref), re.I)
    refs = []
    for b in ged.blocks:
        if b is skip:
            continue
        # A wrapped note can split the xref across a CONC join
        # ("See @I" / "CONC 12@ in the index"); fold CONC payloads
        # back onto the line they continue before scanning, the
        # same reconstruction next_id does. CONT starts a new
        # logical line, so it is scanned on its own.
        entries = []
        for _lv, t, v, is_pointer in _classified_lines(b):
            if t == "CONC" and entries:
                entries[-1][1] += v
            else:
                entries.append([t, v, is_pointer])
        for t, v, is_pointer in entries:
            if not is_pointer and "@" in v and pat.search(v):
                refs.append(f"{b.xref or b.type}: {t} {v}".rstrip())
    return refs


def _free_text_warning(xref, refs):
    # ordered dedupe: a carried note identical to one already
    # on the survivor is one listing, not two identical lines
    refs = list(dict.fromkeys(refs))
    listing = "; ".join(refs[:5])
    if len(refs) > 5:
        listing += f"; and {len(refs) - 5} more"
    return (f"  WARNING: free text still names retired {xref}, "
            f"left as written for manual review: {listing}")


def ch_remove_family(ged, a):
    """the owner-gated: delete a family that no longer holds any child, and
    unlink its spouses. Run only on a case he has approved."""
    case = require_approved(a, "remove-family")
    fam = ged.by_id.get(ged.resolve(a.family))
    if fam is None or fam.type != "FAM":
        raise ToolkitError(f"No such family: {a.family}")
    children = fam.get1("CHIL")
    if children:
        raise ToolkitError(
            f"REFUSED: {fam.xref} still lists children "
            f"({', '.join(ged.resolve(x) for x in children)}); move them elsewhere first.")
    bare_events = []
    extra = []
    for idx, (lv, t, v) in enumerate(fam.lines):
        if lv != 1 or t in ("HUSB", "WIFE", "CHAN", "_UID"):
            continue
        if t in ("MARR", "DIV") and \
                _span_end(fam.lines, idx, 1) > idx + 1:
            # name the blocking subordinate lines, not only the
            # header: "MARR" alone left the operator guessing
            # which DATE/PLAC/SOUR detail to clear first
            _sub = fam.lines[idx + 1:_span_end(fam.lines, idx, 1)]
            extra.append((t, (v + " [" + "; ".join(
                f"{st} {sv}".rstrip() for _sl, st, sv in _sub)
                + "]").strip()))
            continue
        if t in ("MARR", "DIV") and not v.strip() and \
                _span_end(fam.lines, idx, 1) == idx + 1:
            # a bare marriage header with no date, place or
            # detail: no chapter can clear the header itself, so
            # refusing here is a dead end; it dies with the
            # family and is named in the report
            bare_events.append(t)
            continue
        extra.append((t, v))
    # lines hanging under a spouse line (a NOTE about the link, a
    # _FREL, ...) are facts too: they die with the record, so they
    # refuse alongside the level-1 facts instead of vanishing unnamed
    for tag in ("HUSB", "WIFE"):
        for _header, sub in _subtrees_under(fam.lines, 1, tag):
            extra.extend((t, v) for _lv, t, v in sub)
    # _UID and CHAN themselves are allowed to die with the record
    # (the _UID value is named in the report, the CHAN stamp is
    # noise), but detail hanging under them is not: a NOTE under
    # _UID or an unexpected line under CHAN would vanish unnamed.
    # The standard CHAN stamp lines (DATE at level 2, TIME at
    # level 3 under it or level 2 beside it) stay exempt; any
    # other line under CHAN is detail again.
    for _header, sub in _subtrees_under(fam.lines, 1, "_UID"):
        extra.extend((t, v) for _lv, t, v in sub)
    for _header, sub in _subtrees_under(fam.lines, 1, "CHAN"):
        extra.extend((t, v) for _lv, t, v in _chan_detail(sub))
    if extra:
        raise ToolkitError(
            f"REFUSED: {fam.xref} carries facts that removal would "
            f"silently delete ({'; '.join(f'{t} {v}'.rstrip() for t, v in extra)}). "
            "Clear them deliberately first, or flag the case to the owner.")
    # duplicate spouse lines (a direct caller, or a file the gate
    # would refuse) must not unlink the same person twice: the
    # second pass would find the FAMS line already gone and refuse
    # mid-mutation
    spouses = list({_xref_key(x): ged.resolve(x) for x in
                    fam.get1("HUSB") + fam.get1("WIFE")
                    if x.strip()}.values())
    # live pointers only: prose naming the family (a CONT line
    # that is exactly the xref) is the free-text warning below,
    # not a dangling reference
    refs = [f"{b.xref or b.type} {t}" for b in ged.blocks if b is not fam
            for lv, t, v, is_pointer in _classified_lines(b)
            if is_pointer and _xref_key(v) == _xref_key(fam.xref)
            and not (lv == 1 and t == "FAMS"
                     and b.xref
                     and _xref_key(b.xref) in {_xref_key(x) for x in spouses})]
    if refs:
        raise ToolkitError(
            f"REFUSED: {fam.xref} is referenced outside its spouses "
            f"({'; '.join(refs[:5])}); removal would leave dangling "
            "references.")
    text_refs = _free_text_refs(ged, fam.xref, skip=fam)
    # validate every spouse before dropping any FAMS line: a
    # missing or one-sided second spouse must not leave the first
    # spouse already unlinked in a direct caller's ged (the CLI
    # gate blocks this shape, a direct caller may not run it)
    spouse_people = []
    for sp in spouses:
        person = ged.by_id.get(ged.resolve(sp))
        if person is None or person.type != "INDI":
            raise ToolkitError(
                f"{fam.xref}: spouse {sp} is missing."
                if person is None else
                f"{fam.xref}: spouse {sp} is not a person record.")
        if not person.has1("FAMS", fam.xref):
            raise ToolkitError(
                f"REFUSED: {sp} does not carry FAMS {fam.xref}; "
                "the link is one-sided, fix that first.")
        spouse_people.append((sp, person))
    # collect the dropped detail before mutating, so the ids
    # it names can be validated for retirement up front
    dropped_notes = []
    dropped_lines = []
    _dropped_groups = []
    for sp, person in spouse_people:
        # lines under the person's FAMS line (a note about the
        # marriage, say) are removed with it; they are named in the
        # report, never dropped silently, under every duplicate
        # copy of the link line too
        for _header, sub in _subtrees_under(
                person.lines, 1, "FAMS", fam.xref):
            dropped_notes.extend(
                f"{sp}: {t} {v}".rstrip() for _lv, t, v in sub)
            dropped_lines.extend(sub)
            _dropped_groups.append((person, sub))
    # ids named only in the dropped detail or on the family
    # record itself (CHAN, _UID detail, prose) stay retired
    # across runs, in the retirement NOTE as remove-person
    # already does for a removed person, not only in this
    # batch's allocator cache
    _active = {_xref_key(x) for x in ged.by_id}
    _retired_extra = _collect_retired_ids(
        dropped_lines + fam.lines,
        exclude_keys={_xref_key(fam.xref)}, active_keys=_active)
    for _rx in [fam.xref] + _retired_extra:
        _retire_chunks(_rx)
    for sp, person in spouse_people:
        person.lines = drop_lines_with_subtrees(person.lines, 1, "FAMS", fam.xref)
        person.dirty = True
    if dropped_lines:
        ged.reserve_ids_in_lines(dropped_lines)
    ged.reserve_ids_in_lines(fam.lines)
    _drop_relocated_credits(ged, [(fam, fam.lines)]
                            + _dropped_groups)
    ged.blocks.remove(fam)
    ged.forget(fam.xref)
    _retired_extra = _ids_gone_from_file(ged, _retired_extra)
    note_id = retire_ids(ged, [fam.xref] + _retired_extra)
    fam_uids = [x for x in fam.get1("_UID") if x.strip()]
    msg = (f"Remove family {fam.xref} "
           f"(spouses unlinked: {', '.join(spouses) or 'none'}; "
           f"the owner-approved case: {case}; id retired in {note_id}, "
           "never reissued"
           + (f", with noted id(s) {', '.join(_retired_extra)}"
              if _retired_extra else "") + ")")
    if fam_uids:
        msg += f" (_UID {', '.join(fam_uids)})"
    if bare_events:
        msg += (f" (bare {'/'.join(bare_events)} header with no "
                "date or place removed with the family)")
    if dropped_notes:
        msg += (" (also removed from the spouse records: "
                + "; ".join(dropped_notes) + ")")
    changes = [msg]
    if text_refs:
        changes.append(_free_text_warning(fam.xref, text_refs))
    return changes


def _drop_relocated_credits(ged, groups):
    """Drop verify_model pool credits for lines leaving the file
    with a removed record: a merge survivor later removed in the
    same batch took its relocated over-long line with it, and a
    credit left behind would let a new identical line elsewhere
    in the batch consume it. Credits are keyed by destination
    block (review74): dropping an independent identical copy
    from another record must not steal the survivor's credit.
    groups is [(owner block, lines), ...]; a bare-string credit
    from a direct caller is unkeyed and drops on any match."""
    credits = getattr(ged, "_relocated_raw_lines", None)
    sourced = getattr(ged, "_relocated_from_source", None)
    if not credits and not sourced:
        return
    for owner, lines in groups:
        for lv, t, v in lines:
            _cline = _canonical_raw(
                f"{lv} {t}" + (f" {v}" if v else ""))
            _done = False
            if credits:
                for _i, _e in enumerate(credits):
                    _dest, _c = _e if isinstance(_e, tuple) \
                        else (None, _e)
                    if _c == _cline and (_dest is None
                                         or _dest is owner):
                        del credits[_i]
                        _done = True
                        break
            if _done or not sourced:
                continue
            for _i, _e in enumerate(sourced):
                _dest = _e[1] if len(_e) == 3 else None
                if _e[-1] == _cline and (_dest is None
                                         or _dest is owner):
                    del sourced[_i]
                    break

def _rekey_relocated_credits(ged, owner, pairs):
    """Move pool credits from a kept line's old form to its new
    form (a citation promoted a level by _apply_event, a DATE
    normalized in place), keyed by destination block like
    _drop_relocated_credits. A line with no credit is a no-op;
    counts are preserved one credit per pair."""
    credits = getattr(ged, "_relocated_raw_lines", None)
    sourced = getattr(ged, "_relocated_from_source", None)
    if not credits and not sourced:
        return
    for old, new in pairs:
        if list(old) == list(new):
            continue
        _old_c = _canonical_raw(
            f"{old[0]} {old[1]}" + (f" {old[2]}" if old[2] else ""))
        _new_c = _canonical_raw(
            f"{new[0]} {new[1]}" + (f" {new[2]}" if new[2] else ""))
        _done = False
        if credits:
            for _i, _e in enumerate(credits):
                _dest, _c = _e if isinstance(_e, tuple) \
                    else (None, _e)
                if _c == _old_c and (_dest is None
                                     or _dest is owner):
                    credits[_i] = (_dest, _new_c) \
                        if isinstance(_e, tuple) else _new_c
                    _done = True
                    break
        if _done or not sourced:
            continue
        for _i, _e in enumerate(sourced):
            _dest = _e[1] if len(_e) == 3 else None
            if _e[-1] == _old_c and (_dest is None
                                     or _dest is owner):
                sourced[_i] = _e[:-1] + (_new_c,)
                break


def wrap_note_text(text, byte_width=200):
    """Split note text into chunks of about byte_width UTF-8 bytes,
    so a written line stays under the GEDCOM 255 limit in bytes as
    well as in characters. A continuation chunk should not start
    with a space (some parsers strip it, which would eat the gap
    between words) or with @ (strict parsers read a leading @ as a
    pointer): the split point is nudged past such characters, which
    can carry a chunk a little over byte_width, and backed up a few
    characters when that strands a one-character word. A long run
    of spaces or @s at the split can still strand one at a chunk
    edge; that is a refusal by design, and callers must guard the
    chunks and refuse rather than write them. One pass with byte
    prefix sums: re-encoding the remainder per chunk was quadratic
    on a long note."""
    if byte_width < 4:
        # narrower than one multi-byte character: the cut could
        # stay at 0 and the loop below would never advance
        raise ToolkitError(
            f"REFUSED: note wrap width {byte_width} is too narrow.")
    if byte_width > MAX_LINE_BYTES - 51:
        # a chunk can run byte_width + 44 (the 40-byte nudge past
        # spaces/@ plus one rescued multi-byte character), and
        # the longest prefix a caller writes is 7 bytes
        # ("1 NOTE " / "2 CONC "), so a wider width could mint a
        # line over the 255-byte cap verify_model would refuse
        raise ToolkitError(
            f"REFUSED: note wrap width {byte_width} is too wide; "
            f"chunks could exceed the {MAX_LINE_BYTES}-byte line cap.")
    prefix = [0]
    for ch in text:
        prefix.append(prefix[-1] + len(ch.encode("utf-8")))
    chunks = []
    start = 0
    while prefix[-1] - prefix[start] > byte_width:
        cut = start
        while prefix[cut + 1] - prefix[start] <= byte_width:
            cut += 1
        while cut < len(text) and text[cut] in " @" \
                and prefix[cut + 1] - prefix[start] <= byte_width + 40:
            cut += 1
        if start < cut < len(text) and text[cut - 1] == " ":
            cut += 1
        cut0 = cut
        steps = 0
        while cut > start + 1 and cut < len(text) and steps < 8 \
                and (text[cut] in " @" or text[cut - 1] == " "):
            cut -= 1
            steps += 1
        if cut < len(text) and (text[cut] in " @"
                                or text[cut - 1] == " "):
            cut = cut0
            if cut < len(text) and text[cut] in " @":
                # repeated one-character words ("I I I ..."):
                # every cut either starts the next chunk with a
                # space or ends this one with it, and the
                # backtrack above alternates between the two.
                # Ending with the space preserves the text and
                # starts the next chunk on a word, so take the
                # nearest such cut; a long space/@ run has none
                # nearby and still strands for the caller guard
                for _d in range(1, 9):
                    if cut0 - _d > start and \
                            text[cut0 - _d] not in " @":
                        cut = cut0 - _d
                        break
        chunks.append(text[start:cut])
        start = cut
    if start < len(text) or not chunks:
        chunks.append(text[start:])
    return chunks

def ch_add_note(ged, a):
    clean_value("note text", a.text)
    # clean_value refuses non-text but passes None through, so
    # the None case is this check's job, not a redundant isinstance
    if a.text is None or not a.text.strip():
        raise ToolkitError("REFUSED: the note text is empty.")
    block = ged.by_id.get(ged.resolve(a.record))
    if block is None or block.type not in ("INDI", "FAM"):
        raise ToolkitError(f"No such record: {a.record}")
    # Paragraphs (newlines in the text) become CONT lines, a blank
    # paragraph an empty CONT. GEDCOM lines are capped at 255
    # bytes; long paragraphs wrap into CONC continuations
    # instead of one over-long line. No raw newline is ever written.
    # @ inside note text is written verbatim, never escaped to @@:
    # single-@ is the master's convention throughout (the owner,
    # 2026-12-19); see the module docstring.
    text = a.text.replace("\r\n", "\n").replace("\r", "\n")
    paragraphs = text.split("\n")
    while paragraphs and not paragraphs[-1].strip():
        paragraphs.pop()
    if not paragraphs or not paragraphs[0].strip():
        raise ToolkitError(
            "REFUSED: the note text starts with a blank paragraph.")
    # a whitespace-only middle paragraph is a blank paragraph,
    # not a space to wrap: wrap_note_text(" ") refused it as a
    # continuation starting with a space
    paragraphs = [p if p.strip() else "" for p in paragraphs]
    wrapped = []
    for para in paragraphs:
        chunks = wrap_note_text(para) if para else [""]
        if any(c.startswith(("@", " ")) for c in chunks[1:]) or \
                chunks[0].startswith(("@", " ")):
            raise ToolkitError(
                "REFUSED: this note would start a note or "
                "continuation line with a space or @ (a long run "
                "of them at a wrap point, or a paragraph opening "
                "with one), which other parsers misread. Reword "
                "the note.")
        wrapped.append(chunks)
    # warn, never refuse: the same note twice is sometimes
    # deliberate, but a re-run script should say so in the report
    norm_new = " ".join(text.split()).casefold()
    duplicate = any(" ".join(t.split()).casefold() == norm_new
                    for t in block_notes(ged, block))
    block.lines.append([1, "NOTE", wrapped[0][0]])
    for extra in wrapped[0][1:]:
        block.lines.append([2, "CONC", extra])
    for chunks in wrapped[1:]:
        block.lines.append([2, "CONT", chunks[0]])
        for extra in chunks[1:]:
            # CONT and CONC are siblings under the NOTE (GEDCOM
            # 5.5.1 NOTE_STRUCTURE: +1 [CONT|CONC]; the master
            # carries 2 CONC after 1 NOTE and 2 CONT, never a
            # level-3 CONC): CONC concatenates onto the previous
            # line in sequence, the CONT chunk above it
            block.lines.append([2, "CONC", extra])
    block.dirty = True
    # ids named in the note stay retired from this moment, not
    # only from the next full allocator scan: a batch that already
    # allocated once must not reissue one on its next line
    ged.reserve_named_ids(text)
    out = [f"{block.xref}: add note"]
    # the rehearsal shows the note itself, paragraph by paragraph,
    # so a dry run can be checked word for word
    for para in paragraphs:
        out.append(f"  NOTE {para}" if para else "  NOTE (blank line)")
    if duplicate:
        out.append("  WARNING: an identical note is already on "
                   "this record; added anyway")
    named = sorted({m.group(0) for m in
                    ALLOC_TOKEN_RE.finditer(text)})
    if named:
        out.append(f"  WARNING: the note names {', '.join(named)}; "
                   "ids named in note text stay retired and are "
                   "never reissued")
    return out


def ancestor_ids(ged, xref):
    """Every ancestor of a person, walking FAMC links upward; the
    visited set keeps a pre-existing cycle in the file from looping
    forever."""
    seen = set()
    stack = [xref]
    visited = {_xref_key(xref)}
    while stack:
        cur = stack.pop()
        block = ged.by_id.get(ged.resolve(cur))
        if block is None:
            continue
        for fam_ref in block.get1("FAMC"):
            fam = ged.by_id.get(ged.resolve(fam_ref))
            if fam is None or fam.type != "FAM":
                continue
            for parent in fam.get1("HUSB") + fam.get1("WIFE"):
                if not parent.strip():
                    continue
                seen.add(_xref_key(parent))
                if _xref_key(parent) not in visited:
                    visited.add(_xref_key(parent))
                    stack.append(parent)
    return seen


def ch_merge_person(ged, a):
    """Delegated only when every auto-merge criterion passes
    (the owner, 2026-12-01, extended 2026-12-03); otherwise the owner-gated.
    The criteria are the owner's rule for the operator, not checks this
    chapter can make: it cannot verify identity evidence or
    conflicting facts, only the structural refusals below.
    Merge one person record (the loser) into another (the survivor).
    Conservative by design: every family link is repointed,
    the loser's notes move to the survivor, a merge note on the
    survivor records what the loser held, and anything the chapter
    cannot carry without silently dropping information is a refusal,
    not a quiet loss. The loser's event facts (birth, death and so
    on) are NOT copied over: they are listed in the merge note and
    the run report, and any one worth keeping is set deliberately
    with set-fact in the same job."""
    survivor = ged.by_id.get(ged.resolve(a.survivor))
    loser = ged.by_id.get(ged.resolve(a.loser))
    if survivor is None or survivor.type != "INDI":
        raise ToolkitError(f"No such person: {a.survivor}")
    if loser is None or loser.type != "INDI":
        raise ToolkitError(f"No such person: {a.loser}")
    if survivor is loser:
        raise ToolkitError("Survivor and loser are the same record.")
    def spouses(person):
        # spouse key -> families that spouse is shared through,
        # so the same-family duplicate seating (both records in
        # one slot of one family, sharing the other spouse
        # through that family alone) is not read as two families
        out = {}
        for fid in person.get1("FAMS"):
            fam = ged.by_id.get(ged.resolve(fid))
            if fam:
                for x in fam.get1("HUSB") + fam.get1("WIFE"):
                    if x.strip() and _xref_key(x) not in (
                            _xref_key(survivor.xref),
                            _xref_key(loser.xref)):
                        out.setdefault(_xref_key(x), set()).add(
                            _xref_key(fam.xref))
        return out
    for _f in loser.get1("FAMS"):
        _fam = ged.by_id.get(ged.resolve(_f))
        if _fam:
            _h = {_xref_key(x) for x in _fam.get1("HUSB")}
            _w = {_xref_key(x) for x in _fam.get1("WIFE")}
            # opposite slots only: both in one slot is a
            # duplicate record seated twice, a legitimate merge
            # whose dropped link detail is named in the note
            if _xref_key(loser.xref) in _h and _xref_key(loser.xref) in _w:
                raise ToolkitError("REFUSED: the loser is listed as both HUSB and WIFE of one family; which slot is real is a seating question. Flag the pair to the owner.")
            if (_xref_key(survivor.xref) in _h and _xref_key(loser.xref) in _w) or (_xref_key(survivor.xref) in _w and _xref_key(loser.xref) in _h):
                raise ToolkitError("REFUSED: survivor and loser are spouses of each other; merging a spouse pair is not allowed.")
    _s_spouses, _l_spouses = spouses(survivor), spouses(loser)
    # subset, not equality: survivor already holding duplicate
    # families with this spouse is pre-existing seating the
    # merge does not worsen when loser's families are among them
    if any(not _l_spouses[sp] <= _s_spouses[sp]
           for sp in _s_spouses.keys() & _l_spouses.keys()):
        raise ToolkitError(
            "REFUSED: survivor and loser share a spouse in separate "
            "families; merging would duplicate the family. Move the children, remove-family the duplicate, then merge.")
    # the loser's level-1 tags the chapter knows how to account for;
    # anything else would be silently dropped with the record
    handled = {"NAME", "SEX", "BIRT", "CHR", "DEAT", "BURI", "FAMC",
               "FAMS", "NOTE", "_FSFTID", "_UID", "CHAN"}
    extra = sorted({t for lv, t, v in loser.lines if lv == 1} - handled)
    if extra:
        raise ToolkitError(
            f"REFUSED: {loser.xref} carries level-1 lines this chapter "
            f"does not carry ({', '.join(extra)}); merging would "
            "silently drop them. Flag the pair to the owner instead.")
    # a blank SEX line records nothing; it must not block the
    # loser's recorded sex from carrying over, nor read as a
    # conflicting value beside a real one. Exporter spaces and
    # case are noise (" m " is M), normalized once here the way
    # run_check and marry already read them, so every comparison
    # below sees the bare value
    s_sex = [x.strip().upper() for x in survivor.get1("SEX")
             if x.strip()]
    l_sex = [x.strip().upper() for x in loser.get1("SEX")
             if x.strip()]
    for _who, _sexes in ((survivor, s_sex), (loser, l_sex)):
        if len(set(_sexes)) > 1:
            raise ToolkitError(
                f"REFUSED: {_who.xref} carries conflicting sex "
                f"lines ({', '.join(_sexes)}); which one is right "
                "is an identity question. Flag the pair to the owner.")
    # each side already refused conflicting lines above, so
    # one value each stands and compares directly
    if s_sex and l_sex and s_sex[0] != l_sex[0]:
        raise ToolkitError(
            f"REFUSED: the two records disagree on sex "
            f"({', '.join(s_sex)} vs {', '.join(l_sex)}); that is "
            "an identity question, not a merge. Flag the pair to "
            "the owner.")
    for fam_ref in loser.get1("FAMS"):
        fam = ged.by_id.get(ged.resolve(fam_ref))
        if fam:
            for lv, t, v in fam.lines:
                if lv == 1 and _xref_key(v) == _xref_key(loser.xref) and t in ("HUSB", "WIFE"):
                    if any(l2 == 1 and t2 == t and _xref_key(v2) not in (_xref_key(loser.xref), _xref_key(survivor.xref))
                           for l2, t2, v2 in fam.lines):
                        raise ToolkitError(
                            f"REFUSED: {fam_ref} already has another {t}; "
                            "merging would duplicate the spouse slot.")
    known_sex = (s_sex or l_sex or [""])[0]
    same_sex_override_fams = []
    if known_sex in ("M", "F"):
        want = "HUSB" if known_sex == "M" else "WIFE"
        # Families the loser sits in can seat the survivor
        # somewhere new. The survivor's own families need the
        # same check only when the survivor has no recorded sex
        # and inherits the loser's: the merge then creates the
        # recorded slot conflict itself. A survivor whose sex
        # is already recorded in a same-sex family is not this
        # merge's doing and needs no flag.
        _seats = [(loser, loser.get1("FAMS"))]
        if not s_sex and l_sex:
            _seats.append((survivor, survivor.get1("FAMS")))
        for _person, _refs in _seats:
            for fam_ref in _refs:
                fam = ged.by_id.get(ged.resolve(fam_ref))
                if fam and any(t != want for lv, t, v in fam.lines
                               if lv == 1 and _xref_key(v) == _xref_key(_person.xref) and t in ("HUSB", "WIFE")):
                    # a same-sex family seats one partner in the other
                    # slot by construction; the explicit override that
                    # marry took is what lets its duplicate merge too
                    # the override covers a same-sex family only, the
                    # same strictness marry applies: the other spouse
                    # must be recorded the same sex. Opposite-sex is
                    # an inverted slot, and unknown, U, conflicting or
                    # missing cannot be told from one, so the flag
                    # waves none of them through. No other spouse at
                    # all is a lone seating the flag may still cover.
                    others = [x for x in fam.get1("HUSB") + fam.get1("WIFE")
                              if x.strip()
                              and _xref_key(x) not in (_xref_key(loser.xref),
                                                      _xref_key(survivor.xref))]
                    other_sexes = set()
                    for x in others:
                        ob = ged.by_id.get(ged.resolve(x))
                        if ob is not None:
                            other_sexes |= {v.strip().upper()
                                            for v in ob.get1("SEX")
                                            if v.strip()}
                    if others and other_sexes != {known_sex}:
                        raise ToolkitError(
                            f"REFUSED: {'loser' if _person is loser else 'survivor'} sits in the wrong spouse slot in {fam.xref} "
                            f"for sex {known_sex}, and the other spouse's "
                            f"sex is {', '.join(sorted(other_sexes)) or 'unknown'}, "
                            "not recorded the same; that cannot be told "
                            "from an inverted slot, so --allow-same-sex "
                            "does not cover it. Flag the pair to the owner.")
                    if not getattr(a, "allow_same_sex", False):
                        raise ToolkitError(
                            f"REFUSED: {'loser' if _person is loser else 'survivor'} sits in the wrong spouse slot in {fam.xref} "
                            f"for sex {known_sex}; merging would "
                            + ("seat the survivor there. "
                               if _person is loser else
                               "record that sex on the survivor there. ")
                            + "For a same-sex family, pass "
                            "--allow-same-sex explicitly.")
                    if fam.xref not in same_sex_override_fams:
                        same_sex_override_fams.append(fam.xref)
    _s_famc = {_xref_key(x) for x in survivor.get1("FAMC") if x.strip()}
    _l_famc = {_xref_key(x) for x in loser.get1("FAMC") if x.strip()}
    def _adoptive(person):
        # an adoptive/foster FAMC beside a birth FAMC is a
        # legitimate second seating, not the dead end below
        for _h, _sub in _subtrees_under(person.lines, 1, "FAMC"):
            if any(_nonbio_text(v)
                   for v in _subtree_tag_values(_sub, "PEDI")):
                return True
        return False
    if _s_famc and _l_famc and _s_famc != _l_famc and \
            not _l_famc <= _s_famc and \
            not (_adoptive(survivor) or _adoptive(loser)):
        # two childhood families with no chapter that can undo
        # one seating afterwards is a dead end, not a warning
        raise ToolkitError(
            "REFUSED: survivor and loser sit in different "
            f"childhood families ({', '.join(sorted(_s_famc))} vs "
            f"{', '.join(sorted(_l_famc))}); merging would leave "
            "two sets of parents. Move-child the loser into the "
            "survivor's family first, or flag the pair to the owner.")
    # a merge must not leave the survivor as both child and spouse
    # of one family
    # keyed case-insensitively: resolve() canonicalizes a live
    # record, but a dangling pointer in two casings (@f1@ vs
    # @F1@) would otherwise miss the intersection
    # blank pointers filtered, as _s_famc/_l_famc above: two
    # blank FAMC/FAMS values intersected on "" and read as a
    # child-and-spouse clash in no family at all
    def _ptr_keys(person, tag):
        return {_xref_key(x) for x in person.get1(tag) if x.strip()}
    _clash_keys = ((_ptr_keys(loser, "FAMC")
                    & _ptr_keys(survivor, "FAMS"))
                   | (_ptr_keys(loser, "FAMS")
                      & _ptr_keys(survivor, "FAMC"))
                   | (_ptr_keys(loser, "FAMC")
                      & _ptr_keys(loser, "FAMS"))
                   | (_ptr_keys(survivor, "FAMC")
                      & _ptr_keys(survivor, "FAMS")))
    clash = {ged.resolve(x) for x in
             loser.get1("FAMC") + loser.get1("FAMS")
             + survivor.get1("FAMC") + survivor.get1("FAMS")
             if _xref_key(x) in _clash_keys}
    if clash:
        raise ToolkitError(
            f"REFUSED: merging would seat {survivor.xref} as both child "
            f"and spouse in {', '.join(sorted(clash))}. Flag the "
            "pair to the owner instead.")
    # merging an ancestor with their own descendant (at any depth)
    # would write a parent-child cycle into the tree
    if _xref_key(survivor.xref) in ancestor_ids(ged, loser.xref) or _xref_key(loser.xref) in ancestor_ids(ged, survivor.xref):
        raise ToolkitError(
            f"REFUSED: {survivor.xref} and {loser.xref} are ancestor and "
            "descendant of each other; merging them would make a "
            "parent-child cycle. Flag the pair to the owner instead.")
    # any other pointer at the loser (an ASSO line, say) is
    # unhandled; prose naming the loser is not a pointer and
    # lands in the free-text warning below instead
    stray = []
    for b in ged.blocks:
        if b is loser:
            continue
        for lv, t, v, is_pointer in _classified_lines(b):
            _fam_side = (b.type == "FAM" and lv == 1 and (
                (t == "CHIL" and any(_xref_key(x) == _xref_key(b.xref)
                                     for x in loser.get1("FAMC")))
                or (t in ("HUSB", "WIFE") and any(
                    _xref_key(x) == _xref_key(b.xref)
                    for x in loser.get1("FAMS")))))
            if is_pointer and _xref_key(v) == _xref_key(loser.xref) \
                    and not _fam_side:
                stray.append(f"{b.xref or b.type}: {t} {ged.resolve(v)}")
    if stray:
        raise ToolkitError(
            f"REFUSED: other records point at {loser.xref} in ways this "
            f"chapter does not repoint ({'; '.join(stray[:5])}). "
            "Flag the pair to the owner instead.")
    # a dangling or wrong-type family link on the loser must not
    # be carried onto the survivor: the health gate refuses it
    # in the pipeline, and a direct caller gets the same refusal
    # here instead of a merge that preserves the breakage
    for _tag in ("FAMC", "FAMS"):
        for _ref in loser.get1(_tag):
            _fam = ged.by_id.get(ged.resolve(_ref))
            if _fam is None or _fam.type != "FAM":
                raise ToolkitError(
                    f"REFUSED: {loser.xref} carries {_tag} {_ref}, "
                    "which does not resolve to a family record; "
                    "merging would carry the dangling link onto "
                    f"{survivor.xref}. Fix the link first.")
    # dead ids named only inside loser subtrees (split across a
    # CONC, say) die with the record: the merge note joins
    # subtree lines with "; ", breaking the token, so without
    # retiring them here next_id could reissue one. Validate
    # the retirement chunks before any line moves, as
    # remove-person and remove-family do
    # the duplicate family-link detail dropped below is only
    # retired after survivor, families and blocks mutate, so
    # predict it read-only here and validate its retirement
    # chunks up front too: a >192-byte xref in that detail
    # must refuse before any line moves, not half-merge a
    # direct caller's model. Mirrors the repoint/drop logic
    # below exactly: survivor already seated drops every
    # loser copy's detail, otherwise duplicate copies after
    # the first per tag drop theirs
    _predicted_dropped = []
    for _fam_id in loser.get1("FAMC"):
        _fam = ged.by_id.get(ged.resolve(_fam_id))
        if _fam is None or _fam.type != "FAM":
            continue
        if _fam.has1("CHIL", survivor.xref):
            for _h, _sub in _subtrees_under(
                    _fam.lines, 1, "CHIL", loser.xref):
                _predicted_dropped.extend(_sub)
        else:
            _seen = False
            for _h, _sub in _subtrees_under(
                    _fam.lines, 1, "CHIL", loser.xref):
                if _seen:
                    _predicted_dropped.extend(_sub)
                _seen = True
    for _fam_id in loser.get1("FAMS"):
        _fam = ged.by_id.get(ged.resolve(_fam_id))
        if _fam is None or _fam.type != "FAM":
            continue
        if _fam.has1("HUSB", survivor.xref) or \
                _fam.has1("WIFE", survivor.xref):
            for _slot in ("HUSB", "WIFE"):
                for _h, _sub in _subtrees_under(
                        _fam.lines, 1, _slot, loser.xref):
                    _predicted_dropped.extend(_sub)
        else:
            for _slot in ("HUSB", "WIFE"):
                _seen = False
                for _h, _sub in _subtrees_under(
                        _fam.lines, 1, _slot, loser.xref):
                    if _seen:
                        _predicted_dropped.extend(_sub)
                    _seen = True
    for _rx in _collect_retired_ids(
            loser.lines + _predicted_dropped,
            exclude_keys={_xref_key(loser.xref)},
            active_keys={_xref_key(x) for x in ged.by_id}):
        _retire_chunks(_rx)
    # pointer values were refused above as stray; prose naming
    # the loser is listed, never rewritten
    text_refs = _free_text_refs(ged, loser.xref, skip=loser)
    # inventory of what the loser holds, for the note and the report
    def event_summary(block):
        # The merge note is the only place the loser's event facts
        # survive, so carry the complete subtree: every subordinate
        # line at every level, with its level number, nothing
        # truncated. A nested SOUR citation (PAGE, DATA, DATE and
        # deeper) must not survive only as a clipped level-2 stub.
        # The note writer wraps long text into CONC lines, so size
        # is not a reason to drop detail here.
        out = []
        for (_lv, t, v), sub in _level1_spans(block.lines):
            # person events only: MARR belongs on FAM, and a
            # level-1 MARR on the loser already refused above as
            # an unhandled tag, so naming it here would be dead
            if t in PERSON_EVENT_TAGS:
                date = place = ""
                for sl, st, sv in sub:
                    if sl == 2 and st == "DATE" and not date:
                        date = sv
                    elif sl == 2 and st == "PLAC" and not place:
                        place = sv
                subtree = [f"{sl} {st} {sv}".rstrip()
                           for sl, st, sv in sub]
                entry = (f"{t} {date}".rstrip()
                         + (f", {place}" if place else ""))
                if v.strip():
                    entry += f" ({v.strip()})"
                if subtree:
                    entry += f" [subtree: {'; '.join(subtree)}]"
                out.append(entry)
        return out
    loser_name = next((n for n in loser.get1("NAME") if n.strip()), "(no name)")
    loser_facts = event_summary(loser)
    loser_fsids = [x for x in loser.get1("_FSFTID") if x.strip()]
    # everything else the loser holds that the merge does not carry:
    # extra NAME lines and the detail under the primary NAME are
    # named in the merge note, never silently dropped with the record
    _pre_extra = []
    # blank NAME lines are absence, not a name: counting one
    # as the primary printed the real name again as "also
    # named", and a blank extra printed "also named " bare
    loser_names = [n for n in loser.get1("NAME") if n.strip()]
    if len(loser_names) > 1:
        _pre_extra.append("also named " + "; ".join(loser_names[1:]))
    name_details = []
    # the primary NAME is the first non-blank one loser_name
    # chose: detail under any other NAME line, a blank one
    # before it included, is labelled with its own value, or
    # the blank's detail read as the primary's and the
    # primary's as an extra name's
    _primary_name_seen = False
    for (_lv, t, v), sub in _level1_spans(loser.lines):
        if t == "NAME":
            _is_primary = bool(v.strip()) and not _primary_name_seen
            if _is_primary:
                _primary_name_seen = True
            for sl, st, sv in sub:
                entry = f"{sl} {st} {sv}".rstrip()
                if not _is_primary:
                    entry = f"under {v.strip() or '(blank)'}: {entry}"
                name_details.append(entry)
    if name_details:
        _pre_extra.append("name details: " + "; ".join(name_details))
    loser_uids = [x for x in loser.get1("_UID") if x.strip()]
    # a CHAN timestamp dies with the record on any edit; name its
    # whole subtree in the note so the loss is on the record too.
    # Subordinate lines under scalar tags carried by value only
    # (SEX, _FSFTID, _UID) likewise: a SOUR under SEX must be
    # named in the note, not dropped with the record
    for (_lv, t, v), sub in _level1_spans(loser.lines):
        subtree = [f"{sl} {st} {sv}".rstrip() for sl, st, sv in sub]
        if t == "CHAN":
            chan_date = next((sv for sl, st, sv in sub
                              if sl == 2 and st == "DATE" and sv), "")
            if chan_date:
                _pre_extra.append(f"its CHAN date was {chan_date}")
            if subtree:
                _pre_extra.append(
                    "its CHAN subtree was: " + "; ".join(subtree))
        elif t in ("SEX", "_FSFTID", "_UID") and subtree:
            _pre_extra.append(
                f"detail under its {t} {v}, not carried: "
                + "; ".join(subtree))
    # validate everything that can refuse after mutation begins,
    # before any line moves: a direct caller catching ToolkitError
    # must not be left holding a half-merged model. The merge
    # note text is predicted exactly (shared-link detail and
    # dropped duplicate-link detail are both computable now), so
    # its wrap check runs here too; the later construction is
    # the same text, so no second check is needed there.
    _pre_note_blocks = _note_spans(loser.lines)
    for _nb in _pre_note_blocks:
        for _lv, _t, _v in _nb:
            if _is_pointer_line(loser, _lv, _t, _v,
                                "NOTE" if _lv > 1 else None) \
                    and _xref_key(_v) == _xref_key(loser.xref):
                raise ToolkitError(
                    f"REFUSED: a note on {loser.xref} points at the loser "
                    "record itself; moving it would leave the survivor "
                    "holding a dangling pointer. Flag the pair to "
                    "the owner instead.")
    for _tag in ("FAMC", "FAMS"):
        _have = {_xref_key(x) for x in survivor.get1(_tag)}
        _seen = set()
        for _ref in loser.get1(_tag):
            if _xref_key(_ref) in _seen:
                continue
            _seen.add(_xref_key(_ref))
            _sub = [ln for _h, _s in
                    _subtrees_under(loser.lines, 1, _tag, _ref)
                    for ln in _s]
            if _xref_key(_ref) not in _have:
                if any(_is_pointer_line(loser, sl, st, sv, _tag)
                       and _xref_key(sv) == _xref_key(loser.xref)
                       for sl, st, sv in _sub):
                    raise ToolkitError(
                        f"REFUSED: a detail line under "
                        f"{loser.xref}'s {_tag} {_ref} points "
                        "at the loser record itself; "
                        "carrying it would leave the "
                        "survivor holding a dangling "
                        "pointer. Flag the pair to the owner "
                        "instead.")
            else:
                _shared = [f"{sl} {st} {sv}".rstrip()
                           for sl, st, sv in _sub]
                if _shared:
                    _pre_extra.append(
                        f"detail under the shared {_tag} "
                        f"{ged.resolve(_ref)}, not carried: "
                        + "; ".join(_shared))
    _pre_dropped = []
    # a duplicate copy of the same link line must not count the
    # family-side detail twice: the mutation drops it once, and
    # the predicted note must match what the report names
    _pre_seen_fams = set()
    for _fam_id in loser.get1("FAMC"):
        if _xref_key(_fam_id) in _pre_seen_fams:
            continue
        _pre_seen_fams.add(_xref_key(_fam_id))
        _fam = ged.by_id.get(ged.resolve(_fam_id))
        if _fam is not None:
            _copies = _subtrees_under(
                _fam.lines, 1, "CHIL", loser.xref)
            if not _fam.has1("CHIL", survivor.xref):
                _copies = _copies[1:]
            for _h, _s in _copies:
                _pre_dropped.extend(
                    f"{_fam.xref}: {t} {v}".rstrip() for _lv, t, v in _s)
    _pre_seen_fams = set()
    for _fam_id in loser.get1("FAMS"):
        if _xref_key(_fam_id) in _pre_seen_fams:
            continue
        _pre_seen_fams.add(_xref_key(_fam_id))
        _fam = ged.by_id.get(ged.resolve(_fam_id))
        if _fam is not None:
            _shared_fam = (_fam.has1("HUSB", survivor.xref)
                           or _fam.has1("WIFE", survivor.xref))
            for _slot in ("HUSB", "WIFE"):
                _copies = _subtrees_under(
                    _fam.lines, 1, _slot, loser.xref)
                if not _shared_fam:
                    _copies = _copies[1:]
                for _h, _s in _copies:
                    _pre_dropped.extend(
                        f"{_fam.xref}: {t} {v}".rstrip() for _lv, t, v in _s)
    if _pre_dropped:
        _pre_extra.append(
            "detail under a duplicate family link, not carried: "
            + "; ".join(_pre_dropped))
    _pre_summary = "; ".join(loser_facts) if loser_facts \
        else "no event facts"
    if _pre_extra:
        _pre_summary += "; " + "; ".join(_pre_extra)
    # one snapshot: the survivor's _FSFTID lines do not move
    # during the merge, so the carry decision below reads this
    s_fsids = [x for x in survivor.get1("_FSFTID") if x.strip()]
    _loser_fsid_distinct = list(dict.fromkeys(
        x.strip().upper() for x in loser_fsids))
    _fsid_pre = (f" Its FamilySearch ID was {', '.join(loser_fsids)}."
                 if loser_fsids and (s_fsids
                                     or len(_loser_fsid_distinct) != 1)
                 else "")
    _uid_pre = (f" Its _UID was {', '.join(loser_uids)}."
                if loser_uids else "")
    _pre_note = (f"Merged {loser.xref} ({loser_name}) into this "
                 f"record as the same person. The merged record "
                 f"held: {_pre_summary}.{_fsid_pre}{_uid_pre} Its "
                 "family links now point here; its own event "
                 "facts were not copied over and stand in this "
                 "note only.")
    _pre_note = "".join(
        c if not _is_control_char(c) else " " for c in _pre_note)
    clean_value("note text", _pre_note)
    _pre_chunks = wrap_note_text(_pre_note)
    _retire_chunks(loser.xref)
    if any(c.startswith(("@", " ")) for c in _pre_chunks):
        raise ToolkitError(
            "REFUSED: the merge note would start a continuation line "
            "with a space or @. Flag the pair to the owner instead.")
    changes = []
    dropped = []
    dropped_lines = []
    _dropped_groups = []
    def _repoint_first(fam, tags):
        # duplicate copies of the loser's link (direct caller on
        # an unhealthy file; the CLI gate refuses them) drop
        # with their detail named, never rewrite into duplicate
        # survivor links
        seen_tags, out_lines, i = set(), [], 0
        while i < len(fam.lines):
            ln = fam.lines[i]
            if ln[0] == 1 and ln[1] in tags and \
                    _xref_key(ln[2]) == _xref_key(loser.xref):
                j = _span_end(fam.lines, i, 1)
                if ln[1] in seen_tags:
                    dropped.extend(
                        f"{fam.xref}: {t} {v}".rstrip()
                        for _lv, t, v in fam.lines[i + 1:j])
                    dropped_lines.extend(fam.lines[i + 1:j])
                    _dropped_groups.append((fam, fam.lines[i + 1:j]))
                    i = j
                    continue
                seen_tags.add(ln[1])
                ln[2] = survivor.xref
            out_lines.append(ln)
            i += 1
        fam.lines = out_lines
    # repoint the family-side links
    repointed = []
    for fam_id in loser.get1("FAMC"):
        # pre-validation above refused any loser family link
        # that does not resolve to a FAM, so fam stands here
        fam = ged.by_id.get(ged.resolve(fam_id))
        _before = [tuple(ln) for ln in fam.lines]
        if fam.has1("CHIL", survivor.xref):
            # detail under every duplicate CHIL copy is named:
            # the drop below removes them all
            for _header, sub in _subtrees_under(
                    fam.lines, 1, "CHIL", loser.xref):
                dropped.extend(
                    f"{fam.xref}: {t} {v}".rstrip() for _lv, t, v in sub)
                dropped_lines.extend(sub)
                _dropped_groups.append((fam, sub))
            fam.lines = drop_lines_with_subtrees(fam.lines, 1, "CHIL", loser.xref)
        else:
            _repoint_first(fam, ("CHIL",))
        # a one-sided loser link on an unhealthy file may name a
        # family with no matching line to move: no line changed,
        # so no dirty stamp and no repointed claim
        if [tuple(ln) for ln in fam.lines] != _before:
            fam.dirty = True
            repointed.append(fam.xref)
    for fam_id in loser.get1("FAMS"):
        # pre-validation above refused any loser family link
        # that does not resolve to a FAM, so fam stands here
        fam = ged.by_id.get(ged.resolve(fam_id))
        _before = [tuple(ln) for ln in fam.lines]
        if fam.has1("HUSB", survivor.xref) or fam.has1("WIFE", survivor.xref):
            # mirror the duplicate-CHIL path: detail under the
            # loser's duplicate spouse line is named, never dropped
            # silently with the line, under every copy
            for slot in ("HUSB", "WIFE"):
                for _header, sub in _subtrees_under(
                        fam.lines, 1, slot, loser.xref):
                    dropped.extend(
                        f"{fam.xref}: {t} {v}".rstrip() for _lv, t, v in sub)
                    dropped_lines.extend(sub)
                    _dropped_groups.append((fam, sub))
            fam.lines = drop_lines_with_subtrees(fam.lines, 1, "HUSB", loser.xref)
            fam.lines = drop_lines_with_subtrees(fam.lines, 1, "WIFE", loser.xref)
        else:
            _repoint_first(fam, ("HUSB", "WIFE"))
        if [tuple(ln) for ln in fam.lines] != _before:
            fam.dirty = True
            repointed.append(fam.xref)
    carried = []
    # lines actually relocated onto the survivor, for
    # verify_model's over-long pool: crediting every loser
    # raw line would let a dropped over-long event line
    # cover a matching new line introduced elsewhere
    _relocated_lines = []
    # the survivor's own link lines; a transferred link keeps the
    # detail lines that hung under the loser's copy of it (a PEDI
    # adoption marker, a note on the link): they are part of what
    # the link says and must not vanish with the loser record
    for tag in ("FAMC", "FAMS"):
        have = {_xref_key(x) for x in survivor.get1(tag)}
        seen_refs = set()
        for ref in loser.get1(tag):
            if _xref_key(ref) in seen_refs:
                # a duplicate copy of a link already handled: its
                # detail was carried or named with the first pass,
                # which reads every copy
                continue
            seen_refs.add(_xref_key(ref))
            # detail under every duplicate copy of the loser's
            # link, not only the first
            sub_lines = [list(ln) for _header, sub in
                         _subtrees_under(loser.lines, 1, tag, ref)
                         for ln in sub]
            # a link the survivor already carries needs no second
            # copy: detail under the loser's copy is named in the
            # predicted merge note (_pre_extra), not appended here
            if _xref_key(ref) not in have:
                # canonical casing, not the loser's spelling
                survivor.lines.append([1, tag, ged.resolve(ref)])
                have.add(_xref_key(ref))
                if sub_lines:
                    # self-pointer detail already refused in
                    # pre-validation, before any line moved
                    survivor.lines.extend(sub_lines)
                    _relocated_lines.extend(sub_lines)
                    carried.append(
                        f"{tag} {ged.resolve(ref)} with its "
                        f"{len(sub_lines)} detail line(s)")
    if dropped_lines:
        # reserve now, retire across runs after the loser
        # record leaves below, when a sole mention in the
        # dropped detail is truly gone from the file
        ged.reserve_ids_in_lines(dropped_lines)
    # a union the merge creates between ancestor and descendant,
    # or between siblings, is named like marry names it: the
    # identity may still be right and the seating wrong, so warn
    # rather than refuse
    # survivor's FAMS already carry every loser family and the
    # family spouse slots point at survivor, so spouses(loser)
    # is a subset of spouses(survivor) here, not a second set
    _survivor_ancestors = ancestor_ids(ged, survivor.xref)
    for _sp in sorted(spouses(survivor)):
        _spx = ged.resolve(_sp)
        # survivor alone: the loser's FAMC links already sit on
        # survivor, so its ancestors are survivor's, and family
        # spouse links pointing at loser were rewritten to
        # survivor above, so a loser clause could never fire
        if _xref_key(_spx) in _survivor_ancestors \
                or _xref_key(survivor.xref) in ancestor_ids(ged, _spx):
            carried.append(
                f"WARNING survivor is spouse of {_spx}, an "
                "ancestor or descendant; review the seating")
        _spb = ged.by_id.get(_spx)
        if _spb is not None:
            # loser's FAMC links already sit on survivor by here
            _mine = {_xref_key(x) for x in survivor.get1("FAMC")}
            if _mine & {_xref_key(x) for x in _spb.get1("FAMC")}:
                carried.append(
                    f"WARNING survivor is spouse of {_spx}, a "
                    "sibling by childhood family; review the seating")
    famc_now = survivor.get1("FAMC")
    if len({_xref_key(x) for x in famc_now}) > 1:
        carried.append(
            "WARNING survivor carries multiple childhood "
            f"families ({', '.join(ged.resolve(x) for x in famc_now)}); review the seating")
    if not s_sex and l_sex:
        # a blank SEX line on the survivor takes the inherited
        # value in place; appending beside it left an empty
        # duplicate SEX tag. Further bare blank copies go too
        _blank_sex = [i for i, ln in enumerate(survivor.lines)
                      if ln[0] == 1 and ln[1] == "SEX"
                      and not ln[2].strip()]
        if _blank_sex:
            survivor.lines[_blank_sex[0]][2] = l_sex[0]
            for _i in reversed(_blank_sex[1:]):
                if _i + 1 >= len(survivor.lines) or \
                        survivor.lines[_i + 1][0] <= 1:
                    del survivor.lines[_i]
        else:
            survivor.lines.append([1, "SEX", l_sex[0]])
        carried.append(f"sex {l_sex[0]}")
    if not s_fsids and len(_loser_fsid_distinct) == 1:
        # normalized as add-person writes it and the distinct
        # check compared it: raw inheritance carried exporter
        # spaces and mixed case onto the survivor. A blank
        # _FSFTID line on the survivor takes the value in
        # place, like a blank SEX above; appending beside it
        # left an empty duplicate _FSFTID tag. Further bare
        # blank copies go too.
        _fsid_carried = _loser_fsid_distinct[0]
        _blank_fsid = [i for i, ln in enumerate(survivor.lines)
                       if ln[0] == 1 and ln[1] == "_FSFTID"
                       and not ln[2].strip()]
        if _blank_fsid:
            survivor.lines[_blank_fsid[0]][2] = _fsid_carried
            for _i in reversed(_blank_fsid[1:]):
                if _i + 1 >= len(survivor.lines) or \
                        survivor.lines[_i + 1][0] <= 1:
                    del survivor.lines[_i]
        else:
            survivor.lines.append([1, "_FSFTID", _fsid_carried])
        carried.append(f"FamilySearch ID {_fsid_carried}")
    # the loser's notes move over whole, continuations included
    note_blocks = _pre_note_blocks
    # a NOTE pointer at the loser was already refused in
    # pre-validation; prose naming it moves and is warned about
    # duplicate notes move whole like the rest (add-note warns
    # the same way): a note the survivor already carries, or a
    # repeat inside the loser's own notes, is named so the
    # doubled text is a reviewed choice, not a silent pile-up
    def _note_key(nb):
        # fold continuations the way block_notes does, so a
        # wrapped copy of a note still keys as the same note;
        # a pointer note keys by its record text, matching the
        # survivor side block_notes resolves
        pointer = (nb[0][2] or "").strip()
        if XREF_VALUE_RE.fullmatch(pointer):
            target = ged.by_id.get(ged.resolve(pointer))
            if target is None:
                # key the way block_notes labels it on the
                # survivor side, or the same missing pointer
                # carried twice reads as two different notes
                text = f"{pointer} (note record missing)"
            elif target.type != "NOTE":
                text = f"{pointer} (not a note record)"
            else:
                text = _note_record_text(target)
            return " ".join(text.split()).casefold()
        text = nb[0][2]
        nested_conc = False
        for _lv, _t, _v in nb[1:]:
            if _t == "CONT" and _lv == 2:
                text += "\n" + _v
                nested_conc = True
            elif _t == "CONC" and (_lv == 2
                                   or (_lv == 3 and nested_conc)):
                text += _v
                nested_conc = _lv == 3
            elif _lv > 1:
                # a citation subtree under the note is not note
                # text, matching block_notes on the survivor side
                break
        return " ".join(text.split()).casefold()
    # block_notes labels level-2 notes "(BIRT note) ..."; the
    # loser's level-1 key carries no label, so strip it or the
    # same text under an event never reads as a duplicate
    seen_note_keys = {
        re.sub(r"^\([^)]+ note\)\s*", "",
               " ".join(t.split()).casefold()) if is2
        else " ".join(t.split()).casefold()
        for t, is2 in _block_notes_entries(ged, survivor)}
    duplicate_notes = 0
    for nb in note_blocks:
        key = _note_key(nb)
        if key and key in seen_note_keys:
            duplicate_notes += 1
        seen_note_keys.add(key)
    for nb in note_blocks:
        survivor.lines.extend(nb)
        _relocated_lines.extend(nb)
    if note_blocks:
        carried.append(f"{len(note_blocks)} note(s) from the loser")
        # prose naming the loser inside a carried note still
        # warns (the loser block itself is skipped above, so
        # its deleted facts cannot false-positive)
        _pat = re.compile(re.escape(loser.xref), re.I)
        for nb in note_blocks:
            # fold CONC payloads onto the line they continue
            # before scanning, as _free_text_refs does: a wrapped
            # note can split the loser xref across the join
            # ("see @I" / "CONC 2@"), and raw-line scanning
            # missed it. CONT starts a new logical line.
            _entries = []
            for _lv, _t, _v in nb:
                if _t == "CONC" and _entries:
                    _entries[-1][1] += _v
                else:
                    _entries.append([_t, _v])
            for _t, _v in _entries:
                if "@" in _v and _pat.search(_v):
                    text_refs.append(
                        f"{survivor.xref}: {_t} {_v}".rstrip())
    if duplicate_notes:
        carried.append(
            f"WARNING {duplicate_notes} carried note(s) duplicate "
            "a note already on the survivor or another carried "
            "note; moved anyway, review before keeping both")
    # the merge note itself: what the loser was and what it held.
    # The report summary is the predicted one the note carries,
    # not a second assembly from _pre_extra after mutation:
    # shared-link and dropped duplicate-link detail were folded
    # into _pre_summary before any line moved, so note and
    # report cannot disagree on what was dropped
    # the note is the exact text predicted and validated before
    # any line moved, not a second assembly that could drift
    # from the validated one (control characters already shown
    # as spaces there; the report keeps the summary verbatim)
    # the exact chunks validated before any line moved
    survivor.lines.append([1, "NOTE", _pre_chunks[0]])
    for extra_chunk in _pre_chunks[1:]:
        survivor.lines.append([2, "CONC", extra_chunk])
    survivor.dirty = True
    # the loser's raw lines leave ged.blocks with it; record
    # only the lines actually carried over, so
    # verify_model's over-long pool credits a pre-existing
    # long NOTE relocated onto the survivor and nothing
    # the merge dropped
    # no rstrip: a relocated CONC/CONT/NOTE value can end in a
    # real trailing space render() re-emits, and the pool
    # credit must match that line byte for byte
    # credit only copies the loser's own raw held: in a chained
    # merge (I3 into I2, then I2 into I1) the carried note is
    # relocated twice but was one original line, and crediting
    # it twice would let a new identical over-long line
    # elsewhere in the batch consume the phantom second credit.
    # Parallel merges of identical notes still credit each,
    # since each loser raw held its own copy.
    _loser_raw_pool = Counter(_canonical_raw(r) for r in loser.raw)
    _carried_pool = Counter()
    _fresh_pool = Counter()
    for lv, t, v in _relocated_lines:
        _cline = _canonical_raw(f"{lv} {t}" + (f" {v}" if v else ""))
        _carried_pool[_cline] += 1
        if _loser_raw_pool[_cline] > 0:
            _loser_raw_pool[_cline] -= 1
            _fresh_pool[_cline] += 1
            ged._relocated_raw_lines.append((survivor, _cline))
    # Credits keyed to the loser (a chained merge relocated
    # the line onto it earlier) follow the line to the
    # survivor, but only for lines this merge actually
    # carries and only up to the carried copies the fresh
    # credits above did not already cover. A credit for a
    # line the merge drops instead (detail under a shared
    # FAMC/FAMS link, named in the merge note but not
    # appended) must die with the loser: rekeying it
    # unconditionally left an unbacked credit in
    # verify_model's pool that a new identical over-long
    # line elsewhere in the batch could consume.
    _rekey_allowance = _carried_pool - _fresh_pool
    _kept_credits = []
    for e in ged._relocated_raw_lines:
        if isinstance(e, tuple) and e[0] is loser:
            if _rekey_allowance[e[1]] > 0:
                _rekey_allowance[e[1]] -= 1
                _kept_credits.append((survivor, e[1]))
            # else dropped with the line it credited
        else:
            _kept_credits.append(e)
    ged._relocated_raw_lines = _kept_credits
    _kept_sourced = []
    for e in ged._relocated_from_source:
        if len(e) == 3 and e[1] is loser:
            if _rekey_allowance[e[2]] > 0:
                _rekey_allowance[e[2]] -= 1
                _kept_sourced.append((e[0], survivor, e[2]))
            # else dropped with the line it credited
        else:
            _kept_sourced.append(e)
    ged._relocated_from_source = _kept_sourced
    ged.blocks.remove(loser)
    ged.forget(loser.xref)
    # Retire the loser id directly in the retirement NOTE, not
    # only by naming it in the merge note: the merge note could
    # be edited away later, and then next_id could reissue it.
    note_id = retire_ids(ged, [loser.xref])
    # loser.lines whole, not only the dropped family-link
    # detail: ids still named intact elsewhere (the merge note
    # included) are left alone by the remaining-file scan
    _drop_relocated_credits(ged, _dropped_groups)
    _extra_retired = _retire_dropped_ids(
        ged, loser.lines + dropped_lines)
    changes.append(f"Merge {loser.xref} ({loser_name}) into {survivor.xref}")
    changes.append(f"  loser id retired in {note_id}, never reissued"
                   + (f", with noted id(s) "
                      f"{', '.join(_extra_retired)}"
                      if _extra_retired else ""))
    if same_sex_override_fams:
        changes.append("  same-sex override used (--allow-same-sex) "
                       f"for spouse slot in {', '.join(same_sex_override_fams)}")
    if repointed:
        unique_repointed = list(dict.fromkeys(repointed))
        changes.append(
            f"  families repointed: {', '.join(unique_repointed)}")
    if carried:
        changes.append(f"  carried to the survivor: {'; '.join(carried)}")
    if dropped:
        changes.append("  lines dropped with a duplicate family link: "
                       + "; ".join(dropped))
    changes.append("  loser facts not copied (in the merge note): "
                   + "".join(c if not _is_control_char(c) else " "
                             for c in _pre_summary))
    if text_refs:
        changes.append(_free_text_warning(loser.xref, text_refs))
    return changes


def lv_is_spouse(line, xref):
    return line[0] == 1 and line[1] in ("HUSB", "WIFE") and _xref_key(line[2]) == _xref_key(xref)


def ch_unlink_spouse(ged, a):
    """the owner-gated: remove one spouse link between a person and a
    family, both ways. The repair for artifact seatings: a record
    seated as a spouse where it does not belong (a man in his own
    wife slot, a son in his father's). The person and the family
    both stay; only the link goes. Lines carried under either link
    line are named in the report, never dropped silently."""
    case = require_approved(a, "unlink-spouse")
    fam = ged.by_id.get(ged.resolve(a.family))
    person = ged.by_id.get(ged.resolve(a.person))
    if fam is None or fam.type != "FAM":
        raise ToolkitError(f"No such family: {a.family}")
    if person is None or person.type != "INDI":
        raise ToolkitError(f"No such person: {a.person}")
    slots = [ln[1] for ln in fam.lines
             if lv_is_spouse(ln, person.xref)]
    if len(set(slots)) > 1:
        raise ToolkitError(
            f"REFUSED: {person.xref} sits in both spouse slots "
            f"of {fam.xref}; which link to remove is ambiguous. "
            "Flag the family to the owner.")
    slot = slots[0] if slots else None
    if slot is None:
        raise ToolkitError(
            f"REFUSED: {person.xref} is not a spouse in {fam.xref}.")
    if not person.has1("FAMS", fam.xref):
        raise ToolkitError(
            f"REFUSED: {person.xref} does not carry FAMS {fam.xref}; "
            "the link is one-sided, fix that first.")
    dropped = []
    dropped_lines = []
    _dropped_groups = []
    for block, tag, value in ((fam, slot, person.xref),
                              (person, "FAMS", fam.xref)):
        for _header, sub in _subtrees_under(
                block.lines, 1, tag, value):
            dropped_lines.extend(sub)
            _dropped_groups.append((block, sub))
    for _rx in _collect_retired_ids(
            dropped_lines,
            active_keys={_xref_key(x) for x in ged.by_id}):
        _retire_chunks(_rx)
    for block, tag, value in ((fam, slot, person.xref),
                              (person, "FAMS", fam.xref)):
        # every duplicate copy: drop_lines_with_subtrees removes
        # them all, so detail under a second copy must be named
        # too, not dropped unreported. dropped_lines was already
        # collected above for retirement validation; reuse it
        for _header, sub in _subtrees_under(
                block.lines, 1, tag, value):
            dropped.extend(
                f"{block.xref}: {t} {v}".rstrip() for _lv, t, v in sub)
        block.lines = drop_lines_with_subtrees(block.lines, 1, tag, value)
        block.dirty = True
    if dropped_lines:
        _drop_relocated_credits(ged, _dropped_groups)
        _retire_dropped_ids(ged, dropped_lines)
    msg = (f"Unlink {person.xref} as {slot} of {fam.xref} "
           f"(the owner-approved case: {case})")
    if not any(x.strip() for t in ("HUSB", "WIFE")
               for x in fam.get1(t)):
        msg += (" (WARNING: the family now has no spouse"
                + ("" if any(x.strip() for x in fam.get1("CHIL")) else
                   " and no children; removing it is remove-family, "
                   "the owner-gated") + ")")
    if dropped:
        msg += (" (also removed with the link lines: "
                + "; ".join(dropped) + ")")
    return [msg]


def _merged_note_ids(text):
    """Ids from "Merged @I9@ (Name) into this record" clauses.
    The name may carry nested parentheses ("Jane (Jenny) /Doe/"),
    so the parenthesised span is balance-scanned, and each clause
    is matched on its own: a greedy regex span swallowed every
    clause after the first in a multi-merge note."""
    out = []
    for m in re.finditer(r"Merged (@[A-Za-z0-9_]+@)", text, re.I):
        rest = text[m.end():]
        if rest.startswith(" ("):
            depth = 0
            for i, ch in enumerate(rest[1:], 1):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        rest = rest[i + 1:]
                        break
            if depth > 0:
                # unbalanced "(" in the name: depth never returns
                # to 0, but the clause still ends ") into" (or a
                # bare " into"); without this fallback a custom
                # non-numeric xref drops out of retirement
                if re.search(r"\s+into\b", rest, re.I):
                    out.append(m.group(1))
                continue
        if re.match(r"\s+into\b", rest, re.I) or \
                re.search(r"\)\s+into\b", rest, re.I):
            # second arm: an unbalanced ")" in the name closed
            # the span early, leaving ") into" further along
            out.append(m.group(1))
    return out


def ch_remove_person(ged, a):
    """the owner-gated: delete a person record that carries no family
    links at all. The repair for phantom records (a duplicate seated
    as its own twin's spouse, say) once their last link is unlinked.
    Refuses anyone still linked, and anyone another record points
    at. The run report lists everything the record held, and the
    pre-change backup keeps it recoverable."""
    case = require_approved(a, "remove-person")
    person = ged.by_id.get(ged.resolve(a.person))
    if person is None or person.type != "INDI":
        raise ToolkitError(f"No such person: {a.person}")
    links = person.get1("FAMC") + person.get1("FAMS")
    if links:
        raise ToolkitError(
            f"REFUSED: {person.xref} still carries family links "
            f"({', '.join(ged.resolve(x) for x in links)}); unlink or reseat them first.")
    stray = []
    for b in ged.blocks:
        if b is person:
            continue
        for _lv, t, v, is_pointer in _classified_lines(b):
            # canonical xref, not the caller's spelling: a direct
            # caller passing a case variant (or an unnormalized id
            # resolve() still found) must not slip past this scan.
            # Live pointers only: prose naming the person is the
            # free-text warning below, not a dangling reference.
            if is_pointer and _xref_key(v) == _xref_key(person.xref):
                stray.append(f"{b.xref or b.type}: {t} {ged.resolve(v)}")
    if stray:
        raise ToolkitError(
            f"REFUSED: other records point at {person.xref} "
            f"({'; '.join(stray[:5])}); resolve those first.")
    text_refs = _free_text_refs(ged, person.xref, skip=person)
    name = next((n for n in person.get1("NAME") if n.strip()), "(no name)")
    # the report lists everything the record held, as the docstring
    # promises: every level-1 line and its whole subtree at every
    # level, nothing truncated, the same completeness the merge
    # note gives a loser's facts. A level-3 PAGE under a level-2
    # SOUR, or a note past sixty characters, dies with the record
    # too and must stand in the report in full. _FSFTID and _UID
    # values are reported separately below, and the CHAN stamp is
    # noise, not content; detail hanging under any of those three
    # is still named.
    held = []
    # the header name is the first non-blank NAME; that span is
    # the one already named in the report header, wherever it
    # sits among blank NAME lines
    _header_name_seen = False
    for (_lv, t, v), sub_lines in _level1_spans(person.lines):
        subtree = [f"{sl} {st} {sv}".rstrip()
                   for sl, st, sv in sub_lines]
        if t in PERSON_EVENT_TAGS:
            date = next((sv for sl, st, sv in sub_lines
                         if sl == 2 and st == "DATE"), "")
            place = next((sv for sl, st, sv in sub_lines
                          if sl == 2 and st == "PLAC"), "")
            entry = (f"{t} {date}".rstrip()
                     + (f", {place}" if place else "")
                     + (f" ({v.strip()})" if v.strip() else ""))
            if subtree:
                entry += f" [subtree: {'; '.join(subtree)}]"
            held.append(entry)
        elif t == "NAME":
            if v.strip() and not _header_name_seen:
                _header_name_seen = True
                # the header name is in the report already; only
                # its detail lines are held items
                if subtree:
                    held.append("name details: " + "; ".join(subtree))
            else:
                # a blank NAME line is still a line the record
                # held, even when it is the only one: reporting
                # "nothing at all" for it while two blank NAME
                # lines report both was the inconsistency
                entry = f"NAME {v}".rstrip() if v.strip() \
                    else "NAME (blank)"
                if subtree:
                    entry += f" [subtree: {'; '.join(subtree)}]"
                held.append(entry)
        elif t in ("_FSFTID", "_UID", "CHAN"):
            if t == "CHAN":
                detail = [f"{sl} {st} {sv}".rstrip()
                          for sl, st, sv in _chan_detail(sub_lines)]
            else:
                detail = subtree
            if detail:
                held.append(f"detail under {t}{' ' + v if v else ''}: "
                            + "; ".join(detail))
        else:
            entry = f"{t} {v}".rstrip()
            if subtree:
                entry += f" [subtree: {'; '.join(subtree)}]"
            held.append(entry)
    fsids = [x for x in person.get1("_FSFTID") if x.strip()]
    uids = [x for x in person.get1("_UID") if x.strip()]
    # ids this record's merge notes kept retired die with it, so
    # they are retired again alongside its own id. Only ids with
    # no live record qualify: an ordinary note naming a living
    # person's id must not retire that id while they still hold it
    active_ids = {_xref_key(x) for x in ged.by_id}
    # ids named in ordinary notes on this record stay retired
    # only while the note exists (next_id scans note text);
    # deleting the record must not free them for reissue, so
    # they are retired alongside the merged ids. Any line's
    # text, not only NOTE: an id named in a PLAC or a citation
    # PAGE was held retired by the allocator scan while this
    # record stood. Only allocator-shaped tokens retire from
    # prose: @see@ or @example.com@ carries no digit, so
    # next_id could never reissue it
    retired_note_ids = _collect_retired_ids(
        person.lines, exclude_keys={_xref_key(person.xref)},
        active_keys=active_ids)
    for _rx in [person.xref] + retired_note_ids:
        _retire_chunks(_rx)
    _drop_relocated_credits(ged, [(person, person.lines)])
    ged.blocks.remove(person)
    ged.forget(person.xref)
    retired_note_ids = _ids_gone_from_file(ged, retired_note_ids)
    note_id = retire_ids(ged, [person.xref] + retired_note_ids)
    msg = (f"Remove person {person.xref} ({name}; the owner-approved case: "
           f"{case}; id retired in {note_id}, never reissued"
           + (f", with noted id(s) {', '.join(retired_note_ids)}"
              if retired_note_ids else "") + ")")
    if held:
        msg += f"; held: {'; '.join(held)}"
    elif any(n.strip() for n in person.get1("NAME")):
        msg += "; held: nothing but the name"
    elif fsids or uids:
        msg += "; held: no facts"
    else:
        msg += "; held: nothing at all"
    if fsids:
        msg += f"; FamilySearch ID {', '.join(fsids)}"
    if uids:
        msg += f"; _UID {', '.join(uids)}"
    changes = [msg]
    if text_refs:
        changes.append(_free_text_warning(person.xref, text_refs))
    return changes


def ch_rename(ged, a):
    # omitted part inherits the existing NAME part; an explicit empty
    # string clears it. --suffix works the same way: absent keeps
    # the existing suffix, --suffix "Jr." sets it, --suffix ""
    # clears it. Filled in once the person is loaded, below.
    suffix_in = getattr(a, "suffix", None)
    if a.given is None and a.surname is None and suffix_in is None:
        raise ToolkitError(
            "REFUSED: rename needs --given, --surname, --suffix, "
            "or a combination.")
    given_in, surname_in = a.given, a.surname
    # type-check before stripping, as in ch_add_person
    clean_value("given name", a.given)
    clean_value("surname", a.surname)
    clean_value("name suffix", suffix_in)
    given = (a.given or "").strip()
    surname = (a.surname or "").strip() or None
    if suffix_in is not None:
        suffix_in = suffix_in.strip()
        check_name_part("name suffix", suffix_in)
    for part, what in ((given, "given name"), (surname, "surname")):
        check_name_part(what, part)
    person = ged.by_id.get(ged.resolve(a.person))
    if person is None or person.type != "INDI":
        raise ToolkitError(f"No such person: {a.person}")
    # messages name the record's own casing, not the caller's;
    # a local, so a direct caller's namespace is not rewritten
    who = person.xref
    starts = [i for i, (lv, t, v) in enumerate(person.lines)
              if lv == 1 and t == "NAME"]
    if not starts:
        raise ToolkitError(f"REFUSED: {who} has no NAME line to rename.")
    if len(starts) > 1:
        raise ToolkitError(
            f"REFUSED: {who} has {len(starts)} NAME lines; rename "
            "cannot tell which one is the person's name.")
    idx = starts[0]
    end = _span_end(person.lines, idx, 1)
    if any(lv == 2 and t in ("CONC", "CONT")
           for lv, t, _v in person.lines[idx + 1:end]):
        # the NAME value is only the first chunk; the rebuild
        # keeps other subordinate lines verbatim, so a wrapped
        # NAME's continuation would ride onto the new name
        raise ToolkitError(
            f"REFUSED: {who}'s NAME carries CONC/CONT "
            "continuation lines; rename cannot tell where the "
            "wrapped name text belongs. Flag the record to the owner.")
    for k in ("GIVN", "SURN"):
        if sum(1 for lv, t, _v in person.lines[idx + 1:end]
               if lv == 2 and t == k) > 1:
            raise ToolkitError(
                f"REFUSED: {who} carries more than one {k} "
                "line; rename would silently drop the extras.")
    old_name = person.lines[idx][2]
    suffix = ""
    # structured suffix read before the trailing-qualifier
    # refusal below: a trailing word that matches NSFX is the
    # record's suffix, as the slashless path already treats it,
    # not an unrecognised qualifier
    nsfx = [v.strip() for lv, t, v in person.lines[idx + 1:end]
            if lv == 2 and t == "NSFX"]
    if len(nsfx) > 1:
        raise ToolkitError(
            f"REFUSED: {who} carries more than one NSFX "
            "line; rename cannot tell which suffix is real.")
    # one match for given/surname/trailing, reused below
    m_old = re.match(r"^(.*?)\s*/([^/]*)/\s*(.*)$", old_name)
    if m_old:
        if "/" in m_old.group(3):
            raise ToolkitError("REFUSED: name has extra slash segments; rename cannot parse it safely.")
        trailing = m_old.group(3).strip()
        if suffix_in is not None:
            suffix = suffix_in
        elif trailing and (trailing.rstrip(".").lower()
                in RECOGNISED_SUFFIXES
                or (nsfx and nsfx[0] and trailing.rstrip(".").lower()
                    == nsfx[0].rstrip(".").lower())):
            suffix = trailing
        elif trailing:
            # Any other trailing words are a qualifier rename
            # cannot tell from a suffix, whatever the given part
            # holds: accepting them would mint a structured NSFX
            # out of prose ("John /Smith/ Captain"). Refuse
            # instead: the owner can keep it with --suffix, replace
            # it, or clear it with --suffix "".
            raise ToolkitError(
                f"REFUSED: {who}'s name {old_name!r} carries "
                f"the trailing qualifier {trailing!r}, which rename "
                "cannot tell from a name suffix. Pass --suffix to "
                "keep or replace it, or --suffix \"\" to clear it.")
    elif suffix_in is not None:
        suffix = suffix_in
    else:
        # No surname markers: a recognised suffix token at the end
        # (John Smith Jr.) is preserved, not discarded by a full
        # rename that supplies both name parts.
        words = old_name.split()
        if len(words) > 1 and words[-1].rstrip(".").lower() \
                in RECOGNISED_SUFFIXES:
            suffix = words[-1]
    if suffix_in is None and not suffix and m_old:
        # a recognised suffix inside the surname markers
        # ("John /Smith Jr./", no NSFX, nothing trailing) is
        # the record's suffix: promote it, or the SURN shedding
        # below strips "Jr." off the inherited surname and the
        # rebuild drops it silently on a partial rename. An
        # explicit --suffix clear/replace still sheds it.
        _iw = m_old.group(2).split()
        if len(_iw) > 1 and _iw[-1].rstrip(".").lower() \
                in RECOGNISED_SUFFIXES:
            suffix = _iw[-1]
    if suffix_in is None:
        if nsfx and nsfx[0]:
            if suffix and suffix.rstrip(".").lower() != \
                    nsfx[0].rstrip(".").lower():
                raise ToolkitError(
                    f"REFUSED: {who}'s NAME suffix {suffix!r} "
                    f"disagrees with NSFX {nsfx[0]!r}; pass --suffix "
                    "to say which one stands.")
            # structured suffix with no NAME trailing text: carry it
            # into the rebuilt NAME so the two cannot disagree
            suffix = suffix or nsfx[0]
    def _old_suffixes():
        # every spelling of a suffix this record already
        # carries: the kept or incoming suffix, the structured
        # NSFX, the NAME trailing text after the surname
        # markers, and a recognised trailing token on a
        # slashless NAME. One set for the SURN disagreement
        # check and the SURN suffix shedding below, so an
        # explicit --suffix clear or replace sheds the old
        # suffix from SURN instead of refusing over it when
        # no NSFX line exists
        olds = {suffix.rstrip(".").lower()} if suffix else set()
        olds |= {x.rstrip(".").lower() for x in nsfx if x}
        if m_old and m_old.group(3).strip():
            olds.add(m_old.group(3).strip().rstrip(".").lower())
        _words = old_name.split()
        if len(_words) > 1 and _words[-1].rstrip(".").lower() \
                in RECOGNISED_SUFFIXES:
            olds.add(_words[-1].rstrip(".").lower())
        # a recognised suffix inside the surname markers
        # ("John /Smith Jr./", no NSFX) is an old suffix too;
        # the trailing slash hid it from the token check above
        if m_old:
            _iw = m_old.group(2).split()
            if len(_iw) > 1 and _iw[-1].rstrip(".").lower() \
                    in RECOGNISED_SUFFIXES:
                olds.add(_iw[-1].rstrip(".").lower())
        return olds
    def _old_suffix_strings():
        # spellings, not just keys: NSFX, a recognised trailing
        # token, and the kept suffix. An incoming --suffix is
        # deliberately absent, it is not in the old NAME yet
        out = [x for x in nsfx if x]
        _w = old_name.split()
        if len(_w) > 1 and _w[-1].rstrip(".").lower() \
                in RECOGNISED_SUFFIXES:
            out.append(_w[-1])
        if suffix_in is None and suffix:
            out.append(suffix)
        return out
    if given_in is None or surname_in is None:
        parts = {t: v for lv, t, v in person.lines[idx + 1:end]
                 if lv == 2 and t in ("GIVN", "SURN")}
        need = ((given_in is None and "GIVN" not in parts)
                or (surname_in is None and "SURN" not in parts))
        m = m_old
        if need:
            if m:
                parts.setdefault("GIVN", m.group(1).strip())
                parts.setdefault("SURN", m.group(2).strip())
            elif "GIVN" in parts and "SURN" not in parts and \
                    " ".join(old_name.split()).casefold() in (
                        {" ".join(parts["GIVN"].split()).casefold()} | {
                            " ".join(f"{parts['GIVN']} {_os}".split()).casefold()
                            for _os in _old_suffix_strings()}):
                # matched against the suffix the record already
                # carries, not the incoming one: --suffix "" or a
                # replacement must still account for the old
                # trailing suffix in the slashless NAME
                # surname cleared earlier on a suffixed person:
                # GIVN plus suffix accounts for the whole NAME,
                # so the surname is empty, not ambiguous
                parts.setdefault("SURN", "")
            elif "SURN" in parts and "GIVN" not in parts and \
                    " ".join(old_name.split()).casefold() in (
                        {" ".join(parts["SURN"].split()).casefold()} | {
                            " ".join(f"{parts['SURN']} {_os}".split()).casefold()
                            for _os in _old_suffix_strings()}):
                # the mirror shape: SURN (plus any suffix)
                # accounts for the whole slashless NAME, so
                # the given name is empty. Defaulting GIVN to
                # the whole NAME turned "Smith" with SURN
                # Smith into Smith /Jones/ on a surname
                # rename, and refused "Smith Jr." outright
                parts.setdefault("GIVN", "")
            elif len(old_name.split()) > 1:
                raise ToolkitError(
                    f"REFUSED: {who}'s name {old_name!r} has no "
                    "surname markers and lacks both GIVN and SURN "
                    "lines, so a partial rename cannot tell given "
                    "from surname. "
                    "Give both parts.")
            else:
                parts.setdefault("GIVN", old_name.strip())
        if m:
            if given_in is None and "GIVN" in parts and parts["GIVN"].strip() != m.group(1).strip():
                raise ToolkitError(f"REFUSED: {who}'s NAME given {m.group(1).strip()!r} disagrees with GIVN {parts['GIVN'].strip()!r}; partial rename would lose name text. Give both parts.")
            if surname_in is None and "SURN" in parts and parts["SURN"].strip() != m.group(2).strip():
                # SURN carrying the suffix itself ("Smith Jr."
                # beside NAME John /Smith/ Jr.) is not a
                # disagreement: the suffix shedding below strips
                # it back to the NAME surname, as it already
                # does for the slashless shape
                _sw52 = parts["SURN"].strip().split()
                # mirror: suffix inside the markers beside a
                # bare SURN ("John /Smith Jr./", SURN Smith) is
                # the same agreement read from the other side;
                # the suffix was already promoted above
                _nw52 = m.group(2).strip().split()
                if not (len(_sw52) > 1
                        and " ".join(_sw52[:-1]) == m.group(2).strip()
                        and _sw52[-1].rstrip(".").lower()
                        in _old_suffixes()) and not (
                        len(_nw52) > 1
                        and " ".join(_nw52[:-1])
                        == parts["SURN"].strip()
                        and _nw52[-1].rstrip(".").lower()
                        in _old_suffixes()):
                    raise ToolkitError(f"REFUSED: {who}'s NAME surname {m.group(2).strip()!r} disagrees with SURN {parts['SURN'].strip()!r}; partial rename would lose name text. Give both parts.")
        if given_in is None:
            given = parts.get("GIVN", "").strip()
        if surname_in is None:
            surname = parts.get("SURN", "").strip() or None
        if not m and suffix_in is None \
                and "GIVN" in parts and "SURN" in parts:
            # slashless NAME with structured parts: the parts
            # (plus any suffix) must account for every word, or
            # a trailing qualifier ("John Smith Captain" with
            # GIVN John, SURN Smith) would vanish silently in
            # the rebuild, where the slashed form refuses it
            # collapsed like old_name below: a GIVN carrying
            # double spaces ("Mary  Ann") must still account
            # for the single-spaced NAME words
            _base = " ".join(
                f"{parts['GIVN']} {parts['SURN']}".split())
            _cands = {_base.casefold()}
            if suffix:
                _cands.add(f"{_base} {suffix}".casefold())
            _old_cf = " ".join(old_name.split()).casefold()
            if _old_cf not in _cands:
                # "give both parts" only helps when the parts
                # do not open the NAME (a full override); when
                # they open it with a qualifier after them, a
                # both-parts rename refuses on that qualifier
                # too, so the hint must not send the operator
                # to a second refusal
                _both = ("" if _old_cf.startswith(
                    _base.casefold() + " ")
                    else ", or give both parts")
                raise ToolkitError(
                    f"REFUSED: {who}'s name {old_name!r} "
                    "carries words its GIVN and SURN lines do not "
                    "account for, which a partial rename would "
                    "silently drop. Pass --suffix to keep or "
                    "replace the trailing qualifier, or "
                    f"--suffix \"\" to clear it{_both}.")
        if surname_in is None and surname:
            # SURN already ending in a suffix ("Smith Jr." beside
            # a NAME trailing Jr.) would print it twice once a
            # suffix is appended, and an explicit --suffix clear
            # or replace must shed the old one too, not only a
            # kept suffix equal to the tail
            _sw = surname.split()
            if len(_sw) > 1 and _sw[-1].rstrip(".").lower() \
                    in _old_suffixes():
                surname = " ".join(_sw[:-1])
    if not m_old and suffix_in is None \
            and given_in is not None and surname_in is not None:
        # slashless NAME whose GIVN and SURN account for its
        # opening words, with more words after them: that tail
        # is a trailing qualifier ("John Smith Captain", GIVN
        # John, SURN Smith), and a full rename dropped it
        # silently where the slashed form refuses it. A NAME
        # the structured parts do not open is a full override,
        # not a qualifier this check can prove.
        _parts = {t: v.strip() for lv, t, v
                  in person.lines[idx + 1:end]
                  if lv == 2 and t in ("GIVN", "SURN")}
        if "GIVN" in _parts and "SURN" in _parts:
            _base = " ".join(
                f"{_parts['GIVN']} {_parts['SURN']}".split())
            _old = " ".join(old_name.split())
            if _old.casefold().startswith(_base.casefold() + " "):
                # casefold can change length (ß -> ss), so the
                # matched prefix in _old is found by cumulative
                # casefold length, not by slicing at len(_base)
                _need = len(_base.casefold())
                _cut = 0
                while _cut < len(_old) and _need > 0:
                    _need -= len(_old[_cut].casefold())
                    _cut += 1
                _tail = _old[_cut:].strip()
                if _tail and _tail.casefold() != suffix.casefold():
                    raise ToolkitError(
                        f"REFUSED: {who}'s name {old_name!r} "
                        f"carries the trailing qualifier "
                        f"{_tail!r}, which rename cannot tell "
                        "from a name suffix. Pass --suffix to "
                        "keep or replace it, or --suffix \"\" "
                        "to clear it.")
    if suffix:
        # an explicit part carrying the suffix as its
        # last word ("--surname 'Smith Jr.'") sheds it, as an
        # inherited SURN already does above; otherwise the
        # rebuilt NAME prints the suffix twice
        _skey = suffix.rstrip(".").lower()
        for _attr in ("given", "surname"):
            _val = given if _attr == "given" else surname
            _explicit = given_in is not None if _attr == "given" \
                else surname_in is not None
            _words = (_val or "").split()
            if _explicit and len(_words) > 1 and \
                    _words[-1].rstrip(".").lower() == _skey:
                _val = " ".join(_words[:-1])
                if _attr == "given":
                    given = _val
                else:
                    surname = _val or None
    if not given and not surname:
        raise ToolkitError("REFUSED: a rename needs at least a given "
                           "name or a surname.")
    # inherited parts are written back too: an empty explicit
    # part is a deliberate clear and passes, a control character
    # inherited from the file does not. Explicit parts were
    # validated upfront and are unchanged, so only inherited
    # ones are checked here, with the same rules either way
    if given_in is None:
        clean_value("given name", given)
    if surname_in is None:
        clean_value("surname", surname)
    if suffix_in is None:
        clean_value("name suffix", suffix)
    for part, what, inherited in (
            (given, "given name", given_in is None),
            (surname, "surname", surname_in is None),
            (suffix, "name suffix", suffix_in is None)):
        if inherited and part and ("/" in part or "@" in part):
            raise ToolkitError(
                f"REFUSED: the existing {what} {part!r} contains a "
                "slash beyond the surname markers or an @; rename "
                "cannot parse it safely. Flag the record to the owner.")
    # a list, not a dict: two NICK lines are two structured
    # parts, and a dict kept only the last one checked
    _structured = [(t, v.strip()) for lv, t, v in
                   person.lines[idx + 1:end]
                   if lv == 2 and t in ("NPFX", "SPFX", "NICK")
                   and v.strip()]
    if given and surname:
        new_name = f"{given} /{surname}/"
    elif surname:
        new_name = f"/{surname}/"
    else:
        new_name = given
    if suffix:
        new_name = f"{new_name} {suffix}"
    def _tokens(text):
        return re.findall(r"[^\W_]+", text.casefold())
    def _stands_in(part, name):
        # token sequence, not substring: NICK Drew inside
        # /Andrew/ never stood in the NAME as a part
        pt, nt = _tokens(part), _tokens(name)
        return bool(pt) and any(
            nt[i:i + len(pt)] == pt
            for i in range(len(nt) - len(pt) + 1))
    for _t, _v in _structured:
        # a standard 2 NICK normally never appears in 1 NAME at
        # all, so its absence from the rebuilt NAME drops
        # nothing; refuse only when the part stood in the old
        # NAME and the rename actually removes it
        if _stands_in(_v, old_name) \
                and not _stands_in(_v, new_name):
            raise ToolkitError(
                f"REFUSED: {who} carries {_t} {_v!r}, which the "
                f"rebuilt NAME {new_name!r} would drop while the "
                "structured line stays; rename cannot tell where "
                "it belongs. Flag the record to the owner.")
    if len(new_name.encode("utf-8")) > MAX_VALUE_BYTES:
        raise ToolkitError(f"REFUSED: the combined NAME line is over {MAX_VALUE_BYTES} bytes.")
    # Rebuild the NAME span: the NAME line takes the new name, and the
    # GIVN and SURN subtrees are rewritten to match its parts (added
    # when missing, dropped whole when the new name has no such part).
    # An explicit --suffix likewise rewrites or drops the NSFX line
    # so the structured part cannot contradict the NAME line; with
    # no --suffix, an existing NSFX is kept verbatim. Every other
    # subordinate line (TYPE, NICK, NPFX, citations) is kept verbatim.
    # rewritten parts keep the slot they already occupied, so a
    # record carrying SURN before GIVN is not silently reordered
    # (which also made a same-name rename look like a change
    # instead of the no-op it is); parts with no existing slot
    # are added after the NAME line
    replacements = {"GIVN": given, "SURN": surname}
    if suffix_in is not None:
        replacements["NSFX"] = suffix
    # a blank NSFX beside a suffixed NAME is an empty slot, not a
    # kept-verbatim value: fill it with the suffix the NAME
    # already carries, or the two keep contradicting each other
    fill_blank_nsfx = suffix_in is None and bool(suffix) and any(
        lv == 2 and t == "NSFX" and not v.strip()
        for lv, t, v in person.lines[idx + 1:end])
    if fill_blank_nsfx:
        replacements["NSFX"] = suffix
    # a part that is not changing keeps its whole subtree: a
    # partial rename of the surname must not refuse over a
    # NOTE under the unchanged GIVN it never touches, and
    # neither must an explicit restatement of the same given
    # name or surname. A part whose value actually changes
    # (a different explicit part, or a SURN shedding its
    # suffix) still refuses, as before.
    preserve_parts = set()
    _missing = object()
    # an explicit empty part restating an already-empty GIVN or
    # SURN is unchanged too: its subtree is preserved, as when
    # the part is omitted. The sentinel default keeps a missing
    # line from reading as a preserved one
    if given == next(
            (v.strip() for lv, t, v in person.lines[idx + 1:end]
             if lv == 2 and t == "GIVN"), _missing):
        preserve_parts.add("GIVN")
    # surname None is the empty surname (the fold above turns ""
    # to None where given stays ""), so compare its empty
    # spelling: None == "" never preserved an empty 2 SURN
    # subtree the way the symmetric empty 2 GIVN was preserved,
    # bare or carrying detail alike
    if (surname or "") == next(
            (v.strip() for lv, t, v in person.lines[idx + 1:end]
             if lv == 2 and t == "SURN"), _missing):
        preserve_parts.add("SURN")
    # symmetric with GIVN/SURN above: an explicit --suffix ""
    # restating an already-empty NSFX is unchanged, so its
    # subtree is preserved; requiring a non-empty suffix here
    # refused over detail under the empty slot instead. A
    # clear of a non-empty NSFX still differs and refuses
    # over subordinate lines, as a changed part should
    if suffix_in is not None and suffix == next(
            (v.strip() for lv, t, v in person.lines[idx + 1:end]
             if lv == 2 and t == "NSFX"), _missing):
        preserve_parts.add("NSFX")
    body = []
    seen_parts = set()
    i = idx + 1
    while i < end:
        lv, t, v = person.lines[i]
        j = _span_end(person.lines, i, lv, end)
        if lv == 2 and t in preserve_parts and t in replacements:
            seen_parts.add(t)
            body.extend(person.lines[i:j])
        elif lv == 2 and t in replacements:
            if j > i + 1 and not (t == "NSFX" and fill_blank_nsfx):
                raise ToolkitError(
                    f"REFUSED: {who} carries lines under {t} "
                    f"({'; '.join(f'{x[1]} {x[2]}' for x in person.lines[i + 1:j])}); "
                    "rename would silently drop them.")
            seen_parts.add(t)
            if replacements[t]:
                body.append([2, t, replacements[t]])
            if t == "NSFX" and fill_blank_nsfx:
                # filling the blank slot keeps its detail lines
                body.extend(person.lines[i + 1:j])
        else:
            body.extend(person.lines[i:j])
        i = j
    # a part with no existing slot joins in canonical order
    # relative to the parts already there: an added SURN goes
    # after an existing GIVN, never before it, and an added
    # GIVN before an existing SURN; NSFX closes the group
    def insert_part(tag, value):
        order = ("GIVN", "SURN", "NSFX")
        pos = len(body)
        for k, ln in enumerate(body):
            if ln[0] == 2 and ln[1] in order and \
                    order.index(ln[1]) > order.index(tag):
                pos = k
                break
        body.insert(pos, [2, tag, value])
    for t in ("GIVN", "SURN"):
        if replacements[t] and t not in seen_parts:
            insert_part(t, replacements[t])
    if suffix and "NSFX" not in seen_parts and not any(
            lv == 2 and t == "NSFX"
            for lv, t, _v in person.lines[idx + 1:end]):
        insert_part("NSFX", suffix)
    new_span = [[1, "NAME", new_name]] + body
    if [list(ln) for ln in person.lines[idx:end]] == new_span:
        raise ToolkitError(
            f"REFUSED: rename would leave {who} as "
            f"{old_name} (a no-op).")
    # structured parts the rebuild added or dropped are changes
    # the NAME line alone does not show; name them
    old_parts = {t for lv, t, _v in person.lines[idx + 1:end]
                 if lv == 2 and t in ("GIVN", "SURN", "NSFX")}
    new_parts = {t for lv, t, _v in body
                 if lv == 2 and t in ("GIVN", "SURN", "NSFX")}
    _replaced = person.lines[idx:end]
    # only lines actually dropped validate for retirement:
    # kept NAME detail copied verbatim into new_span (same
    # objects) must not false-refuse on ids it still holds
    _kept_ids = {id(ln) for ln in new_span}
    _dropped_span = [ln for ln in _replaced
                     if id(ln) not in _kept_ids]
    for _rx in _collect_retired_ids(
            _dropped_span,
            active_keys={_xref_key(x) for x in ged.by_id}):
        _retire_chunks(_rx)
    person.lines[idx:end] = new_span
    # ids named only in the replaced NAME span stay retired
    # across runs: a rename before add-person must not free
    # @I99@ the old NAME carried for next_id to reissue
    _retire_dropped_ids(ged, _dropped_span)
    person.dirty = True
    msg = f"{who}: rename {old_name} -> {new_name}"
    added = sorted(new_parts - old_parts)
    dropped_parts = sorted(old_parts - new_parts)
    if fill_blank_nsfx:
        msg += " (filled blank NSFX)"
    if added:
        msg += f" (added {', '.join(added)})"
    if dropped_parts:
        msg += f" (dropped {', '.join(dropped_parts)})"
    return [msg]
# ---------- dates, audit, duplicates (ideas from public GEDCOM validators) ----------

def _days_in_month(year, month):
    if month == 2:
        # Before 1753 the Julian rule (leap every 4 years) is given the
        # benefit of the doubt: England and its colonies used it until
        # 1752, so 29 FEB 1700 is not impossible there, even though
        # New France was Gregorian from 1582 and it is impossible
        # there. Leniency only: this under-flags, never invents an
        # impossible date. From 1753 the Gregorian rule applies.
        if year < 1753:
            leap = year % 4 == 0
        else:
            leap = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)
        return 29 if leap else 28
    return DAYS_IN_MONTH[month - 1]


def _period(t):
    """'D MON YYYY' | 'MON YYYY' | 'YYYY' -> (lo, hi, year);
    ('IMPOSSIBLE', t) for a calendar-impossible day; None if unreadable."""
    parts = t.split()
    day = month = None
    try:
        if len(parts) == 3:
            if not (re.fullmatch(r"[0-9]+", parts[0]) and re.fullmatch(r"[0-9]+", parts[2])):
                return None
            day, month, year = int(parts[0]), MONTHS[parts[1].upper()], int(parts[2])
        elif len(parts) == 2:
            if not re.fullmatch(r"[0-9]+", parts[1]):
                return None
            month, year = MONTHS[parts[0].upper()], int(parts[1])
        elif len(parts) == 1:
            if not re.fullmatch(r"[0-9]+", parts[0]):
                return None
            year = int(parts[0])
        else:
            return None
    except (ValueError, KeyError):
        return None
    if not 1 <= year <= 9999:
        return None  # year 0 and five-digit years are unreadable here,
        # matching what check_date_input refuses to write; letting
        # them through would invent absurd audit ages
    if day is not None and not 1 <= day <= _days_in_month(year, month):
        return ("IMPOSSIBLE", t)
    lo = (year, month or 1, day or 1)
    hi = (year, month or 12, day or _days_in_month(year, month or 12))
    return (lo, hi, year)


def _qualified_period(t):
    """A period possibly carrying ABT/EST/CAL: the tolerance widens
    both ends by two years, as a bare ABT date already does."""
    # tab or multi-space separation after a qualifier is the
    # same date: _period splits on any whitespace, and the
    # qualifier check must not demand a single space
    t = " ".join(t.split()).upper()
    for q in ("ABT", "EST", "CAL"):
        if t.startswith(q + " "):
            p = _period(t[len(q) + 1:].strip())
            if p is None or p[0] == "IMPOSSIBLE":
                return p
            return ((max(1, p[2] - 2), 1, 1), (min(9999, p[2] + 2), 12, 31), p[2])
    return _period(t)


def parse_ged_date(s):
    """Parse a GEDCOM date into the interval it can mean: (lo, hi, year)
    with lo/hi as (y, m, d) tuples or None for an open end. Returns
    ('IMPOSSIBLE', s) for a calendar-impossible date and None when the
    string cannot be read (dual dates, free-text phrases). BEF x means
    any time up to x, AFT x any time from x (both deliberately widened
    to include x's own period, so audit errors fire only when they
    hold under every reading; strict exclusion would invent flags at
    boundaries), BET a AND b the span
    between them, ABT/EST/CAL/INT a two-year tolerance around
    the year (INT is GEDCOM's interpreted date, INT <date>
    (<phrase>); the phrase is provenance, not part of the
    interval, and INT inside a range or bound is not GEDCOM
    and stays unreadable).
    A qualifier may sit inside a range or bound (BET ABT 1059 AND
    1086, AFT ABT 1121: 157 such dates on the master, unreadable
    before 2026-12-19, so audit silently skipped their chronology);
    the tolerance widens that end. FROM a TO b is the same span as
    BET, FROM a open-ended, TO b open-started. A shorthand bound
    inherits what it omits from the other bound, mirroring
    gedcom_check: BET 15 AND 20 MAY 1880 is 15-20 MAY 1880, never
    year 15 to 1880 (that misreading made dedupe-event treat the
    range as containing 1850 and audit miss its chronology), and
    BET 15 MAY AND 20 MAY 1880 / BET MAY AND JUN 1880 likewise
    take the stated year."""
    if not s:
        return None
    # any whitespace run separates date tokens, tabs included:
    # "ABT\t1880" and "BET 1880\tAND\t1882" are the same dates
    # their single-space spellings are, as _normalize_date_tokens
    # and dedupe already read them
    t = " ".join(s.split()).upper()
    _int = _split_int_date(s)
    if _int is not None:
        p = _period(_int[0].upper())
        if p is None:
            return None
        if p[0] == "IMPOSSIBLE":
            return ("IMPOSSIBLE", s)
        return ((max(1, p[2] - 2), 1, 1),
                (min(9999, p[2] + 2), 12, 31), p[2])
    if t.startswith("BET ") or t.startswith("FROM "):
        sep = " AND " if t.startswith("BET ") else " TO "
        body = t[4:] if t.startswith("BET ") else t[5:]
        if sep not in body:
            if t.startswith("FROM "):
                pa = _qualified_period(body.strip())
                if pa is None:
                    return pa
                if pa[0] == "IMPOSSIBLE":
                    return ("IMPOSSIBLE", s)
                return (pa[0], None, pa[2])
            return None
        a, b = (p.strip() for p in body.split(sep, 1))
        # shorthand inheritance, before either bound is read: a
        # bare day (1-31) takes the other bound's month and year,
        # a day-month or month alone takes its year. A bare
        # number facing a year-only bound stays a year (BET 15
        # AND 1880 can be year 15), and a shorthand with no year
        # anywhere stays unreadable below.
        def _bound_parts(part):
            qual = ""
            for q in ("ABT ", "EST ", "CAL "):
                if part.startswith(q):
                    qual, part = q, part[len(q):].strip()
                    break
            return qual, part.split()
        def _stated_month_year(part):
            _q, toks = _bound_parts(part)
            if len(toks) == 3 and toks[1] in MONTHS \
                    and re.fullmatch(r"[0-9]+", toks[2]):
                return toks[1], toks[2]
            if len(toks) == 2 and toks[0] in MONTHS \
                    and re.fullmatch(r"[0-9]+", toks[1]):
                return toks[0], toks[1]
            if len(toks) == 1 and re.fullmatch(r"[0-9]+", toks[0]) \
                    and not (len(toks[0]) <= 2
                             and 1 <= int(toks[0]) <= 31):
                # a bare 1-31 facing a shorthand bound is the
                # other shorthand day, not a year to inherit
                # (BET 15 MAY AND 20 states no year at all)
                return None, toks[0]
            return None, None
        def _expand(part, other):
            qual, toks = _bound_parts(part)
            o_month, o_year = _stated_month_year(other)
            if o_year is None:
                return part
            if len(toks) == 1 and re.fullmatch(r"[0-9]{1,2}", toks[0]) \
                    and 1 <= int(toks[0]) <= 31 and o_month:
                return f"{qual}{toks[0]} {o_month} {o_year}"
            if len(toks) == 2 and re.fullmatch(r"[0-9]+", toks[0]) \
                    and toks[1] in MONTHS:
                return f"{qual}{toks[0]} {toks[1]} {o_year}"
            if len(toks) == 1 and toks[0] in MONTHS:
                return f"{qual}{toks[0]} {o_year}"
            return part
        # both expansions read the bounds as written, so an
        # expanded bound never becomes the other's year source
        a, b = _expand(a, b), _expand(b, a)
        pa, pb = _qualified_period(a), _qualified_period(b)
        if (pa and pa[0] == "IMPOSSIBLE") or \
                (pb and pb[0] == "IMPOSSIBLE"):
            return ("IMPOSSIBLE", s)
        if pa is None or pb is None:
            return None
        # nominal bounds, qualifier stripped: ABT widening
        # must not rescue an inverted range (BET ABT 1884 AND
        # 1882 returned a span whose nominal year lay outside
        # it, and check_date_input wrote it as valid)
        def _nominal(part):
            for q in ("ABT ", "EST ", "CAL "):
                if part.startswith(q):
                    part = part[len(q):].strip()
                    break
            return _period(part)
        _na, _nb = _nominal(a), _nominal(b)
        if _na and _nb and len(_na) == 3 and len(_nb) == 3 \
                and _na[0] != "IMPOSSIBLE" \
                and _nb[0] != "IMPOSSIBLE" and _na[0] > _nb[1]:
            return None
        return (pa[0], pb[1], pa[2])
    if t.startswith("TO "):
        p = _qualified_period(t[3:].strip())
        if p is None:
            return p
        if p[0] == "IMPOSSIBLE":
            return ("IMPOSSIBLE", s)
        return (None, p[1], p[2])
    if t.startswith("BEF "):
        p = _qualified_period(t[4:].strip())
        if p is None:
            return p
        if p[0] == "IMPOSSIBLE":
            return ("IMPOSSIBLE", s)
        return (None, p[1], p[2])
    if t.startswith("AFT "):
        p = _qualified_period(t[4:].strip())
        if p is None:
            return p
        if p[0] == "IMPOSSIBLE":
            return ("IMPOSSIBLE", s)
        return (p[0], None, p[2])
    # plain or ABT/EST/CAL-qualified period, one implementation;
    # an impossible value reports the date as written, qualifier
    # and case included, as the range branches already did
    p = _qualified_period(t)
    if p is not None and p[0] == "IMPOSSIBLE":
        return ("IMPOSSIBLE", s)
    return p


def event_date_raw(block, tag):
    """First DATE value under the given level-1 event, raw; None
    if absent. Audit names unreadable values from this."""
    cur = False
    seen_event = False
    for lv, t, v in block.lines:
        if lv == 1:
            if t == tag and seen_event:
                return None
            cur = (t == tag)
            seen_event = seen_event or cur
        elif lv == 2 and cur and t == "DATE":
            return v
    return None


def event_date(block, tag):
    """First DATE under the given level-1 event, parsed; None if absent."""
    raw = event_date_raw(block, tag)
    return parse_ged_date(raw) if raw is not None else None


def _is_impossible(d):
    return isinstance(d, tuple) and bool(d) and d[0] == "IMPOSSIBLE"


def date_lo(d):
    return d[0] if d and len(d) == 3 else None


def date_hi(d):
    return d[1] if d and len(d) == 3 else None


def _anniversary(d):
    """One calendar year after a (y, m, day) tuple; 29 FEB caps to
    28 FEB in a non-leap year instead of inventing 29 FEB."""
    y = d[0] + 1
    return (y, d[1], min(d[2], _days_in_month(y, d[1])))


def _is_date_phrase(raw):
    """A deliberate GEDCOM date phrase: one parenthesised span
    with text inside, the same shape check_date_input writes.
    "()", "((x))" and "(x" are malformed, not phrases."""
    t = (raw or "").strip()
    return t.startswith("(") and t.endswith(")") \
        and t.count("(") == 1 and t.count(")") == 1 \
        and bool(t[1:-1].strip())


def run_audit(ged):
    """Chronology audit. Returns (errors, warnings): impossible things,
    then unusual-but-possible things. Dates are compared as intervals,
    so an error is flagged only when it holds under every reading of
    the dates involved. Advisory only; `check` is the gate."""
    _ed_cache = {}
    _date_cache = {}
    def _scan_date(v):
        # every DATE line in the file is scanned now, CHAN
        # included; values repeat heavily (70k CHAN dates on
        # the master), so parse each distinct value once
        if v not in _date_cache:
            _date_cache[v] = parse_ged_date(v)
        return _date_cache[v]
    def ed(block, tag):
        key = (id(block), tag)
        if key not in _ed_cache:
            _ed_cache[key] = event_date(block, tag)
        return _ed_cache[key]
    errors, warnings = [], []
    people = {b.xref: b for b in ged.blocks if b.type == "INDI" and b.xref}
    # FAM records carry _UID too (marry mints one); a duplicate
    # across families, or family against person, is the same
    # shared-identity warning. One map for both tags, not rebuilt
    # per tag on a 72k master
    indi_fam = {b.xref: b for b in ged.blocks
                if b.type in ("INDI", "FAM") and b.xref}
    for tag in ("_UID", "_FSFTID"):
        seen = {}
        counts = {}
        for x, b in indi_fam.items():
            for v in b.get1(tag):
                # blank ids are absence, not a shared identity: two
                # blank _FSFTID lines are not duplicates of each
                # other. Spacing is exporter noise either way.
                if not v.strip():
                    continue
                # _UID values are hex identifiers; case is
                # exporter noise, as it is for _FSFTID
                key = v.strip().upper()
                counts[key] = counts.get(key, 0) + 1
                if key in seen:
                    warnings.append(
                        f"{x}: duplicate {tag} {v} "
                        + (f"repeated on {x}" if seen[key] == x
                           else f"also on {seen[key]}")
                        + f" (occurrence {counts[key]})")
                seen.setdefault(key, x)
    for b in ged.blocks:
        if b.type == "FAM":
            for tag in ("HUSB", "WIFE"):
                # an empty spouse line is absence, as run_check
                # reads it, not a second distinct spouse
                if len({ged.resolve(x).lower()
                        for x in b.get1(tag) if x.strip()}) > 1:
                    warnings.append(f"{b.xref or b.type}: multiple {tag} entries")
        # Duplicate DATE/PLAC under one event, and repeated event
        # blocks, are ambiguous: every reader in the toolkit takes
        # the first, and set-fact refuses to edit such an event.
        # Warning, not a health-gate problem: the master scan on
        # 2026-12-19 found five duplicate PLAC lines and one
        # repeated BURI, so a gate would refuse the master itself.
        event_counts = Counter()
        cur_event, sub_counts = None, Counter()

        def flush_event(block, event_name, counts):
            if event_name is None:
                return
            # the dedupe hint only where dedupe-event actually
            # runs: person events on INDI, MARR/DIV on FAM. A
            # duplicate DATE under ENGA warned with that hint
            # sent the operator to a chapter that refuses it
            _hint = ("; dedupe-event can repair a bare or weaker "
                     "first line"
                     if ((event_name in PERSON_EVENT_TAGS
                          and block.type == "INDI")
                         or (event_name in ("MARR", "DIV")
                             and block.type == "FAM"))
                     else "")
            for sub in ("DATE", "PLAC"):
                if counts[sub] > 1:
                    warnings.append(
                        f"{block.xref or block.type}: duplicate {sub} "
                        f"lines under {event_name} ({counts[sub]}); "
                        "the first wins in audit and reports"
                        + _hint)
        for lv, t, v in b.lines:
            if lv == 1:
                flush_event(b, cur_event, sub_counts)
                # INDI/FAM only: a SOUR or HEAD record carrying a
                # stray event tag is not a person/family event,
                # and its warning would not normalize in
                # _flag_key or attribute to a family
                cur_event = t if b.type in ("INDI", "FAM") and \
                    t in EVENT_TAGS | FAMILY_EVENT_TAGS | {"ADOP"} else None
                sub_counts = Counter()
                if cur_event:
                    event_counts[cur_event] += 1
            elif lv == 2 and cur_event and t in ("DATE", "PLAC"):
                sub_counts[t] += 1
        flush_event(b, cur_event, sub_counts)
        for tag, n in sorted(event_counts.items()):
            # CENS repeats by nature, on a family as on a
            # person (where it is not counted at all); two
            # family census blocks are two censuses, not a
            # duplicate event. ADOP likewise: its dates are
            # assessed above, duplicate DATE/PLAC under one
            # block warn like CENS, repeated blocks do not
            if n > 1 and tag not in ("CENS", "ADOP"):
                _hint = ("; dedupe-event can remove a repeated "
                         "block already contained in the first"
                         if ((tag in PERSON_EVENT_TAGS
                              and b.type == "INDI")
                             or (tag in ("MARR", "DIV")
                                 and b.type == "FAM"))
                         else "")
                warnings.append(
                    f"{b.xref or b.type}: multiple {tag} events "
                    f"({n}); the first wins in audit" + _hint)

    def nm(x):
        b = people.get(ged.resolve(x))
        if not b:
            return x
        return next((n for n in b.get1("NAME") if n.strip()), x)

    _today = tuple(datetime.now().timetuple()[:3])
    for x, b in people.items():
        birth, death = ed(b, "BIRT"), ed(b, "DEAT")
        buri, chr_ = ed(b, "BURI"), ed(b, "CHR")
        # every person event block's first DATE, not only the
        # first block of each tag, as on the FAM side below:
        # an undated first BIRT followed by a second BIRT
        # carrying 30 FEB emitted nothing, because
        # event_date_raw stops at the repeated header.
        # Chronology below still reads the first block only
        _cur_tag = None
        for _lv, _t, _v in b.lines:
            if _lv == 1:
                # every level-1 block's DATE lines are assessed,
                # not only the chronology events: an impossible
                # BAPM/RESI/OCCU/EVEN/IMMI date was silently
                # ignored while gedcom_check flagged it
                _cur_tag = _t
            elif _lv == 2 and _cur_tag and _t == "DATE":
                # every DATE line, not only the first per block:
                # a second DATE 30 FEB hid behind a valid first
                d = _scan_date(_v)
                if _is_impossible(d):
                    errors.append(
                        f"{x} {nm(x)}: impossible {_cur_tag} "
                        f"date '{d[1]}'")
                elif d is None and _v.strip() \
                        and not _is_date_phrase(_v):
                    # a parenthetical phrase is a deliberate
                    # GEDCOM date phrase, not a failed parse;
                    # anything else non-empty that does not
                    # parse was never assessed by the
                    # chronology checks below, and silence
                    # read as a clean bill
                    warnings.append(
                        f"{x} {nm(x)}: unreadable {_cur_tag} "
                        f"date '{_v.strip()}'; chronology not "
                        "assessed")
        blo, dhi = date_lo(birth), date_hi(death)
        if blo and dhi and dhi < blo:
            errors.append(f"{x} {nm(x)}: death before birth")
        chi = date_hi(chr_)
        if blo and chi and chi < blo:
            errors.append(f"{x} {nm(x)}: baptism before birth")
        dlo, bhi = date_lo(death), date_hi(buri)
        if dlo and bhi and bhi < dlo:
            errors.append(f"{x} {nm(x)}: burial before death")
        clo2, dhi2 = date_lo(chr_), date_hi(death)
        if clo2 and dhi2 and clo2 > dhi2:
            errors.append(f"{x} {nm(x)}: baptism after death")
        if blo and bhi and bhi < blo:
            errors.append(f"{x} {nm(x)}: burial before birth")
        for _tag, _d in (("BIRT", birth), ("CHR", chr_),
                         ("DEAT", death), ("BURI", buri)):
            _lo = date_lo(_d)
            if _lo and _lo > _today:
                warnings.append(
                    f"{x} {nm(x)}: {_tag} date in the future")
        if date_lo(death) and date_hi(birth):
            min_age = date_lo(death)[0] - date_hi(birth)[0] - (date_lo(death)[1:] < date_hi(birth)[1:])
            if min_age > 110:
                warnings.append(f"{x} {nm(x)}: lived at least about "
                                f"{min_age} years (over 110)")

    for fam in (b for b in ged.blocks if b.type == "FAM"):
        fam_label = fam.xref or fam.type
        # duplicate link lines are a check-gate problem, but
        # audit runs ungated: one spouse or child named twice
        # must not multiply every finding about them
        husbs = list(dict.fromkeys(ged.resolve(x)
                                   for x in fam.get1("HUSB") if x.strip()))
        wifes = list(dict.fromkeys(ged.resolve(x)
                                   for x in fam.get1("WIFE") if x.strip()))
        marr, div = ed(fam, "MARR"), ed(fam, "DIV")
        # every family event block's first DATE, not only the
        # first block of each tag: an impossible date on a
        # second MARR or CENS block was silently skipped while
        # the multiple-events warning pointed at the first.
        # Chronology above still reads the first block only
        _cur_tag = None
        for _lv, _t, _v in fam.lines:
            if _lv == 1:
                _cur_tag = _t
            elif _lv == 2 and _cur_tag and _t == "DATE":
                # every DATE line, not only the first per block:
                # a second DATE 30 FEB hid behind a valid first
                d = _scan_date(_v)
                if _is_impossible(d):
                    errors.append(
                        f"{fam_label}: impossible {_cur_tag} "
                        f"date '{d[1]}'")
                elif d is None and _v.strip() \
                        and not _is_date_phrase(_v):
                    warnings.append(
                        f"{fam_label}: unreadable {_cur_tag} "
                        f"date '{_v.strip()}'; chronology not "
                        "assessed")
        mlo = date_lo(marr)
        mhi = date_hi(marr)
        div_lo, div_hi = date_lo(div), date_hi(div)
        if div_hi and mlo and div_hi < mlo:
            errors.append(f"{fam_label}: divorce before marriage")
        for sp in dict.fromkeys(husbs + wifes):
            pb = people.get(sp)
            if pb is None:
                continue
            death_hi = date_hi(ed(pb, "DEAT"))
            blo = date_lo(ed(pb, "BIRT"))
            if blo and mhi and mhi < blo:
                errors.append(f"{fam_label}: marriage before birth of {sp} {nm(sp)}")
            if death_hi and mlo and mlo > death_hi:
                errors.append(f"{fam_label}: marriage after death of {sp} {nm(sp)}")
            if div_hi and blo and div_hi < blo:
                errors.append(f"{fam_label}: divorce before birth of {sp} {nm(sp)}")
            if death_hi and div_lo and div_lo > death_hi:
                errors.append(f"{fam_label}: divorce after death of {sp} {nm(sp)}")
        for ch in dict.fromkeys(ged.resolve(x)
                                for x in fam.get1("CHIL") if x.strip()):
            cb = people.get(ch)
            if cb is None:
                continue
            cbirth = ed(cb, "BIRT")
            clo, chi2 = date_lo(cbirth), date_hi(cbirth)
            if not clo and not chi2:
                continue
            # parent role follows the recorded sex when it is
            # unambiguous, not the slot: a same-sex couple seats
            # one partner in the other slot, and calling a man
            # in the WIFE slot "mother" with the 55 threshold
            # (and the mother's-death rule) invents findings.
            # Unknown, U or conflicting sex keeps the slot role,
            # the only reading the file offers there
            def _role(xref, slot_role):
                _pb = people.get(ged.resolve(xref))
                _sx = _sex_set(_pb) if _pb is not None else set()
                if _sx == {"M"}:
                    return "father", 80
                if _sx == {"F"}:
                    return "mother", 55
                return slot_role, 55 if slot_role == "mother" else 80
            _parents = {}
            for _slot, _xs, _slot_role in (
                    ("WIFE", wifes, "mother"),
                    ("HUSB", husbs, "father")):
                for _x in _xs:
                    _entry = _parents.setdefault(
                        _x, [*_role(_x, _slot_role), set()])
                    _entry[2].add(_slot)
            for parent, (role, max_age, _slots) in _parents.items():
                pb = people.get(parent)
                if pb is None:
                    continue
                # adopted/foster seating exempts that parent
                # slot from parent-age and parent-death checks,
                # as gedcom_check.is_nonbio does; a partial
                # adoption (ADOP HUSB, _FREL) leaves the other
                # parent checked. There is no sibling-spacing
                # check in this audit to exempt.
                if all(_is_nonbio_child(cb, fam, _slot)
                       for _slot in _slots):
                    continue
                pbirth = ed(pb, "BIRT")
                plo = date_lo(pbirth)
                pdhi = date_hi(ed(pb, "DEAT"))
                if plo and chi2 and chi2 < plo:
                    errors.append(f"{ch} {nm(ch)}: born before {role} {parent} {nm(parent)}")
                else:
                    # age warnings fire only when every reading of the
                    # two intervals puts the parent's age out of bounds
                    phi = date_hi(pbirth)
                    if clo and phi:
                        youngest = clo[0] - phi[0] - (clo[1:] < phi[1:])
                        if youngest > max_age:
                            warnings.append(f"{ch} {nm(ch)}: {role} {parent} {nm(parent)} "
                                            f"was at least about {youngest} at the birth")
                    if chi2 and plo:
                        oldest = chi2[0] - plo[0] - (chi2[1:] < plo[1:])
                        if oldest < 14:
                            warnings.append(f"{ch} {nm(ch)}: {role} {parent} {nm(parent)} "
                                            f"was at most about {oldest} at the birth")
                if pdhi and clo:
                    if role == "mother":
                        if clo > pdhi:
                            errors.append(f"{ch} {nm(ch)}: born after mother's death ({parent} {nm(parent)})")
                    elif clo > _anniversary(pdhi):
                        errors.append(f"{ch} {nm(ch)}: born over a year after father's death ({parent} {nm(parent)})")

    isolated = [x for x, b in people.items()
                if not b.get1("FAMC") and not b.get1("FAMS")]
    if isolated:
        warnings.append(f"{len(isolated)} person(s) with no family links at all: "
                        + ", ".join(isolated[:10])
                        + ("..." if len(isolated) > 10 else ""))
    return errors, warnings


def _event_dates(block, tag):
    """Every DATE value under every level-1 event of this tag."""
    out, cur = [], False
    for lv, t, v in block.lines:
        if lv == 1:
            cur = (t == tag)
        elif lv == 2 and cur and t == "DATE":
            out.append(v)
    return out


def find_dupes(ged):
    """Possible duplicates: same normalized name and same nominal
    birth year. Candidates for human review only; nothing is ever
    merged.

    Date basis, best first: exact BIRT, exact CHR (baptism year
    standing in for a missing birth year, the parish-register
    case), approximate BIRT (ABT/EST/CAL/INT), approximate CHR.
    This scans every BIRT/CHR block and DATE, deliberately
    unlike the first-event-wins readers elsewhere (audit,
    reports, find): duplicate discovery wants the strongest
    year a record carries anywhere, and a candidate group is
    a review prompt, never a fact.
    Bounded dates (BEF/AFT/BET/FROM/TO) are excluded: their nominal year
    is a bound, not a birth year, and grouping on it misleads.
    A group whose basis is approximate or baptism-based for any
    member is keyed with a marked year string, for example
    (name, "1850 (approx./baptism)"), so it never reads as an
    exact-year group; exact BIRT groups keep the plain integer
    year key they always had."""
    def basis(block):
        best = None
        for tag in ("BIRT", "CHR"):
            for raw in _event_dates(block, tag):
                d = parse_ged_date(raw)
                if not d or len(d) != 3:
                    continue
                qual = raw.strip().upper().split(None, 1)[0]
                if qual in ("BEF", "AFT", "BET", "FROM", "TO"):
                    continue
                approx = qual in ("ABT", "EST", "CAL", "INT")
                rank = (0 if tag == "BIRT" and not approx else
                        1 if tag == "CHR" and not approx else
                        2 if tag == "BIRT" else 3)
                cand = (rank, d[2], approx or tag == "CHR")
                if best is None or cand[0] < best[0][0]:
                    best = [cand]
                elif cand[0] == best[0][0] and cand not in best:
                    # competing years at the best rank: keeping
                    # only the first made discovery depend on
                    # event order, so the record groups under
                    # each competing year for review
                    best.append(cand)
        return best

    groups = defaultdict(list)
    marked_ids = defaultdict(set)
    for b in ged.blocks:
        if b.type != "INDI" or not b.xref:
            continue
        found_list = basis(b)
        if not found_list:
            continue
        # every NAME line, not only the first: a duplicate recorded
        # under an alternate name is still a duplicate candidate
        names = {_norm_name(n) for n in b.get1("NAME")}
        for name in sorted(names):
            if name:
                for found in found_list:
                    key = (name, found[1])
                    if b.xref not in groups[key]:
                        groups[key].append(b.xref)
                    if found[2]:
                        marked_ids[key].add(b.xref)
    out = {}
    seen_groups = set()
    for (name, year), ids in groups.items():
        if len(ids) <= 1:
            continue
        marked = marked_ids.get((name, year), set())
        exact = [x for x in ids if x not in marked]
        # An exact pair keeps its plain-year group even when a
        # baptism/approx member shares the year: folding all
        # three into the marked label made the exact pair
        # disappear as an exact group. The marked member still
        # groups with everyone under the marked label, so no
        # candidate pair is lost either way.
        variants = []
        if len(exact) > 1:
            variants.append((year, exact))
        if marked:
            variants.append((f"{year} (approx./baptism)", ids))
        for label, members in variants:
            # The same people sharing two NAME lines form the same
            # group twice; report the pair once, under one name.
            group_key = (label, tuple(sorted(members)))
            if group_key in seen_groups:
                continue
            seen_groups.add(group_key)
            out[(name, label)] = members
    return out


# ---------- read-only chapters ----------

def cmd_info(ged, _a):
    indi, fam = ged.counts()
    print(f"{os.path.basename(ged.path)}: {indi} people, {fam} families, "
          f"{len(ged.blocks)} records total")
    return 0


def _case_xref_warnings(ged):
    """Non-gating warnings for xref case variants: a record id
    or pointer whose case differs from the defined xref (or
    from uppercase). Resolution here is case-insensitive, so
    these resolve, but other readers may not follow. Master
    scan 2026-12-23 (read-only): zero variant definitions and
    zero case-mismatched pointers, so this warns nothing there
    and never makes a healthy file unhealthy."""
    out = []
    for b in ged.blocks:
        if b.xref and b.xref != b.xref.upper():
            out.append(f"{b.xref}: record id is not uppercase "
                       f"({b.xref.upper()}); case-sensitive "
                       "readers may not resolve pointers to it")
        parent_tag = None
        for lv, t, v in b.lines:
            _pt = parent_tag if lv > 1 else None
            if lv == 1:
                parent_tag = t
            if lv >= 1 and _is_pointer_line(b, lv, t, v, _pt) \
                    and XREF_VALUE_RE.fullmatch(v.strip()):
                tgt = ged.by_id.get(ged.resolve(v.strip()))
                if tgt is not None and tgt.xref \
                        and v.strip() != tgt.xref:
                    out.append(
                        f"{b.xref or b.type}: {t} {v.strip()} "
                        f"differs only by case from {tgt.xref}")
    return sorted(set(out))


def cmd_check(ged, _a):
    problems = run_check(ged)
    for w in _case_xref_warnings(ged):
        print(_terminal_safe(f"  WARNING: {w}"))
    if problems:
        print(f"UNHEALTHY: {len(problems)} problem(s)")
        for p in problems[:50]:
            print(_terminal_safe(f"  - {p}"))
        if len(problems) > 50:
            print(f"  ... and {len(problems) - 50} more")
        return 1
    indi, fam = ged.counts()
    print(f"Healthy: {indi} people, {fam} families, every link resolves both ways.")
    return 0


def _check_limit(a, default=50):
    """--limit guard for direct callers too, not only main():
    a zero or negative limit slices lists into nonsense, and a
    missing one (a direct caller who never set it) would crash
    the count comparison, so it takes the chapter's CLI default."""
    limit = getattr(a, "limit", None)
    if limit is None:
        return default
    if not isinstance(limit, int) or isinstance(limit, bool) \
            or limit <= 0:
        raise ToolkitError("REFUSED: --limit must be positive.")
    return limit


def cmd_find(ged, a):
    # locals only: a direct caller's namespace is theirs, as in
    # the mutating chapters
    limit = _check_limit(a, default=20)
    # refusals raise, like every other chapter: main() prints
    # the same text and returns 1, and a direct caller gets the
    # refusal instead of a printed line it cannot see
    raw_id = getattr(a, "id", None)
    # normalize_id refuses empty and non-text ids by name
    find_id = normalize_id(raw_id) if raw_id is not None else None
    name = getattr(a, "name", None)
    if name is not None and not isinstance(name, str):
        raise ToolkitError(
            f"REFUSED: --name {name!r} is not text.")
    if not name and not find_id:
        raise ToolkitError(
            "REFUSED: find needs --name or --id; without one it "
            "would dump the whole file.")
    if name is not None and not _norm_name(name):
        raise ToolkitError(
            f"REFUSED: --name {name!r} has no searchable text "
            "(slashes and spaces alone match everyone).")
    hits = []
    _norm_query = _norm_name(name) if name else None
    want_id = ged.resolve(find_id) if find_id else None
    for b in ged.blocks:
        if b.type != "INDI":
            continue
        if want_id and b.xref != want_id:
            continue
        names = b.get1("NAME")
        if name and not any(_norm_query in _norm_name(n) for n in names):
            continue
        hits.append(b)
    for b in hits[:limit]:
        display_name = person_name(b)
        sex = next((x.strip() for x in b.get1("SEX") if x.strip()), "?")
        fsid = fsid_of(b)
        # first event block wins, as in audit and reports: a
        # second BIRT block's date must not stand in for an
        # undated first BIRT
        ev = []
        _seen_ev = set()
        for lv, t, _v in b.lines:
            if lv == 1 and t in EVENT_TAGS and t not in _seen_ev:
                _seen_ev.add(t)
                _d = event_date_raw(b, t)
                if _d:
                    ev.append(f"{t} {_d}")
        print(_terminal_safe(
            f"{b.xref}  {display_name}  ({sex})"
            + (f"  FS:{fsid}" if fsid else "")
            + ("  " + "; ".join(ev) if ev else "")))
    print(f"{len(hits)} match(es)" + (f", showing {limit}" if len(hits) > limit else ""))
    return 0


def cmd_backup(path, a):
    try:
        dest, excess = make_backup(os.path.realpath(path), a.label)
    except FileNotFoundError:
        raise ToolkitError(f"No such file: {path}")
    except OSError as e:
        raise ToolkitError(f"Error while working on {path}: {e}")
    print(f"Backup made: {dest}")
    if excess:
        print(f"Beyond the newest {BACKUP_CAP} kept; oldest first, for the caller to trash:")
        for p in excess:
            print(f"  {p}")
    return 0


def cmd_audit(ged, a):
    limit = _check_limit(a)
    errors, warnings = run_audit(ged)
    print(f"Audit: {len(errors)} impossible thing(s), {len(warnings)} warning(s).")
    for e in errors[:limit]:
        print(_terminal_safe(f"  ERROR   {e}"))
    for w in warnings[:limit]:
        print(_terminal_safe(f"  warning {w}"))
    if len(errors) > limit or len(warnings) > limit:
        print(f"  (list capped at {limit} each; raise --limit to see more)")
    # advisory by default; --strict lets automation gate on the
    # impossible things (errors) without warnings failing the run
    return 1 if getattr(a, "strict", False) and errors else 0


def cmd_dupes(ged, a):
    limit = _check_limit(a)
    groups = find_dupes(ged)
    print(f"{len(groups)} possible-duplicate group(s) "
          f"(same name and birth year, baptism or approximate year "
          f"where marked; review only, never auto-merged):")
    def _year_key(year):
        m = re.match(r"\d+", str(year))
        return (int(m.group(0)) if m else 0, str(year))
    ordered = sorted(
        groups.items(),
        key=lambda kv: (kv[0][0], _year_key(kv[0][1])))
    for (name, year), ids in ordered[:limit]:
        print(_terminal_safe(f"  {name}, b. {year}: {', '.join(ids)}"))
    if len(ordered) > limit:
        print(f"  (list capped at {limit}; raise --limit to "
              "see more)")
    return 0


# ---------- report chapters (read-only) ----------
# Drafted and rehearsed in drafts/ first, per the toolkit rule;
# merged here at the owner's word (2026-12-01) after the draft exam
# and two outside code reviews passed. Strictly read-only: they
# open the file, print a report, and write nothing.

FAMILY_NON_FACTS = {"HUSB", "WIFE", "CHIL", "CHAN", "REFN",
                    "RIN"} | set(NON_FAMILY_POINTER_TYPES)
NO_FAMILY = "(no family)"


# ---------- small helpers over the toolkit's Block model ----------

def person_name(block):
    if not block:
        return "?"
    return next((n for n in block.get1("NAME") if n.strip()), "?")


def fsid_of(block):
    """First non-blank _FSFTID on the record. A blank first entry
    with a real id after it still counts as mirrored; trusting
    entry one alone undercounted mirror-queue coverage."""
    if not block:
        return ""
    for v in block.get1("_FSFTID"):
        if v.strip():
            return v.strip()
    return ""


def id_num(xref):
    m = re.search(r"([0-9]+)", xref or "")
    return int(m.group(1)) if m else 0


def _level1_facts(block, include):
    """[[tag, value, date, place, has_detail], ...] for each
    level-1 line whose tag include(tag) accepts, in file order.
    Date and place are the first level-2 DATE and PLAC under the
    line ('' when absent): duplicate DATE/PLAC lines keep the
    first, matching event_date, so audit and report never
    disagree about which value a fact carries. One walk for
    block_events and the family report, so the two cannot drift
    on first-wins or detail detection."""
    out = []
    cur = None
    seen = None
    for lv, t, v in block.lines:
        if lv == 1:
            cur = None
            if include(t):
                cur = [t, v, "", "", False]
                seen = set()
                out.append(cur)
        elif lv == 2 and cur is not None:
            cur[4] = True
            if t in ("DATE", "PLAC") and t not in seen:
                seen.add(t)
                cur[2 if t == "DATE" else 3] = v
    return out


def block_events(block, tags):
    """[(tag, date, place)] for each level-1 event in `tags`, in file
    order; date/place are '' when the sub-line is absent. An event
    whose own line carries a value (the "Y" in "1 DEAT Y"), or that
    carries any detail lines at all (a CAUS with no date, say),
    counts even with no DATE or PLAC under it: it renders as the
    bare tag, a death with no date, instead of vanishing from the
    report."""
    # a bare "1 DEAT N" says the event did not happen; rendering
    # it as an undated death made a living person look deceased.
    # An N carrying a date, place or detail is contradictory
    # data and still shows, so the conflict stays visible
    return [(tag, d, pl) for tag, val, d, pl, has_detail
            in _level1_facts(block, lambda t: t in tags)
            if d or pl or has_detail
            or (val and val.strip().upper() != "N")]


def fmt_event(tag, date, place):
    s = tag + (f" {date}" if date else "")
    return s + (f" ({place})" if place else "")


def _note_record_text(block):
    """Text of a NOTE record: the value on its level-0 line plus its
    level-1 CONT (new line) and CONC (run-on) continuations, folded
    the same way block_notes folds an inline note. A CONC one level
    deeper than its CONT (the imported wrapped-paragraph shape,
    "1 CONT Beta" / "2 CONC gamma") folds too; reading only the
    same level truncates the paragraph at Beta."""
    parts = None
    active = False
    nested_conc = False
    for lv, t, v in block.lines:
        if lv == 0:
            parts = [v]
            active = True
            nested_conc = False
        elif active and t == "CONT" and lv == 1:
            parts.append("\n" + v)
            nested_conc = True
        elif active and t == "CONC" and (
                lv == 1 or (lv == 2 and nested_conc)):
            # consecutive nested CONC lines all fold: the first
            # does not end the sequence the CONT opened
            parts.append(v)
            nested_conc = lv == 2
        elif lv >= 1:
            # a SOUR citation (or any other subrecord) ends the
            # continuation sequence: its own CONT/CONC lines are
            # citation text, not note text
            active = False
            nested_conc = False
    return "".join(parts or [])


def _block_notes_entries(ged, block):
    """NOTE texts of a block: level-1 notes and level-2 notes under
    an event or other level-1 line (a birth or marriage note is a
    fact about the event, and family-report omitting it hid it),
    with CONT (new line) and CONC (run-on) continuations folded
    back together, including a CONC one level deeper than its
    CONT. A NOTE whose value is a pointer (@N...@) resolves to
    that NOTE record's text; a pointer at a record that is not
    there is labelled as missing rather than printed as a bare
    xref. An event note is labelled with its event so the report
    says which fact it belongs to."""
    notes, cur, cur_lv = [], None, None
    # (text, is_level2) per note: merge's duplicate check may
    # strip the "(BIRT note)" label only from a note that
    # really carried one, never from a level-1 note whose text
    # happens to open "(foo note)"
    labelled = []
    parent_tag = None
    nested_conc = False
    for lv, t, v in block.lines:
        if lv == 1:
            parent_tag = t
        if t == "NOTE" and lv in (1, 2):
            label = f"({parent_tag} note) " if lv == 2 else ""
            pointer = (v or "").strip()
            if XREF_VALUE_RE.fullmatch(pointer):
                target = ged.by_id.get(ged.resolve(pointer)) \
                    if ged is not None else None
                if target is None:
                    notes.append(
                        [f"{label}{pointer} (note record missing)"])
                    labelled.append(lv == 2)
                elif target.type != "NOTE":
                    notes.append(
                        [f"{label}{pointer} (not a note record)"])
                    labelled.append(lv == 2)
                else:
                    text = _note_record_text(target)
                    # an empty NOTE record under an event is no
                    # note at all, not a blank labelled line
                    if text or not label:
                        notes.append([label + text])
                        labelled.append(lv == 2)
                cur, cur_lv = None, None
            else:
                cur = [label + v]
                notes.append(cur)
                labelled.append(lv == 2)
                cur_lv = lv
                nested_conc = False
        elif cur is not None and t == "CONT" and lv == cur_lv + 1:
            cur.append("\n" + v)
            nested_conc = True
        elif cur is not None and t == "CONC" and (
                lv == cur_lv + 1
                or (lv == cur_lv + 2 and nested_conc)):
            cur.append(v)
            nested_conc = lv == cur_lv + 2
        elif cur is not None and lv > cur_lv:
            # a nested subrecord (a SOUR citation under the note)
            # ends the continuation sequence; its CONT/CONC lines
            # are citation text and must not glue onto the note
            cur, cur_lv = None, None
            nested_conc = False
        elif cur is not None and lv <= cur_lv:
            # a sibling line (DATE, PLAC, SOUR under the same
            # event) ends a level-2 note too, or the sibling's
            # own CONT/CONC glues onto the note text
            cur, cur_lv = None, None
            nested_conc = False
    # an empty note (inline, pointer-resolved, or label only)
    # is no note at all; callers should not each filter it out
    return [(joined, is2) for joined, is2 in
            zip(("".join(parts) for parts in notes), labelled)
            if joined.strip()
            and (not is2 or not re.fullmatch(
                r"\([^)]+ note\)\s*", joined))]


def block_notes(ged, block):
    return [text for text, _is2 in _block_notes_entries(ged, block)]


def family_members(fam):
    """([husband xrefs], [wife xrefs], [child xrefs]) in file order.
    run_check refuses two distinct HUSB or WIFE lines, but report
    chapters read files that may not have passed the gate, so
    callers get every spouse rather than silently dropping extras."""
    return fam.get1("HUSB"), fam.get1("WIFE"), fam.get1("CHIL")


def family_label(ged, fam):
    husbs, wifes, _ = family_members(fam)
    sides = []
    for xs in (husbs, wifes):
        names = [person_name(ged.by_id.get(ged.resolve(x))) for x in xs]
        sides.append(" / ".join(names) if names else "(none)")
    return f"{fam.xref}  {sides[0]} + {sides[1]}"


def normalize_id(s):
    """Accept an id with both @ signs, either one, or neither:
    "@I1@", "@I1", "I1@" and "I1" all mean @I1@. The two signs are
    stripped independently before the pair is put back."""
    if not isinstance(s, str):
        raise ToolkitError(f"REFUSED: record id {s!r} is not text.")
    s = s.strip()
    if s.startswith("@"):
        s = s[1:]
    if s.endswith("@"):
        s = s[:-1]
    if not s:
        raise ToolkitError("REFUSED: empty record id.")
    if "@" in s or any(c.isspace() or _is_control_char(c)
                       for c in s):
        raise ToolkitError(
            f"REFUSED: record id {s!r} carries an @, whitespace "
            "or a control character inside it; that is not one "
            "record id.")
    return f"@{s}@"


# ---------- chapter: mirror-queue ----------

def mirror_stats(ged):
    people = [b for b in ged.blocks if b.type == "INDI"]
    with_fsid = [b for b in people if fsid_of(b)]
    partial, full, none_m, empty = [], 0, 0, 0
    for fam in (b for b in ged.blocks if b.type == "FAM"):
        husbs, wifes, chil = family_members(fam)
        # canonicalize before deduping: @I1@ and @i1@ are one
        # member, and counting both inflates the family total
        members = [ged.resolve(x) for x in husbs + wifes + chil if x.strip()]
        members = list(dict.fromkeys(members))
        if not members:
            empty += 1
            continue
        missing = [x for x in members
                   if (ged.by_id.get(x) is None
                       or ged.by_id[x].type != "INDI"
                       or not fsid_of(ged.by_id[x]))]
        if not missing:
            full += 1
        elif len(missing) == len(members):
            none_m += 1
        else:
            partial.append((fam, members, missing))
    partial.sort(key=lambda t: (-len(t[2]), -len(t[1]), id_num(t[0].xref)))
    return people, with_fsid, partial, full, none_m, empty


def cmd_mirror_queue(ged, a):
    limit = _check_limit(a)
    people, with_fsid, partial, full, none_m, empty = mirror_stats(ged)
    total = len(people)
    pct = f"{100.0 * len(with_fsid) / total:.1f}" if total else "0.0"
    print(f"Mirror coverage: {len(with_fsid)} of {total} people carry a "
          f"_FSFTID ({pct}%); {total - len(with_fsid)} do not.")
    print(f"Families: {full} fully mirrored, {len(partial)} partially "
          f"mirrored, {none_m} with no member mirrored"
          + (f", {empty} with no members at all." if empty else "."))
    print()
    print(f"Partially mirrored families ({len(partial)}), most missing first:")
    for fam, members, missing in partial[:limit]:
        miss = ", ".join(f"{x} {person_name(ged.by_id.get(ged.resolve(x)))}"
                         for x in missing)
        print(_terminal_safe(
            f"  {family_label(ged, fam)}: "
            f"{len(members) - len(missing)}"
            f" of {len(members)} mirrored; missing: {miss}"))
    if len(partial) > limit:
        print(f"  (list capped at {limit}; raise --limit to see more)")
    return 0


# ---------- chapter: audit-groups ----------

_TYPE_PATTERNS = [
    # anchored to the finding's own shape, not searched loose in
    # the whole message: a NAME carrying an audit phrase ("death
    # before birth /X/") must not steal the bucket from the
    # finding after the colon, and a parent name in the finding
    # must not either, so phrases that end the message anchor at
    # the end and phrases naming a person require the xref
    (re.compile(r"^\d+ person\(s\) with no family links at all"), "no family links at all"),
    (re.compile(r"^: impossible (\w+) date '"), "impossible {1} date"),
    (re.compile(r"^: unreadable (\w+) date '"), "unreadable {1} date"),
    (re.compile(r"^: death before birth$"), "death before birth"),
    (re.compile(r"^: baptism before birth$"), "baptism before birth"),
    (re.compile(r"^: burial before death$"), "burial before death"),
    (re.compile(r"^: baptism after death$"), "baptism after death"),
    (re.compile(r"^: burial before birth$"), "burial before birth"),
    (re.compile(r"^: (\w+) date in the future$"),
     "{1} date in the future"),
    (re.compile(r"^: marriage after death of @[^@\s]+@"), "marriage after a spouse's death"),
    (re.compile(r"^: divorce before marriage$"), "divorce before marriage"),
    (re.compile(r"^: divorce after death of @[^@\s]+@"), "divorce after a spouse's death"),
    (re.compile(r"^: divorce before birth of @[^@\s]+@"), "divorce before a spouse's birth"),
    (re.compile(r"^: marriage before birth of @[^@\s]+@"), "marriage before a spouse's birth"),
    (re.compile(r"^: born before mother @[^@\s]+@"), "born before mother"),
    (re.compile(r"^: born before father @[^@\s]+@"), "born before father"),
    (re.compile(r"^: born after mother's death(?: \(@|$)"), "born after mother's death"),
    (re.compile(r"^: born over a year after father's death(?: \(@|$)"),
     "born over a year after father's death"),
    (re.compile(r"^: lived at least about \d+ years \(over 110\)$"), "lived over 110 years"),
    (re.compile(r"^: (?:mother|father) @[^@\s]+@(?: .*)? was at least about \d+ at the birth$"), "parent too old at child's birth"),
    (re.compile(r"^: (?:mother|father) @[^@\s]+@(?: .*)? was at most about \d+ at the birth$"), "parent too young at child's birth"),
    (re.compile(r"^: duplicate (_UID|_FSFTID) "), "duplicate {1}"),
    (re.compile(r"^: multiple (HUSB|WIFE) entries$"), "multiple {1} entries"),
    (re.compile(r"^: duplicate (DATE|PLAC) lines under"), "duplicate {1} lines"),
    (re.compile(r"^: multiple (\w+) events"),
     "multiple {1} events"),
]


def _audit_tail(message):
    """The finding after the subject name: the last colon before
    a known finding shape. A name carrying an audit phrase or an
    xref token must not steal the bucket or the family."""
    tail = _audit_tail_match(message)
    return message[tail.start():] if tail else message


def classify(message):
    """Map one run_audit message to its warning type. A label
    carrying {1} takes the pattern's first capture group, so the
    label stands on its own instead of being rebuilt from the
    pattern text."""
    message = _audit_tail(message)
    for pat, label in _TYPE_PATTERNS:
        m = pat.search(message)
        if m:
            return label.replace("{1}", m.group(1)) \
                if "{1}" in label else label
    return "other"


def _parent_death_family(ged, child, kind):
    """Disambiguation for the two parent-death findings.
    Fallback for the two parent-death findings when the generic
    token matching in attribute_family cannot place them (the
    messages do name the parent, so that path normally wins; this
    covers a parent token that shares no reciprocal FAMC family
    with the child). Walk the child's FAMC families and keep the
    ones whose parent in the named slot (WIFE for the mother's-death
    message, HUSB for the father's) has a DEAT date that makes the
    finding true, using the toolkit's own date handling so the test
    is exactly run_audit's. Returns the first qualifying family's
    xref when at least one qualifies: with several qualifiers the
    finding text is identical either way, so the first of them is as
    good a home as any, and it is guaranteed to be a family that
    actually emitted the finding (the old first-FAMC fallback could
    name one that never did). Returns None when none qualifies; the
    caller then falls back to the first FAMC, as before."""
    want_role = "mother" if kind == "born after mother's death" \
        else "father"
    clo = date_lo(event_date(child, "BIRT"))
    if clo is None:
        return None
    matches = []
    for fam_ref in child.get1("FAMC"):
        fam = ged.by_id.get(ged.resolve(fam_ref))
        if fam is None or fam.type != "FAM":
            continue
        # Only a family that lists the child back counts: run_audit
        # reaches a child through a family's CHIL list, so a one-sided
        # FAMC (the family does not name the child) can never have
        # emitted the finding, however well its dates fit.
        if not fam.has1("CHIL", child.xref):
            continue
        # both slots: a same-sex couple seats the mother or
        # father in the other slot, and run_audit names the
        # role by recorded sex there, so the fallback must too
        for slot in ("WIFE", "HUSB"):
            for parent_ref in fam.get1(slot):
                parent = ged.by_id.get(ged.resolve(parent_ref))
                if parent is None or parent.type != "INDI":
                    continue
                _sx = _sex_set(parent)
                _role = ("father" if _sx == {"M"} else
                         "mother" if _sx == {"F"} else
                         "mother" if slot == "WIFE" else "father")
                if _role != want_role:
                    continue
                pdhi = date_hi(event_date(parent, "DEAT"))
                if not pdhi:
                    continue
                if want_role == "mother":
                    consistent = clo > pdhi
                else:
                    consistent = clo > _anniversary(pdhi)
                if consistent:
                    matches.append(fam_ref)
                    break
    # canonical casing, so audit-groups counts one family once
    # even when the child's FAMC line writes it in another case
    return ged.resolve(matches[0]) if matches else None


def _chil_index(ged):
    """Child xref (lowercased) -> families listing that child.
    One builder for attribute_family and audit_grouping, so the
    fallback and the grouped pass cannot index differently."""
    index = {}
    for fam in ged.blocks:
        if fam.type == "FAM":
            for child in fam.get1("CHIL"):
                if isinstance(child, str) and child.strip():
                    index.setdefault(_xref_key(ged.resolve(child)),
                                     []).append(fam)
    return index


def attribute_family(ged, message, chil_index=None):
    """Which family a finding is worked under. A family finding stays
    with its family; a child-and-parent finding goes to the family the
    child and parent share; a person's own finding goes to the family
    they are a child in (FAMC), else their first spouse family (FAMS);
    anything else lands in NO_FAMILY."""
    if message.startswith(("FAM:", "INDI:")):
        # an xref-less family/person finding: the first xref token in
        # its tail is a spouse or child it names, not its
        # subject, and filing it under that person's family
        # invents an attribution the audit never made
        return NO_FAMILY
    kind = classify(message)
    if kind == "no family links at all":
        # a global summary naming many isolated people belongs
        # to no one family, even if one of them has a one-sided
        # CHIL link on an unhealthy file
        return NO_FAMILY
    # The toolkit accepts xrefs a narrow @[A-Za-z]+\d+@ pattern misses
    # (@123@, @I12A@, @I1-2@); match any @...@ token and keep only the
    # ones that are records in this file, in message order, so a token
    # that is not a record cannot shadow the real subject of a finding.
    _subject = re.match(r"(@[^@\s]+@)", message)
    if _subject and ged.resolve(_subject.group(1)) not in ged.by_id:
        # a named subject that is not a record: the tail xref is
        # a spouse or parent, and promoting it invents an
        # attribution the finding never made
        return NO_FAMILY
    xrefs = ([_subject.group(1)] if _subject else [])
    xrefs += [x for x in XREF_VALUE_RE.findall(_audit_tail(message))
              if ged.resolve(x) in ged.by_id]
    if not xrefs:
        return NO_FAMILY
    # xrefs above kept only tokens resolving to a record, so
    # the subject record is present by construction
    first = ged.by_id[ged.resolve(xrefs[0])]
    if first.type == "FAM":
        return first.xref
    if first.type != "INDI":
        return NO_FAMILY
    # The parent is the first later token that is not the subject
    # itself: run_audit prints "{x} {nm(x)}: ..." and nm() falls
    # back to the xref when a person has no NAME, so a nameless
    # subject's own xref appears twice and must not be mistaken
    # for the parent. A parent is never the same record as the
    # child, so skipping it is safe. A self-referential finding
    # (duplicate _UID repeated on the same person) names the
    # subject twice and has no parent at all, which the
    # reciprocal-FAMC preference below must still honour.
    # only a child-and-parent finding names a parent in its
    # tail: an unreadable date quoting "@I2@" or a duplicate
    # _UID "also on @I2@" names some other record, and treating
    # it as a parent made the CHIL fallback below demand that
    # record as a spouse and skip the child's actual family
    parent = next((x for x in xrefs[1:]
                   if _xref_key(x) != _xref_key(xrefs[0])), None) \
        if kind in ("born before mother", "born before father",
                    "born after mother's death",
                    "born over a year after father's death",
                    "parent too old at child's birth",
                    "parent too young at child's birth") else None
    if parent is not None:
        for fam_ref in first.get1("FAMC"):
            fam = ged.by_id.get(ged.resolve(fam_ref))
            if fam and fam.has1("CHIL", first.xref) \
                    and (fam.has1("HUSB", parent)
                         or fam.has1("WIFE", parent)):
                return ged.resolve(fam_ref)
    # A finding reached through a family's CHIL list (a parent
    # chronology error, say) whose child carries no FAMC back is
    # one-sided: the FAMC walk below finds nothing and the
    # finding parked under NO_FAMILY, away from the family it is
    # worked under. The family listing the child as CHIL, with
    # the named parent as a spouse when there is one, is that
    # family.
    if chil_index is None:
        chil_index = _chil_index(ged)
    # chil_index is built from CHIL lines by _chil_index, so
    # every family here lists the child by construction
    for fam in chil_index.get(_xref_key(first.xref), []):
        if parent is not None and not (
                fam.has1("HUSB", parent)
                or fam.has1("WIFE", parent)):
            continue
        if parent is None and any(
                (lambda _f: _f is not None and _f.type == "FAM"
                 and _f.has1("CHIL", first.xref))(
                    ged.by_id.get(ged.resolve(_r)))
                for _r in first.get1("FAMC")):
            # a reciprocal FAMC outranks the CHIL listing; a
            # broken one-sided FAMC does not, or the finding
            # files under the family that does not list the
            # child instead of the one that does
            continue
        return fam.xref
    # Parent-death fallback only after the CHIL index: with a
    # known parent seated in a one-sided CHIL family, deciding
    # from death dates first filed the finding under a
    # different reciprocal family (review74)
    if kind in ("born after mother's death",
                "born over a year after father's death"):
        hit = _parent_death_family(ged, first, kind)
        if hit is not None:
            return hit
    # Last resort: a reciprocal FAMC (else FAMS) outranks a
    # broken one-sided ref listed before it, or the chil_index
    # skip above, which deferred to the reciprocal family,
    # would land on the broken one instead. Only when no ref
    # is reciprocal does the first ref resolving to a FAM
    # record stand; a dangling or wrong-type ref is never
    # named, and with no resolving ref the finding parks
    # under NO_FAMILY.
    for tag, back in (("FAMC", ("CHIL",)),
                      ("FAMS", ("HUSB", "WIFE"))):
        for ref in first.get1(tag):
            target = ged.by_id.get(ged.resolve(ref))
            if target is not None and target.type == "FAM" and any(
                    target.has1(b, first.xref) for b in back):
                return ged.resolve(ref)
    for tag in ("FAMC", "FAMS"):
        for ref in first.get1(tag):
            target = ged.by_id.get(ged.resolve(ref))
            if target is not None and target.type == "FAM":
                return ged.resolve(ref)
    return NO_FAMILY


def audit_grouping(ged):
    errors, warnings = run_audit(ged)
    by_type = defaultdict(Counter)     # type -> Counter(severity)
    by_family = Counter()              # family xref or NO_FAMILY -> n
    chil_index = _chil_index(ged)
    for sev, msgs in (("error", errors), ("warning", warnings)):
        for msg in msgs:
            by_type[classify(msg)][sev] += 1
            by_family[attribute_family(ged, msg, chil_index)] += 1
    return errors, warnings, by_type, by_family


def cmd_audit_groups(ged, a):
    limit = _check_limit(a)
    errors, warnings, by_type, by_family = audit_grouping(ged)
    total = len(errors) + len(warnings)
    print(f"Audit groups: {len(errors)} impossible thing(s), "
          f"{len(warnings)} warning(s), {total} finding(s) in total "
          f"(same findings as `audit` on this file, grouped).")
    print()
    print("By type:")
    for label, sev in sorted(by_type.items(),
                             key=lambda kv: (-sum(kv[1].values()), kv[0])):
        parts = ", ".join(f"{n} {s}{'s' if n != 1 else ''}"
                          for s, n in sev.items() if n)
        print(_terminal_safe(f"  {sum(sev.values()):>5}  {label} ({parts})"))
    print()
    fams = [(x, n) for x, n in by_family.items() if x != NO_FAMILY]
    fams.sort(key=lambda kv: (-kv[1], id_num(kv[0]), kv[0]))
    print(f"By family ({len(fams)} families with findings), most first:")
    for xref, n in fams[:limit]:
        fam = ged.by_id.get(ged.resolve(xref))
        label = family_label(ged, fam) if fam else xref
        print(_terminal_safe(f"  {n:>5}  {label}"))
    if len(fams) > limit:
        print(f"  (list capped at {limit}; raise --limit to see more)")
    if NO_FAMILY in by_family:
        print(f"  {by_family[NO_FAMILY]:>5}  {NO_FAMILY} "
              f"(findings with no family to work under)")
    return 0


# ---------- chapter: family-report ----------

def person_line(ged, xref, role):
    b = ged.by_id.get(ged.resolve(xref))
    if b is None:
        return [f"{role}: {xref} (record missing)"]
    if b.type != "INDI":
        return [f"{role}: {xref} (not a person record)"]
    fsid = fsid_of(b)
    lines = [f"{role}: {b.xref}  {person_name(b)}"
             + (f"  FS:{fsid}" if fsid else "")]
    for tag, d, p in block_events(b, PERSON_EVENTS):
        lines.append(f"  {fmt_event(tag, d, p)}")
    return lines


def render_family_report(ged, fam, note=""):
    fam_label = fam.xref or fam.type
    out = [f"Family {fam_label}" + (f"  ({note})" if note else "")]
    husbs, wifes, chil = family_members(fam)
    for husb in husbs:
        out += person_line(ged, husb, "Husband")
    for wife in wifes:
        out += person_line(ged, wife, "Wife")
    # a bare header with no value, date, place or detail (a MARR
    # cleared to "-|-") is no fact, matching block_events
    # omitting a bare person event; one carrying detail stays
    facts = [f for f in _level1_facts(
        fam, lambda t: t not in FAMILY_NON_FACTS
        and not t.startswith("_")) if f[1] or f[2] or f[3] or f[4]]
    if facts:
        out.append("Family facts:")
        for tag, val, d, p, _ in facts:
            s = f"  {tag}"
            if val:
                s += f" {val}"
            if d:
                s += f" {d}"
            if p:
                s += f" ({p})"
            out.append(s)
    out.append(f"Children ({len(chil)}):")
    for i, x in enumerate(chil, 1):
        b = ged.by_id.get(ged.resolve(x))
        if b is None:
            out.append(f"  {i}. {x} (record missing)")
            continue
        if b.type != "INDI":
            out.append(f"  {i}. {x} (not a person record)")
            continue
        fsid = fsid_of(b)
        evs = "; ".join(fmt_event(t, d, p)
                        for t, d, p in block_events(b, PERSON_EVENTS))
        out.append(f"  {i}. {b.xref}  {person_name(b)}"
                   + (f"  FS:{fsid}" if fsid else "")
                   + (f"  {evs}" if evs else ""))
    notes = []
    seen_notes = set()
    for src, blk in [(fam_label, fam)] + \
            [(x, ged.by_id.get(ged.resolve(x))) for x in husbs + wifes + chil]:
        if blk is None:
            continue
        if blk is not fam and blk.type != "INDI":
            continue
        for text in block_notes(ged, blk):
            who = src if src == fam_label else \
                f"{blk.xref} {person_name(blk)}"
            # The same note under the same name prints once, however
            # many times the file repeats it (a duplicated NOTE line,
            # a person listed twice); the same text under a different
            # person is that person's note and still prints.
            if (who, text) in seen_notes:
                continue
            seen_notes.add((who, text))
            notes.append((who, text))
    if notes:
        out.append("Notes:")
        for who, text in notes:
            # Continuation lines (from CONT) keep the report's
            # two-space indent instead of falling to column zero.
            clean = re.sub(r"\r\n|\r", "\n", text)
            out.append(f"  [{who}] " + clean.replace("\n", "\n  "))
    return out


def dangling_note(label, missing, wrongtype, onesided=()):
    """Note clauses for family links that do not resolve, split by
    why they do not resolve: a ref with no record at all is
    "(record missing)"; a ref whose record exists but is not a FAM
    is "(not a family record)"; a one-sided ref, resolving to a
    FAM that does not list the person back, is "one-sided
    (family does not list this person back)". All lists arrive de-duplicated in
    first-seen order from the walks that build them."""
    parts = []
    if missing:
        noun = "link" if len(missing) == 1 else "links"
        verb = "is" if len(missing) == 1 else "are"
        parts.append(f"{label} {noun} {', '.join(missing)} {verb} "
                     f"dangling (record missing)")
    if wrongtype:
        noun = "link" if len(wrongtype) == 1 else "links"
        verb = "is" if len(wrongtype) == 1 else "are"
        parts.append(f"{label} {noun} {', '.join(wrongtype)} {verb} "
                     f"dangling (not a family record)")
    if onesided:
        noun = "link" if len(onesided) == 1 else "links"
        verb = "is" if len(onesided) == 1 else "are"
        parts.append(f"{label} {noun} {', '.join(onesided)} {verb} "
                     f"one-sided (family does not list this person "
                     f"back)")
    return "; ".join(parts)


def _classify_family_refs(ged, block, refs, reciprocal_tags):
    """Classify every FAMS/FAMC ref on a person: the first ref
    resolving to a family that lists the person back (the family
    rendered), every other such ref, and the dangling refs split
    by why they dangle (missing, wrong type, one-sided), each
    list de-duplicated in first-seen order. Shared by the FAMS
    and FAMC walks so the two cannot drift apart."""
    fam, used, rest = None, None, []
    missing, wrongtype, onesided = [], [], []
    for ref in refs:
        cand = ged.by_id.get(ged.resolve(ref))
        if cand is not None and cand.type == "FAM" and any(
                cand.has1(t, block.xref) for t in reciprocal_tags):
            if fam is None:
                fam, used = cand, ref
            elif _xref_key(ref) != _xref_key(used) and \
                    _xref_key(cand.xref) not in {_xref_key(r) for r in rest}:
                # resolved refs print in the record's own casing,
                # not the pointer's: @f2@ in the file is @F2@
                rest.append(cand.xref)
        elif cand is not None and cand.type == "FAM":
            if _xref_key(cand.xref) not in {_xref_key(r) for r in onesided}:
                onesided.append(cand.xref)
        elif cand is None:
            if _xref_key(ref) not in {_xref_key(r) for r in missing}:
                missing.append(ref)
        elif _xref_key(ref) not in {_xref_key(r) for r in wrongtype}:
            wrongtype.append(ref)
    return fam, rest, missing, wrongtype, onesided


def cmd_family_report(ged, a):
    xref = ged.resolve(normalize_id(a.id))
    block = ged.by_id.get(xref)
    if block is None:
        print(_terminal_safe(f"No such record: {xref}"))
        return 1
    if block.type == "FAM":
        for line in render_family_report(ged, block):
            print(_terminal_safe(line))
        return 0
    if block.type != "INDI":
        print(_terminal_safe(
            f"{xref} is a {block.type} record, not a person or family."))
        return 1
    name = person_name(block)
    fams = block.get1("FAMS")
    fams_missing, fams_wrongtype, fams_onesided = [], [], []
    if fams:
        fam, rest, fams_missing, fams_wrongtype, fams_onesided = \
            _classify_family_refs(ged, block, fams, ("HUSB", "WIFE"))
        if fam is not None:
            note = f"{name} is a spouse in this family"
            # The "also a spouse in" list names only refs that resolve
            # to real families; a dangling ref is noted as dangling
            # below, never claimed as a spouse family .
            if rest:
                note += f"; also a spouse in {', '.join(rest)}"
            dangling = dangling_note("FAMS", fams_missing,
                                     fams_wrongtype, fams_onesided)
            if dangling:
                note += f"; {dangling}"
            # returning on the spouse family must not hide birth
            # family problems: a dangling or one-sided FAMC is
            # named in the same header, symmetric with the FAMC
            # path naming FAMS problems
            famc_refs = block.get1("FAMC")
            if famc_refs:
                _cf, _crest, cmiss, cwrong, cone = \
                    _classify_family_refs(ged, block, famc_refs,
                                          ("CHIL",))
                cdangling = dangling_note("FAMC", cmiss, cwrong, cone)
                if _cf is not None:
                    note += f"; birth family {_cf.xref}"
                    if _crest:
                        note += f" (also a child in {', '.join(_crest)})"
                if cdangling:
                    note += f"; {cdangling}"
            for line in render_family_report(ged, fam, note):
                print(_terminal_safe(line))
            return 0
        # No FAMS link resolves: fall through to the birth family
        # FAMC fallback.
    fams_dangling = fams_missing + fams_wrongtype + fams_onesided
    famc = block.get1("FAMC")
    if famc:
        fam, rest, missing, wrongtype, onesided = \
            _classify_family_refs(ged, block, famc, ("CHIL",))
        if fam is None:
            if fams_dangling:
                # Every bad ref named once, labelled missing or
                # not-a-family, the same clauses as the header notes.
                clauses = [dangling_note("FAMS", fams_missing,
                                         fams_wrongtype, fams_onesided),
                           dangling_note("FAMC", missing, wrongtype, onesided)]
                print(_terminal_safe(
                    f"{block.xref}  {name}: family records missing "
                    f"({'; '.join(c for c in clauses if c)})."))
            else:
                clause = dangling_note("FAMC", missing, wrongtype, onesided)
                print(_terminal_safe(
                    f"{block.xref}  {name}: birth family record "
                    f"missing ({clause})."))
            return 1
        note = f"{name} is a child in this family"
        if fams_dangling:
            note = (dangling_note("FAMS", fams_missing,
                                  fams_wrongtype, fams_onesided)
                    + "; showing birth family: " + note)
        if rest:
            note += f"; also a child in {', '.join(rest)}"
        dangling = dangling_note("FAMC", missing, wrongtype, onesided)
        if dangling:
            note += f"; {dangling}"
        for line in render_family_report(ged, fam, note):
            print(_terminal_safe(line))
        return 0
    if fams_dangling:
        print(_terminal_safe(
            f"{block.xref}  {name}: spouse family record missing "
            f"({dangling_note('FAMS', fams_missing, fams_wrongtype, fams_onesided)})."))
        return 1
    print(_terminal_safe(
        f"{block.xref}  {name}: no family links (no FAMS, no FAMC)."))
    return 0


# ---------- main ----------

CHAPTERS = {
    "add-person": (ch_add_person, 1, 0),
    "marry": (ch_marry, 0, 1),
    "seat-child": (ch_seat_child, 0, 0),
    "set-fact": (ch_set_fact, 0, 0),
    "set-family-fact": (ch_set_family_fact, 0, 0),
    "dedupe-event": (ch_dedupe_event, 0, 0),
    "move-child": (ch_move_child, 0, 0),
    "remove-family": (ch_remove_family, 0, -1),
    "merge-person": (ch_merge_person, -1, 0),
    "unlink-spouse": (ch_unlink_spouse, 0, 0),
    "remove-person": (ch_remove_person, -1, 0),
    "add-note": (ch_add_note, 0, 0),
    "rename": (ch_rename, 0, 0),
}


def build_parser(parser_cls=argparse.ArgumentParser):
    ap = parser_cls(prog="tree_toolkit", description=__doc__,
               allow_abbrev=False,
               formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--version", action="version",
                    version=f"tree_toolkit {__version__}")
    sub = ap.add_subparsers(dest="cmd", required=True,
                            parser_class=parser_cls)

    for name in ("info", "check", "find", "audit", "dupes",
                 "mirror-queue", "audit-groups", "family-report"):
        p = sub.add_parser(name, allow_abbrev=False)
        p.add_argument("file")
        if name == "find":
            p.add_argument("--name")
            p.add_argument("--id")
            p.add_argument("--limit", type=int, default=20)
        if name == "audit":
            p.add_argument("--limit", type=int, default=50)
            p.add_argument("--strict", action="store_true",
                           help="exit 1 when impossible things "
                                "(errors) are found")
        if name in ("mirror-queue", "audit-groups", "dupes"):
            p.add_argument("--limit", type=int, default=50)
        if name == "family-report":
            p.add_argument("id", help="family (@F123@) or person "
                                      "(@I123@) id; the @ signs may "
                                      "be omitted")

    p = sub.add_parser("backup", allow_abbrev=False)
    p.add_argument("file")
    p.add_argument("--label", default="manual")

    def mut(name):
        p = sub.add_parser(name, allow_abbrev=False)
        p.add_argument("file")
        p.add_argument("--dry-run", action="store_true")
        return p

    p = mut("add-person")
    p.add_argument("--given")
    p.add_argument("--surname")
    p.add_argument("--sex", type=lambda v: v.strip().upper(),
                   choices=["M", "F", "U"])
    p.add_argument("--birth"); p.add_argument("--baptism")
    p.add_argument("--death"); p.add_argument("--burial")
    p.add_argument("--fsid")

    p = mut("marry")
    p.add_argument("--husband", required=True)
    p.add_argument("--wife", required=True)
    p.add_argument("--marriage", help="'DATE', 'DATE|PLACE' or '|PLACE' (place only)")
    p.add_argument("--allow-same-sex", action="store_true",
                   help="explicit override seating a same-sex "
                        "couple; recorded in the report")

    p = mut("seat-child")
    p.add_argument("--child", required=True)
    p.add_argument("--family", required=True)

    p = mut("set-fact")
    p.add_argument("--person", required=True)
    p.add_argument("--event", required=True)
    p.add_argument("--value", required=True,
                   help="'DATE', 'DATE|PLACE', '|PLACE' (place only), "
                        "or '-' on a side to clear it ('1880|-', "
                        "'-|Paris', '-|-')")

    p = mut("set-family-fact")
    p.add_argument("--family", required=True)
    p.add_argument("--event", required=True)
    p.add_argument("--value", required=True,
                   help="'DATE', 'DATE|PLACE', '|PLACE' (place only), "
                        "or '-' on a side to clear it ('1880|-', "
                        "'-|Paris', '-|-')")

    p = mut("dedupe-event")
    p.add_argument("--record", required=True,
                   help="person (@I123@) or family (@F123@) id")
    p.add_argument("--event", required=True,
                   help="BIRT, CHR, DEAT or BURI on a person; "
                        "MARR or DIV on a family")

    p = mut("move-child")
    p.add_argument("--child", required=True)
    p.add_argument("--from", dest="from_family", required=True)
    p.add_argument("--to", dest="to_family", required=True)

    p = mut("remove-family")
    p.add_argument("--family", required=True)
    p.add_argument("--approved", metavar="CASE-ID",
                   help="required: the case the owner approved; recorded "
                        "in the report and backup label")

    p = mut("merge-person")
    p.add_argument("--survivor", required=True)
    p.add_argument("--loser", required=True)
    p.add_argument("--allow-same-sex", action="store_true",
                   help="explicit override when the pair sits in a "
                        "same-sex family's spouse slot; recorded "
                        "in the report")

    p = mut("unlink-spouse")
    p.add_argument("--family", required=True)
    p.add_argument("--person", required=True)
    p.add_argument("--approved", metavar="CASE-ID",
                   help="required: the case the owner approved; recorded "
                        "in the report and backup label")

    p = mut("remove-person")
    p.add_argument("--person", required=True)
    p.add_argument("--approved", metavar="CASE-ID",
                   help="required: the case the owner approved; recorded "
                        "in the report and backup label")

    p = mut("add-note")
    p.add_argument("--record", required=True)
    p.add_argument("--text", required=True)

    p = mut("rename")
    p.add_argument("--person", required=True)
    p.add_argument("--given")
    p.add_argument("--surname")
    p.add_argument("--suffix",
                   help="name suffix: absent keeps the existing "
                        "one, a value sets it, \"\" clears it")


    p = sub.add_parser("batch", allow_abbrev=False)
    p.add_argument("file")
    p.add_argument("--from-file", required=True,
                   help="text file: one mutating chapter per line, "
                        "without the file argument")
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--approved", metavar="CASE-ID",
                   help="case the owner approved, covering every "
                        "the owner-gated line in the batch that does "
                        "not carry its own --approved")
    return ap



class _BatchParser(argparse.ArgumentParser):
    """argparse for batch lines: a bad line is a ToolkitError with
    the line number attached, never a SystemExit usage dump.
    No -h/--help action either: on a batch line that is a bad
    line, not a request to print help into the run report."""

    def __init__(self, *args, **kwargs):
        kwargs.setdefault("add_help", False)
        super().__init__(*args, **kwargs)

    def error(self, message):
        raise ToolkitError(f"bad arguments: {message}")


ID_ATTRS = ("husband", "wife", "child", "family", "person", "record",
            "survivor", "loser", "from_family", "to_family", "id")


def normalize_args(ns):
    if getattr(ns, "event", None):
        ns.event = ns.event.strip().upper()
    for attr in ID_ATTRS:
        value = getattr(ns, attr, None)
        if value is not None:
            # an explicitly empty id is a refusal, same as a
            # whitespace one, not a silent omission
            setattr(ns, attr, normalize_id(value))
    return ns


def _resolve_args(g, ns):
    for attr in ID_ATTRS:
        value = getattr(ns, attr, None)
        if value:
            setattr(ns, attr, g.resolve(value))
    return ns


# Options whose value may be a clear spec ("-|Paris"): joining
# is what lets argparse take the dash-leading value at all.
# A new event-valued option belongs here and in _KNOWN_OPTIONS.
_EVENT_VALUE_OPTIONS = ("--value", "--birth", "--baptism", "--death",
                        "--burial", "--marriage")
# Every option build_parser defines. _join_clear_values refuses
# to swallow any of these as a name/note value, so a forgotten
# value cannot turn a following flag into text and run for real.
# Adding a CLI option means adding it here; the exam checks the
# parser's option strings against this set so the two cannot drift.
_KNOWN_OPTIONS = frozenset({
    "--allow-same-sex", "--approved", "--baptism", "--birth",
    "--burial", "--child", "--death", "--dry-run", "--event",
    "--family", "--from", "--from-file", "--fsid", "--given",
    "-h", "--help", "--husband", "--id", "--label", "--limit",
    "--loser", "--marriage", "--name", "--person", "--record",
    "--sex", "--strict", "--suffix", "--surname", "--survivor",
    "--text", "--to", "--value", "--version", "--wife"})


def _join_clear_values(tokens):
    """Join an option to a following value argparse would misread
    as a new option: an event clear value ("--value", "-|-" ->
    "--value=-|-", the approved clear syntax) and a dash-leading
    name or note value (--given -Bob, --text ---).
    A recognised flag never joins, --text included: joining
    --dry-run after --approved swallowed a real rehearsal flag
    and ran gated deletions for real, and joining it after
    --text did the same to a forgotten note value
    (add-note --text --dry-run wrote a note reading "--dry-run"
    instead of rehearsing). The flag stays a flag, argparse
    names the missing value, and a batch line carrying one is
    still refused by cmd_batch. Literal flag-shaped text stays
    available in equals form: --text=--dry-run."""
    out = []
    i = 0
    while i < len(tokens):
        if tokens[i] == "--":
            # end of options: the rest is positional, verbatim
            out.extend(tokens[i:])
            break
        if i + 1 < len(tokens) and tokens[i + 1] != "--" and (
                (tokens[i] in _EVENT_VALUE_OPTIONS
                 and tokens[i + 1].startswith("-")
                 # any single-dash value joins, not only a clear
                 # spec: a typo like --value -1880 then reaches
                 # parse_event and refuses by name, instead of
                 # argparse's bare "expected one argument". A
                 # double-dash token stays a flag, known or
                 # misspelled, and -h stays help
                 and not tokens[i + 1].startswith("--")
                 and tokens[i + 1].split("=", 1)[0]
                 not in _KNOWN_OPTIONS)
                or (tokens[i] in ("--given", "--surname", "--suffix",
                                  "--text", "--name", "--label")
                    and tokens[i + 1].startswith("-")
                    # a name never starts with "--", so an unknown
                    # double-dash token after a name option is a
                    # misspelled flag, not a value: joining it
                    # would mask the typo as a literal name. Note
                    # text can start with "--" (--text --hello),
                    # so --text alone keeps joining unknown
                    # double-dash values; equals form stays
                    # available for every option
                    and (tokens[i] == "--text"
                         or not tokens[i + 1].startswith("--"))
                    and tokens[i + 1].split("=", 1)[0]
                    not in _KNOWN_OPTIONS)):
            out.append(f"{tokens[i]}={tokens[i + 1]}")
            i += 2
        else:
            out.append(tokens[i])
            i += 1
    return out


def _bind(fn, ns):
    normalize_args(ns)
    def run_op(g):
        return fn(g, _resolve_args(g, copy.deepcopy(ns)))
    return run_op


def _batch_split_tokens(line):
    """Split one batch line into (token, comment_start) pairs.
    comment_start marks a token whose first character is an
    unquoted, unescaped #: a shell trailing comment, even where
    an option value is expected. A quoted "#" is literal text.
    Shell-style quoting, but
    a backslash only escapes a quote, a backslash or whitespace:
    POSIX shlex eats every backslash, which mangles an unquoted
    Windows path (C:\\Trees\\file.ged becomes C:Treesfile.ged)
    in the file token or a note naming one. Inside single quotes
    text is literal; inside double quotes a backslash before a
    quote or backslash escapes, any other backslash stands."""
    tokens, cur, started, comment = [], [], False, False
    i = 0
    while i < len(line):
        c = line[i]
        if c in " \t":
            if started:
                tokens.append(("".join(cur), comment))
                cur, started, comment = [], False, False
            i += 1
        elif c == "'":
            started = True
            j = line.find("'", i + 1)
            if j < 0:
                raise ValueError("No closing quotation")
            cur.append(line[i + 1:j])
            i = j + 1
        elif c == '"':
            started = True
            i += 1
            while i < len(line) and line[i] != '"':
                if line[i] == "\\" and i + 1 < len(line) \
                        and line[i + 1] in '"\\':
                    cur.append(line[i + 1])
                    i += 2
                else:
                    cur.append(line[i])
                    i += 1
            if i >= len(line):
                raise ValueError("No closing quotation")
            i += 1
        elif c == "\\" and i + 1 < len(line) \
                and line[i + 1] in " \t'\"\\":
            started = True
            cur.append(line[i + 1])
            i += 2
        else:
            if not started and c == "#":
                comment = True
            started = True
            cur.append(c)
            i += 1
    if started:
        tokens.append(("".join(cur), comment))
    return tokens


def cmd_batch(a):
    """Run several mutating chapters against ONE parse of the file.

    The batch file holds one chapter per line, in the usual syntax
    but without the file argument (the batch command names it):
        add-person --given X --surname Y --sex F
        marry --husband @I1@ --wife @I2@
    Blank lines and lines starting with # are skipped; a leading
    "python3 tree_toolkit.py" (or the Windows "py -3" launcher
    form) and a redundant file token naming the
    same file are tolerated. Every line is parsed before anything
    runs, and the run itself is apply_changes: one health gate, one
    backup, one write, all-or-nothing."""
    batch_approved = None
    if getattr(a, "approved", None) is not None:
        # a malformed case id refuses even when no gated line
        # ends up inheriting it; silently ignoring it would let
        # the operator believe the batch ran approved. A local,
        # not the caller's namespace rewritten.
        batch_approved = require_approved(a, "batch")
    # --from-file first: it is the path this chapter opens, and
    # a NUL there must name the batch file, never the GEDCOM
    _reject_nul_path(a.from_file, "The batch file")
    _reject_nul_path(getattr(a, "file", None), "The GEDCOM file")
    try:
        with open(a.from_file, encoding="utf-8-sig") as f:
            raw_lines = re.split(r"\r\n|\r|\n", f.read())
    except UnicodeDecodeError as e:
        # before ValueError: UnicodeDecodeError is one, and
        # its message must stay the UTF-8 one
        raise ToolkitError(
            f"The batch file {a.from_file} is not valid UTF-8: {e}") from e
    except ValueError as e:
        # belt and braces for a path shape the check above
        # does not decode: still the batch file's error
        raise ToolkitError(
            f"Cannot read the batch file {a.from_file!r}: {e}") from e
    except OSError as e:
        raise ToolkitError(f"Cannot read the batch file {a.from_file}: {e}") from e
    parser = build_parser(_BatchParser)
    ops = []
    approved_cases = []
    for n, line in enumerate(raw_lines, 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        try:
            _pairs = _batch_split_tokens(line)
        except ValueError as e:
            raise ToolkitError(f"Batch line {n}: {e}") from e
        if any("\x00" in tok for tok, _c in _pairs):
            raise ToolkitError(
                f"Batch line {n}: carries a NUL byte; that is "
                "not a chapter line.")
        tokens = [tok for tok, _c in _pairs]
        _comment_at = [_c for _tok, _c in _pairs]
        _had_launcher = False
        def _launcher_name(token):
            return re.split(r"[\\/]", token)[-1].lower()
        while tokens and (_launcher_name(tokens[0])
                          in ("python3", "python", "py",
                              "python3.exe", "python.exe", "py.exe")
                          or _launcher_name(tokens[0])
                          == "tree_toolkit.py"):
            _had_launcher = True
            launcher = _launcher_name(tokens.pop(0))
            # the Windows py launcher takes a version flag
            # (py -3 tree_toolkit.py ...); it is launcher syntax,
            # not a chapter argument. Interpreter flags between
            # the launcher and the script (python3 -u ...) are
            # launcher syntax too.
            if launcher in ("py", "py.exe") and tokens and \
                    re.fullmatch(r"-3(\.\d+)?(-(32|64|arm64))?",
                                 tokens[0]):
                tokens.pop(0)
            if launcher != "tree_toolkit.py":
                while tokens:
                    if tokens[0] in ("-u", "-B", "-E", "-s", "-I",
                                     "-O", "-OO", "-q") or \
                            re.fullmatch(r"-[WX].+", tokens[0]):
                        tokens.pop(0)
                        continue
                    if tokens[0] in ("-W", "-X"):
                        # the spaced form (python3 -W ignore ...)
                        # takes its argument as the next token; a
                        # bare tail, or an argument that is really
                        # the script or the chapter, is a malformed
                        # launcher, never a pair to swallow quietly
                        if len(tokens) < 2 or \
                                tokens[1].startswith("-") or \
                                _launcher_name(tokens[1]) == \
                                "tree_toolkit.py" or \
                                tokens[1] in CHAPTERS:
                            raise ToolkitError(
                                f"Batch line {n}: malformed launcher "
                                f"flag {tokens[0]} with no argument "
                                "before the script or chapter.")
                        tokens.pop(0)
                        tokens.pop(0)
                        continue
                    break
        if tokens and _comment_at[len(_pairs) - len(tokens)]:
            # launcher followed only by a # comment
            # ("python3 # comment"): the comment is not a
            # chapter token.
            tokens = []
        if not tokens:
            if _had_launcher:
                raise ToolkitError(
                    f"Batch line {n}: missing chapter command "
                    "after launcher.")
            continue
        cmd = tokens[0]
        if cmd not in CHAPTERS:
            raise ToolkitError(
                f"Batch line {n}: '{cmd}' is not a mutating chapter; "
                "a batch runs edits only (one of: "
                + ", ".join(sorted(CHAPTERS)) + ").")
        rest = tokens[1:]
        _rest_comment = _comment_at[len(_pairs) - len(tokens) + 1:]
        # a redundant file token naming the same file is
        # tolerated wherever the main CLI would take the
        # positional, not only first: "add-person --given John
        # file.ged" is valid there. Walk the tokens skipping
        # option values, so a value that happens to equal the
        # filename (--text file.ged) is never stripped.
        _value_opts = _KNOWN_OPTIONS - {
            "--allow-same-sex", "--dry-run", "--strict",
            "-h", "--help", "--version"}
        _kept, _i, _after_dd = [], 0, False
        _seen_file = False
        while _i < len(rest):
            _tok = rest[_i]
            if _rest_comment[_i]:
                break  # trailing comment, as a shell line reads;
                # a quoted "#" token is literal text, not this
            if _after_dd or not _tok.startswith("-") or _tok == "-":
                if _tok in ("$F", "${F}") or \
                        os.path.normcase(os.path.realpath(_tok)) == \
                        os.path.normcase(os.path.realpath(a.file)):
                    # one redundant file token is tolerated, as
                    # the main CLI takes one positional; a
                    # second is the two-positional error there
                    if _seen_file:
                        raise ToolkitError(
                            f"Batch line {n}: the file argument "
                            f"appears twice ({_tok}); a batch line "
                            "names it at most once.")
                    _seen_file = True
                    _i += 1
                    continue
                # a bare option name here is usually a forgotten
                # "--" ("add-person given John"), not a file at
                # all; name that reading instead of only the file
                _hint = (f"; if {_tok!r} was meant as an option, "
                         f"it is missing its --"
                         if "--" + _tok in _KNOWN_OPTIONS else "")
                raise ToolkitError(
                    f"Batch line {n}: names a different file ({_tok}); "
                    f"a batch edits only {a.file}{_hint}.")
            if _tok != "--" and \
                    _tok.split("=", 1)[0] not in _KNOWN_OPTIONS:
                # an unknown option: leave the rest for the
                # parser to refuse by name, rather than reading
                # its value as a stray file token; a trailing
                # comment is still a comment, not parser input
                _end = next(
                    (j for j in range(_i, len(rest))
                     if _rest_comment[j]), len(rest))
                _kept.extend(rest[_i:_end])
                break
            _kept.append(_tok)
            _i += 1
            if _tok == "--":
                _after_dd = True
            elif _tok in _value_opts:
                # a known flag where the value belongs is a
                # forgotten value, not the value: consuming it
                # turned "add-note --text --record @I1@" into a
                # stray-file refusal naming @I1@
                # "--" where the value belongs is the end-of-
                # options marker, not a value: consuming it made
                # "add-note --text -- --record @I1@" write a note
                # reading "--" instead of refusing the forgotten
                # value (equals form stays for a literal "--")
                if _i >= len(rest) or _rest_comment[_i] or \
                        rest[_i] == "--" or \
                        rest[_i].split("=", 1)[0] in _KNOWN_OPTIONS:
                    raise ToolkitError(
                        f"Batch line {n} ({cmd}): {_tok} needs "
                        "a value; the next token is "
                        + (f"the flag {rest[_i]}"
                           if _i < len(rest)
                           and not _rest_comment[_i]
                           else "a comment" if _i < len(rest)
                           else "missing")
                        + ". Use the equals form for a literal "
                        "flag-shaped value.")
                _kept.append(rest[_i])
                _i += 1
        rest = _kept
        if rest and rest[-1] == "--":
            rest.pop()
        try:
            ns = parser.parse_args(
                [cmd, a.file] + _join_clear_values(rest))
        except ToolkitError as e:
            raise ToolkitError(f"Batch line {n} ({cmd}): {e}") from e
        except SystemExit:
            raise ToolkitError(f"Batch line {n} ({cmd}): could not "
                               "be parsed.")
        if getattr(ns, "dry_run", False):
            # a --dry-run the parser took as the flag, not literal
            # note text (that joined into its option above)
            raise ToolkitError(
                f"Batch line {n}: --dry-run belongs on the batch "
                "command itself, not on a line.")
        if ns.cmd in OWNER_GATED_CHAPTERS:
            if getattr(ns, "approved", None) is None:
                # absent inherits the batch case; an explicit
                # empty --approved "" is a refusal, not an
                # invitation to inherit one
                ns.approved = batch_approved
            if not ns.approved:
                raise ToolkitError(
                    f"Batch line {n} ({ns.cmd}): {ns.cmd} is "
                    "the owner-gated and requires --approved <case-id> "
                    "on the line or on the batch command.")
            ns.approved = require_approved(ns, ns.cmd)
            if ns.approved not in approved_cases:
                approved_cases.append(ns.approved)
        fn, di, df = CHAPTERS[ns.cmd]
        try:
            bound = _bind(fn, ns)
        except ToolkitError as e:
            raise ToolkitError(f"Batch line {n} ({ns.cmd}): {e}") from e
        ops.append((f"batch line {n} ({ns.cmd})", bound, di, df))
    if not ops:
        raise ToolkitError("The batch file holds no operations; "
                           "nothing to do.")
    backup_label = "batch"
    if approved_cases:
        backup_label += "-approved-" + "-".join(approved_cases)
    ok, msgs = apply_changes(a.file, ops, dry_run=a.dry_run,
                             backup_label=backup_label)
    for m in msgs:
        # report lines carry GEDCOM names/notes and new audit
        # flags: mask terminal controls at the print boundary
        # only; the messages themselves stay raw data
        print(_terminal_safe(m))
    return 0 if ok else 1


def main(argv=None):
    try:
        # a narrow console code page must never turn a successful edit
        # into a reported failure at the printing step
        sys.stdout.reconfigure(errors="replace")
        sys.stderr.reconfigure(errors="replace")
    except (AttributeError, ValueError, OSError):
        pass
    ap = build_parser()
    a = ap.parse_args(_join_clear_values(
        list(sys.argv[1:] if argv is None else argv)))
    # One central guard for every chapter that takes --limit
    # (find, audit, mirror-queue, audit-groups): a negative limit
    # slices lists in ways that read as results, so refuse it with
    # a clean usage error instead. The predicate is _check_limit,
    # the same one direct callers get, not a second copy here.
    try:
        _check_limit(a)
    except ToolkitError:
        ap.error("--limit must be positive")
    try:
        # every chapter's one path argument, refused by name
        # before any open()/os.path call can raise a bare
        # ValueError for it (batch's --from-file is checked
        # in cmd_batch, where it is opened)
        _reject_nul_path(a.file, "The GEDCOM file")
        if a.cmd == "backup":
            return cmd_backup(a.file, a)
        if a.cmd == "batch":
            return cmd_batch(a)
        if a.cmd in CHAPTERS:
            # the owner-gated approval validates before the file is
            # read, as in cmd_batch: a missing or malformed case
            # id refuses by name instead of after a full parse,
            # health check and audit, and on an unhealthy file
            # the approval refusal is the one reported
            if a.cmd in OWNER_GATED_CHAPTERS:
                a.approved = require_approved(a, a.cmd)
            # mutating chapters go through apply_change, which reads
            # and parses the file itself; parsing it here too would
            # just double the work on a large file
            normalize_args(a)
            fn, di, df = CHAPTERS[a.cmd]
            backup_label = a.cmd
            if a.cmd in OWNER_GATED_CHAPTERS:
                backup_label += f"-approved-{a.approved}"
            ok, msgs = apply_change(a.file, a.cmd, lambda g: fn(g, _resolve_args(g, copy.deepcopy(a))),
                                    expect_d_indi=di, expect_d_fam=df,
                                    dry_run=a.dry_run,
                                    backup_label=backup_label)
            for m in msgs:
                print(_terminal_safe(m))
            return 0 if ok else 1
        # a malformed id refuses before the full parse, as
        # mutating chapters already validate first
        if a.cmd == "family-report":
            normalize_id(a.id)
        elif a.cmd == "find":
            if getattr(a, "id", None) is not None:
                normalize_id(a.id)
            # cmd_find refuses these too for direct callers;
            # here they refuse before the full parse, as a
            # malformed --id already does
            _find_name = getattr(a, "name", None)
            if not _find_name and not getattr(a, "id", None):
                raise ToolkitError(
                    "REFUSED: find needs --name or --id; without "
                    "one it would dump the whole file.")
            if _find_name is not None and not _norm_name(_find_name):
                raise ToolkitError(
                    f"REFUSED: --name {_find_name!r} has no "
                    "searchable text (slashes and spaces alone "
                    "match everyone).")
        ged = Gedcom(a.file)
        if a.cmd == "info":
            return cmd_info(ged, a)
        if a.cmd == "check":
            return cmd_check(ged, a)
        if a.cmd == "find":
            return cmd_find(ged, a)
        if a.cmd == "audit":
            return cmd_audit(ged, a)
        if a.cmd == "dupes":
            return cmd_dupes(ged, a)
        if a.cmd == "mirror-queue":
            return cmd_mirror_queue(ged, a)
        if a.cmd == "audit-groups":
            return cmd_audit_groups(ged, a)
        if a.cmd == "family-report":
            return cmd_family_report(ged, a)
        return 1
    except ToolkitError as e:
        # refusals quote GEDCOM names, notes and user input:
        # mask terminal controls at the print boundary only
        print(_terminal_safe(str(e)))
        return 1
    except FileNotFoundError:
        print(_terminal_safe(f"No such file: {a.file}"))
        return 1
    except UnicodeDecodeError as e:
        print(_terminal_safe(f"{a.file} is not valid UTF-8: {e}"))
        return 1
    except (OSError, ValueError) as e:
        print(_terminal_safe(
            f"Error while working on {a.file}: {e}"))
        return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:
        # output was piped into something like `head` that closed early
        _fd = os.open(os.devnull, os.O_WRONLY)
        try:
            os.dup2(_fd, sys.stdout.fileno())
        finally:
            os.close(_fd)
        sys.exit(0)
