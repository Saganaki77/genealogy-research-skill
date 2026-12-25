# Genealogy Research Method — a shareable skill

## What this is

A working method for evidence-grade genealogy research, written as a skill for an
AI agent — Muse, Claude, Grok, Gemini, or any other agent that can browse record sites,
read document images, and keep files between sessions. It isn't tied to one
platform: it was developed with Muse and is also used with a Grok agent. (A
chat-only tool, like plain ChatGPT, can follow the method as a checklist, but it
can't browse records or keep your files, so it can't run the skill the way an
agent can.) It was
distilled from a long, real research project — hundreds of
record pulls across courthouse books, church registers, tax lists, and pension files —
and from the mistakes that project made along the way. Every rule in it is a
countermeasure to a failure that actually happened: a paid pass bought for a register
that turned out to be free elsewhere (or not digitized at all), a crucial bond misread
because the reader was told what to expect, a line "ruled out" on a search that had
silently covered only its first page, an index card filed for years as if it were the
record.

The method, in short:

- Check what you and your family already hold **before** searching; treat earlier
  researchers' claims as leads until their citations are seen.
- Run the **free catalog check before any spend**, and confirm the exact book is
  digitized — not just the place.
- Inventory **every** collection on a site that yields something; a record missing from
  one platform may be digitized on the holding archive's own site.
- **Originals, not indexes.** Capture the image at the moment of the find, with its full
  citation and stable link, and give it a tracker row in the same step.
- Treat a court action as a **family of documents** spread across several books;
  holding one instrument is not holding the case.
- Treat every transcription as a draft: neutral reader briefings, `[illegible]` never
  filled in, exact quotes for load-bearing fields, and a **verified** grade only when
  the page image, full citation, and quoted words are filed where anyone can re-check
  them.
- Treat an OCR or index negative where a record should exist as a **blind spot** to
  hand-read, not as an answer.
- Hold **closures to the same burden as finds**: "ruled out" without full coverage is
  labeled PROVISIONAL and stays open.
- Keep **unfinished searches open**, with the uncovered scope stated first; when an
  approach fails repeatedly, research the wall instead of grinding it.
- File by **type tag** (`-ORIGINAL`, `-TRANSCRIPTION`, …), keep transcriptions in their
  own subfolder, never modify an original, and notate enslaved people **by name, exactly
  as written**, whenever a record names them.

## Who it's for

Anyone doing sustained family-history research with an AI assistant — especially
brick-wall work, courthouse-record research, and projects where proof standards matter
(lineage-society applications, published family histories, or simply not wanting to
build a tree on sand). It assumes an agent that can browse record sites, read document
images, and maintain files and trackers for you.

## How to install

**Easiest: ask your agent to do it.** Tell your agent — Muse, Claude, Grok, Gemini,
whichever you use:

> "Grab the genealogy research skill from
> https://github.com/Saganaki77/genealogy-research-skill and install it for me."

Your agent will fetch the files and place them in its skills directory itself —
no manual copying. Then start a new session and ask your agent to use
the "genealogy research method" skill, or simply let it match the skill by its
description when you begin genealogy work.

**Manual install** (if you'd rather do it by hand):

1. Copy this whole folder (`genealogy-research-skill/`) into your agent's skills
   directory (on Muse, the custom-skills directory — for example,
   `~/workspace/custom-skills/genealogy-research-skill/`).
2. Start a new session and ask your agent to use the "genealogy research method" skill,
   or simply let it match the skill by its description when you begin genealogy work.
3. The skill is self-contained Markdown — no code, no accounts, no dependencies.

## How to adapt it to your family

The skill deliberately contains no one's family. To make it yours, set up the working
files it refers to, in whatever tools you already use:

- **Master source tracker** — one spreadsheet or document at the root of your records
  folder: one row per record image (what it is, its type tag, its full source), plus a
  running "index only — original still needed" list.
- **Family-held catalogs** — a page per earlier researcher or family collection: what
  they hold, what each claim rests on, and whether the citation has been seen. Check
  these before any new search.
- **Per-person checklists** — one per key ancestor: records held, searches tried, and
  each search's verdict *and coverage*.
- **Research log and queue** — the question, every search (negatives included), where
  partial searches stopped, and what runs next.
- **Folder indexes** — one per family records folder, regenerated whenever files move.

If you use different conventions (different type tags, a different tracker tool), edit
the skill to match — the practices matter more than the exact labels. Keep the parts
that feel strict: they are strict because the loose version already failed once.

## The method in one page

1. Check holdings and earlier researchers' catalogs before searching; their claims are
   leads until their citations are seen.
2. Free catalog check (FamilySearch first) before any spend; confirm the exact book is
   digitized; state what a record will and won't prove before ordering it.
3. Inventory every collection on any site that yields something; "not on one platform"
   never means "not online" — check the custodian's own digitization.
4. Originals, not indexes. Capture the image at the find, with its full citation and
   stable link, in the same step.
5. A court case is an instrument set across several books; holding one piece is not
   holding the case. Full dives are for crucial links only.
6. Transcriptions are drafts. Neutral briefings, `[illegible]` never filled, exact quotes
   for load-bearing fields, blind read first and comparison second. Verified = image +
   citation + quoted words, recheckable.
7. An OCR/index negative where a record should be is a blind spot — hand-read it.
8. "Ruled out" needs find-grade coverage or the label PROVISIONAL.
9. Partial searches stay open, with the uncovered scope stated first. On the second or
   third repeat failure, research the wall instead of grinding it. On a brick wall,
   research what other researchers did.
10. File by type tag; transcriptions apart from originals; originals never modified.
11. One master tracker, a folder index per folder, a checklist per person — and
    enslaved people notated by name, exactly as written.

The full rules, with the reasoning behind each, are in [SKILL.md](SKILL.md).

Three more rules round it out:

12. Tag every obtained document — above all a paid one — with what it proves, so no
    collaborator pays for it twice.
13. A proved link ≠ a complete line ≠ a finished case. Say which state a line is in.
14. Land by geography: the eight sections physically around a family's section are
    the neighbor set, across township lines too.

## Credits

Rules 12–14 — the bought-document rule, the three states of a line, and the
land-by-geography rule — were contributed by **Nora I. Kline**, from her
*Lineage Proof Method* skill, shared freely with attribution. Thank you, Nora.

The handwriting-verification discipline behind §6 of the skill — neutral
readings, blind transcription before comparison, never filling an illegible
word — was sharpened by the paleography protocol in **Stas Kulesh's**
[genealogy-research](https://github.com/sliday/genealogy-research) skill pack
(MIT), whose film-paging tools the author's working method also uses, with
attribution. Thank you, Stas.

The `tree_toolkit.py` GEDCOM toolkit was contributed by **TheTappingRaven** and
**Leroy**, his Muse agent, with permission. Thank you both.

Research and verification contributions by **Nyx** (the author's Muse) and
**Sexton** (browser research).

Everything else here is the author's own method, distilled from his research
practice and error history.

*In memory of Gary Forbus, the family genealogist whose decades of research this
project stands on.*

## Contributing

Improvements are welcome — this skill grows the way it was built, one real
research failure at a time. Open an Issue with a suggestion, or fork the
repository and send a Pull Request with the change itself. See
[CONTRIBUTING.md](CONTRIBUTING.md) for how, and for the ground rules
(no one's family in the skill; every rule earns its place).

## License

MIT — see [LICENSE](LICENSE). Free to use, copy, modify, and share, with the
copyright notice kept attached. Take it, adapt it to your family and your
tools, and pass it on — a family tree is only as strong as the documents
holding up its roots.
