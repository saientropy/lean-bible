# The Bible in Lean 4

**[Download the offline reader](Reader.html)** and open it in a recent browser. Select a verse to compare the source with its automatic formula. Use the study menu to find the hand-written arguments.

This project gives every numbered entry in the 66-book World English Bible a typed address. It also translates selected passages into propositions and checks what follows from them. For an example that spans a whole book, see [2 John](Bible/SecondJohn.lean). For a short argument with a counterexample, see [1 Corinthians 15](Bible/Argument.lean).

**Scope.** All 1,189 chapters are represented as text. The logical readings are partial. They include a reading of the opening verse of every book, a reading for each of the 13 verses of 2 John, and several other passages. Lean checks the deductions. It cannot certify that an interpretation captures the meaning of the English, establish historical events, or settle questions of faith.

## Try it

With [Lean and Lake](https://lean-lang.org/install/) installed, run these commands from the project root. The toolchain is pinned to Lean 4.19.0. There are no external Lean packages.

```sh
lake build
lake env lean --run Main.lean JOH 11:35
lake env lean --run Main.lean formula GEN 1:3
lake env lean --run Main.lean find 'love your neighbor as yourself'
lake env lean --run Main.lean audit
lake env lean Tests.lean
lake env lean Audit.lean
```

The lookup prints `JOH 11:35 Jesus wept.` The case-sensitive search returns seven verses in canonical order. Book codes follow the [source file](Data/engwebp.txt), including `MAR`, `JOH` and `1CO`. Prefix codes that begin with a digit with a lowercase `b` in Lean, as in `.b1CO`.

```lean
import Bible
open Bible

example : lookup .JOH 11 35 = some "Jesus wept." := by decide
example : lookup .ACT 8 37 = some "" := by decide
example : lookup .GEN 1 0 = none := rfl

#check roundTrip
#check Resurrection.consequences
#check SecondJohn.covers
#print axioms Chronology.intervals
```

## What the proofs say

| File | Result |
| --- | --- |
| [Reference](Bible/Reference.lean) | A valid address carries bounds for its book and chapter. Resolving its printed numbers recovers the original address. Two references with the same coordinates are equal. |
| [Blanks](Bible/Blanks.lean) | The edition contains 31,103 slots, of which 31,098 have text. The proof computes the number of blanks in every book. |
| [Concordance](Bible/Concordance.lean) | Every valid address occurs in the enumeration. A verse appears in a search exactly when it is nonblank and contains the specified consecutive characters. |
| [Openings](Bible/Openings.lean) | The 66 partial opening readings admit a common model. Haggai and Zechariah place their opening messages two months apart in the same regnal year. |
| [Formula](Bible/Formula.lean) | Every formula renders back to the exact source string. The scoped representation distinguishes reporting a claim from asserting it. |
| [Gospel](Bible/Gospel.lean) | John 3:16–18 yields an implication about belief and judgment. In Matthew 5:3–10 only the first and eighth blessings share the same promise under the given classification. |
| [Chronology](Bible/Chronology.lean) | Adding the ages in Genesis 5 and 7 as exact year offsets gives 1,656 years from Adam to the flood. The premises leave the calendar origin free. |
| [Ethics](Bible/Ethics.lean) | Exodus 20 and Deuteronomy 5 have four verbatim prohibitions in common. The selected obligations agree under a stated abstraction even where wording differs. The Golden Rule alone gives no guarantee of reciprocity. |
| [Argument](Bible/Argument.lean) | Jonah 3 distinguishes a report of an announcement from its fulfillment. In 1 Corinthians 15, verses 13, 14 and 17 alone permit a countermodel. Adding verse 20 yields the double negation of resurrection. |
| [SecondJohn](Bible/SecondJohn.lean) | The ordered sources equal the book's complete reference list. The model separates a request from compliance and hope from fulfillment. |

## Automatic formulas

`Bible.Surface.formula` assigns every reference a formula with an interpretation in Lean's `Prop`. Of the 31,103 entries, 18,426 have an outer connective or scope marker, 12,672 remain uninterpreted atoms and five are empty. The parser uses English phrases and punctuation. It does not recover every pronoun, quotation boundary, multi-verse sentence or logical scope. In particular “shall” may express a prediction, and conjunctions can join phrases smaller than clauses. A proposition is indexed by its verse to avoid identifying unrelated occurrences of the same words.

For Genesis 1:3 the proposed structure is a report conjoined with an assertion that there was light. The report does not entail the truth of its contents. For 1 Corinthians 15:13 the structure is an implication. The `paul_source` theorem verifies the exact text of the hand-specified parse, and `paul_inference` applies that implication. The satisfiability witness for the automatic theory is intentionally permissive. It tests the formal language, not theological consistency.

The offline reader embeds the Lean export. Its search is case-insensitive and displays the first 100 matches, while the Lean command uses exact case. Run `python3 reader.py` after a build to regenerate the reader. Run `lake env lean --run Export.lean` for a tab-separated list of references, outer formula kinds and readable formulas. The export also checks every unguarded parse for source preservation.

## How to read a formalization

A `Reading` contains a valid nonempty source and a proposed Lean proposition. The `atVerse` macro checks the citation at elaboration. For instance, the model of 1 Corinthians 15:13 uses

```lean
atVerse .b1CO 15 13 gives (¬t.resurrection → ¬t.christRaised)
```

`Entails Γ p` means that accepting all proposed readings in Γ implies p. It does not turn a verse into an axiom. In Ethics, accepting a list means satisfying the selected obligations. In Openings, the source is always 1:1 and the book indexes the interpretation directly. Its string labels name discourse roles, and the consistency witness is deliberately minimal. It does not enforce general chronological or kinship laws.

## Reproduce and audit

Run `bash check.sh` in a Git checkout with Python 3, Bash and Lean. It regenerates [Corpus.lean](Bible/Corpus.lean), checks for changes, builds the library, runs tests, reconstructs every source line from typed references, compares search results with fixed-string grep and checks invalid input. The data audit is an executable comparison. [Audit.lean](Audit.lean) checks transitive axiom dependencies of the 62 named theorems and generated theorem declarations under the Bible namespace. It allows only propext, Classical.choice and Quot.sound. The mathematical theorems use Lean's kernel with no project axioms, placeholders or native decision procedures.

The [verse-per-line archive](https://ebible.org/Scriptures/engwebp_vpl.zip) from eBible.org identifies this as the **World English Bible, Protestant edition**, 2020 stable text edition. The source contains verse text without the full edition's formatting and notes. The text is public domain. “World English Bible” is a trademark of eBible.org. The interpretations in this project are independent of the translation's publisher.

The pinned UTF-8 file has SHA-256 `a6df38da0fa7f92b7a5d249b14799dcfd583986db3fca0a3ab4c26857ca7d3f8`. Five blank rows in that file are preserved at Luke 17:36, Acts 8:37, Acts 15:34, Acts 24:7 and Romans 16:25. Verse numbering can differ between editions. For instance this source places the closing doxology of Romans at 14:24–26.
