# When Three Marks Multiply — research draft

A sequel to [Decidability of Conjugacy for Countable Sofic Shifts and the Sharp Fibonacci Bound for Counter Systems](../../papers/countable-sofic-shifts-and-vass-fibonacci-bound/Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.pdf), with Jason Gray's foundational source text and a research continuation by OpenAI Codex. Draft for review; written proofs and finite computational examples, not a Lean formalization or an independent verification.

- [Original draft PDF](Eidetics-When-Three-Marks-Multiply.pdf)
- [LaTeX source](edition/three.tex)

## Scope and headline statements

Theorem 8.1 gives a fixed binary countable sofic target and an effective family of binary countable sofic sources, all of Cantor–Bendixson rank four, for which existence of a factor (onto local rule) is computably enumerable complete. Every successful map has exactly two lifts over each orbit in a fixed finite list of nonperiodic orbits in the second derivative, and exactly one lift elsewhere. No fibre distribution is assumed in the decision problem.

Theorem 5.1 gives a different family for each fixed q ≥ 2 in which an onto rule of bound q + 1 always exists, no local rule has smaller bound than q, and deciding whether q suffices is computably enumerable complete. Theorem 13.1 concerns existence of a pre-injective local rule; in that reduction every successful pre-injective rule is onto. Theorem 14.1 makes recognition of the Myhill property co-c.e. complete, even under the stated promises on endomorphisms and retractions.

These negative results supplement Theorem 7.12 of the predecessor, which gives decision through rank three. They do not contradict decidability of conjugacy of systems. The stronger conjugacy-class counting claims (including Theorem 12.1) use the cited OpenAI single-fold representation theorem; the ordinary factor undecidability reduction instead uses the classical DPRM theorem. The original draft distinguishes these hypotheses and the earlier prescribed-distribution construction.

## Reproduction

The PDF is the existing draft reading copy. The source includes the manuscript sections, style and only the cited bibliography entries (assembled into a tracked file); build from `edition/` with a standard TeX Live distribution and `latexmk -pdf -halt-on-error three.tex` or repeated pdfLaTeX passes.

The finite construction examples include Python source and archived reports. Python 3.10+, SymPy 1.14 and z3-solver are needed for the tests. From this directory:

```sh
python3 checks/three_marks.py
python3 checks/pair_readings.py
python3 checks/reading_graphs.py
```

The tests check finite examples, not the universal reductions. Archived reports reflect the original computation; no fresh replay is asserted in this release. The predecessor's Lean library does not formalize this draft.
