# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code in the VS Code extension, version 2.1.358, one session, with the model Claude
  Opus 5.6 (`claude-opus-5-6`) for the main session and for the sub-agents that proved results and checked the
  work. One sub-agent that read a web page used Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.3.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus 5.6)
  checked the statements, the proofs, the findings and the report against the pages of the paper, and the
  report's account of the literature against the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the pages of the paper as images, since it exists only as a scan, and wrote the inventory of its
  claims, the definitions and the statements. In the inventory it found that Theorem 1 fails at some populations, and
  it computed a counterexample exactly before stating the corrected theorem.
- An independent sub-agent checked the statements against the paper. It found no false statement, and asked for
  corrections: the empty population, an identity for the size of the sample, the estimators of the numbers of pairs, and
  docstrings. The main session made them.
- Four sub-agents proved results in parallel: the constructions for Theorem 3 and the sizes of relationships; the
  pairs observed in the first stage, samples with two stages and other relationships; random choices, exact
  formulas; and their limits, with samples of fixed size. The main session proved the rest, Theorem 1 among it.
- Another sub-agent compared the proofs with the arguments of the paper and of Blackwell's article. It found one departure
  that the error in Theorem 1 forces, and two that were not necessary. The main session replaced these two by the
  paper's arguments.
- Two sub-agents checked the documents. One recomputed the findings and compared the report, the README and the
  metadata with the paper and the Lean code. It confirmed the counterexample, and corrected overstatements, places and
  missing entries, among them the exceptions for the estimator of the variance, which the main session then proved in
  Lean. The other checked the account of the literature and the open directions, and corrected both.
- The main session ran the audit of the axioms, the route check, Comparator, and Palomar's checks of the metadata
  and of the sources, and wrote the documents.

Figures, from the start, 2026-12-26 07:16 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-26 08:58 (UTC−08:00), from the session transcript:

- elapsed time: 1.70 h;
- sub-agents: 10, at most 5 running at once, 1.6 h of work in all. One of the ten did not work on this
  repository;
- sub-agents: 483 tool calls; tokens: 0.62M output, 2.53M input, 33M cache reads;
- main session: 431 tool calls; tokens: 0.68M output, 2.29M input, 53M cache reads;
- model calls: `claude-opus-5-6`, 242 by the main session and 213 by the sub-agents; `claude-haiku-5-5`, 2 by
  the sub-agent that read a web page.
