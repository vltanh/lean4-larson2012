# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the notes.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`). One sub-agent that read web pages for the account of the literature used Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, commit `0d03686`.
- Review: no person has reviewed the statements or the proofs. Sub-agents other than the writers (Claude Opus 5.6) checked the statements, the Challenge, the proofs, the findings and the account of the literature.

## First formalization (2026-12-26)

How it was made:

- The main session read the notes, made the inventory of the claims and citations, and chose the setting: an arbitrary model of first-order ZFC, with the package [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model).
- The main session wrote the definitions and the statements, section by section, and the table of the results that each proof of the paper cites. Two sub-agents compared the statements with the paper.
- Sub-agents wrote the proofs, each on a branch of its own: the clubs and the tower, the generic ultrapower, completely Jónsson cardinals, semi-proper sets and Theorem 3.10, the forcing applications, factoring, the Chang model with Solovay's theorem, sharps, homogeneously Suslin sets, and universally Baire sets. The main session read and merged the branches. The literal readings of several exercises and remarks turned out to be false during this work, and the statements were corrected by documented decisions.
- One sub-agent wrote the Challenge and the Solution. Two reviews compared the Challenge with the paper.
- Other sub-agents compared the proofs with the paper's arguments. After their reports several proofs were written again, because they departed from the paper without need: Lemma 1.11(4), Remark 2.6, Theorem 3.10, Remark 6.4, the last claims of Section 8, and the comparison of the sharps in Section 7. A review of that last proof also showed that completely Jónsson cardinals are preserved by small forcing, which removed the need for a different argument in the extension.
- One sub-agent separated the general mathematics in `Basic/` from the library of the paper.
- The main session wrote the report, with a search of the literature. Sub-agents checked the findings and the account of the literature.
- The main session ran the build, the audit, the route check and Comparator on the final commits.

Figures, from the start to the commit `ff26656`, which completes the library and the documents:

| | |
| --- | --- |
| Elapsed time | 5.1 h |
| Sub-agents | 44, at most 15 at once |
| Working time of the sub-agents, summed | 24.4 h |
| Tool calls | 5,884 by sub-agents, 811 by the main session |
| Tokens of the sub-agents | 9.75M output, 42.10M input, 839M cache reads |
| Tokens of the main session | 0.98M output, 4.36M input, 114M cache reads |
| Model calls | Claude Opus 5.6: 4,615; Claude Haiku 5.5: 3 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after that commit: the last checks and the publication.
