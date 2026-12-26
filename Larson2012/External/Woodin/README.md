# W. H. Woodin: weakly homogeneously Suslin sets and tree production

**Sources.**

- J. R. Steel, *The derived model theorem*, version of May 29, 2008: Theorem 3.1, and Lemma 4.1 and Theorem 4.2. All three are presented there as results of Woodin.
- W. H. Woodin, *The Axiom of Determinacy, Forcing Axioms, and the Nonstationary Ideal*, Section 2.2. This project did not have access to the book, and cites it through the library SetModel.

**What the paper uses.**

- Theorem 8.14: if trees `S` and `T` project to complements in the extensions by the countable tower `ℚ_{<δ}`, for a Woodin cardinal `δ`, then `p[S]` is `<δ`-weakly homogeneously Suslin.
- Theorem 8.15, the Tree Production Lemma.

**Status: proved.** `isWHomSuslinLt_of_complProj` and `exists_trees_of_correct`. The paper's statements are `theorem8_14` and `theorem8_15`.

## The Lean statements and the source

| | The source | The Lean statement |
| --- | --- | --- |
| The partial orders in 8.14 | all partial orders of size at most `δ` in the statement; the proof uses only the countable tower | the countable tower, as in the paper |
| The hypothesis of 8.15 | one formula, with generic absoluteness and correctness for the tower | the two formulas of the paper, `φ` in the generic ultrapower and `ψ` in `V[r]` |
| The countable tower | | the paper's `ℚ_{<δ}`; the library SetModel has another form, and `isDenseEmb_towF_towerQ` connects them |

## The proofs

1. *Theorem 8.14.* The trees give the property of Baire for the preimages of `p[S]` under names of reals (`exists_witBP_of_complProj`). A capturing argument then finds countably many measures that are enough for `p[S]` (`exists_countable_system_of_witBP`), and
   these give the weakly homogeneous tree. The proof is not that of Steel, who finds the countable set of measures in the generic ultrapower.
2. *Theorem 8.15.* If the formula is correct for the countable tower, then the countable sets that are missed by the formula or by its negation are not stationary (`not_isStat_missN_of_correct`). Two trees that search for countable sets that are not
   missed project to complements. In place of such sets, the trees of the source search for a real that codes a submodel.
