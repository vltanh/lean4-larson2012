# D. A. Martin and J. R. Steel: complements of weakly homogeneously Suslin sets

**Sources.**

- D. A. Martin and J. R. Steel, *A proof of projective determinacy*, Journal of the American Mathematical Society 2 (1989), 71–125.
- I. Neeman, *Determinacy in L(ℝ)*, in: Handbook of Set Theory, Springer, 2010, 1877–1950, Section 5.

**What the paper uses.** Theorem 8.9: if `δ` is a Woodin cardinal and `A ⊆ ω^ω` is weakly homogeneously Suslin, then the complement of `A` is `<δ`-homogeneously Suslin.

**Status: proved.** `IsWHomSuslin.isHomSuslinLt_compl`. The paper's statement is `theorem8_9`.

## The Lean statement and the source

The hypothesis of the paper is too weak, and the Lean theorem has the hypothesis of the source: `A` is `δ⁺`-weakly homogeneously Suslin. The docstring of `theorem8_9` explains why the printed form fails.

## The proof

The proof follows Neeman's Section 5. The construction of the homogeneous tree for the complement, with extenders for the Woodin cardinal, is `SetModel.exists_homSys` in the library SetModel. The files here connect it to the paper's
definitions: `exists_homSys_compl_of_measures` allows the measures to live on any set of finite sequences, because the set `Z` of the paper's Definition 8.6 can have any size.
