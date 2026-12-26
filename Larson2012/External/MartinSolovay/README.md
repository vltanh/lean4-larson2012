# D. A. Martin and R. M. Solovay: trees for the complement of a weakly homogeneously Suslin set

**Source.** D. A. Martin and R. M. Solovay, *A basis theorem for Σ¹₃ sets of reals*, Annals of Mathematics 89 (1969), 138–159. This project did not have access to the article. The theorem and its attribution are as in the paper.

**What the paper uses.** Theorem 8.13: if `κ` is a cardinal and `A ⊆ ω^ω` is `κ`-weakly homogeneously Suslin, then `A` is `<κ`-universally Baire.

**Status: proved.** `IsWHomSuslin.isCompl` gives the trees for one partial order in `V_κ`. The paper's statement is `theorem8_13`.

## The proof

Let `T` be the weakly homogeneous tree for `A`. The first tree searches for a branch of `T`. The second tree, the Martin–Solovay tree, searches for functions that decrease almost everywhere along the measures of `T`. Let `x` be a real of an
extension by a partial order in `V_κ` that is not in the projection of the first tree. The section of `T` at `x` is then wellfounded, and its rank functions agree with functions of the ground model on sets of the measures, because the
partial order is small. These functions are a branch of the second tree (`IsWTree.isCompl`).
