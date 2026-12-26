# Q. Feng, M. Magidor, H. Woodin: trees and the property of Baire

**Source.** Q. Feng, M. Magidor and H. Woodin, *Universally Baire sets of reals*, in: Set Theory of the Continuum, Mathematical Sciences Research Institute Publications 26, Springer, 1992. This project did not have access to the article.

**What the formalization uses.** The paper cites this theorem for no proof. The formalization uses one direction, for one partial order, in the proof of Theorem 8.14 and for the finite cardinals in Remark 8.12: if two trees project to complements after forcing
with `ℙ`, then the preimage of their set under a name of a real has the property of Baire.

**Status: proved.** `exists_witBP_of_complProj`.

## The proof

A name is forced to be a branch of one of the two trees over the real. A filter that contains, for each `n`, a condition that decides the tree and the first `n` values of the branch reads off a branch over its real. These filters are a comeager set, and
on it the choice of the tree is decided by a condition of the filter.
