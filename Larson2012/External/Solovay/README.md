# R. M. Solovay: regularity properties after the Levy collapse

**Source.** R. M. Solovay, *A model of set-theory in which every set of reals is Lebesgue measurable*, Annals of Mathematics 92 (1970), 1–56. This project did not have access to the article. The theorem is as in the paper, which states it for the Chang model.

**What the paper uses.** Theorem 6.1: if `κ` is a strongly inaccessible cardinal, then after forcing with `Col(ω, <κ)` every set of reals in the Chang model is Lebesgue measurable, and has the perfect set property and the property of Baire. The paper also says, without a proof, that the
Chang model need not satisfy the axiom of choice, and attributes this to Kunen. Here the failure of choice is derived from the same analysis of the Levy collapse.

**Status: proved.** `CollapseLike.lebMeas`, `CollapseLike.hasPSP` and `CollapseLike.hasBP`. The paper's statement is `theorem6_1`. The failure of choice is `CollapseLike.not_isZFC_chang` and `chang_not_choice`.

## The Lean statements and the source

| | The source | The Lean statement |
| --- | --- | --- |
| The model | the sets that are hereditarily definable from countable sequences of ordinals | the Chang model of the extension, whose elements are definable from such sequences |
| Lebesgue measurability | of sets of reals | of subsets of the Cantor space `2^ω`: some clopen sets approximate the set up to an arbitrarily small outer measure |

## The proofs

1. *Definitions* (`exists_definition`, `exists_decision`). A set of reals in the Chang model is defined from a parameter that belongs to an extension `W` by a small forcing notion. By the homogeneity of the collapse, a condition in `W` decides whether a real that is generic over `W` belongs to the set.
2. *The property of Baire.* The reals that are Cohen generic over `W` form a comeager set, because `W` has only countably many dense sets for Cohen forcing in the extension.
3. *The perfect set property.* If the set has an element that is not in `W`, then a name for it and a condition give a perfect tree of generic filters, whose reals are different and belong to the set.
4. *Lebesgue measurability.* The forcing notion consists of the trees of positive measure (random forcing). Almost every real is random over `W`. A maximal family of trees that decide the membership is exhausted, up to a small measure, by finitely many of them.
