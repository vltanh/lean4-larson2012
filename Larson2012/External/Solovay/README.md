# R. M. Solovay: regularity properties after the Levy collapse

**Source.** R. M. Solovay, *A model of set-theory in which every set of reals is Lebesgue measurable*, Annals of Mathematics 92 (1970), 1–56. This project did not have access to the article. The theorem is as in the paper, which states it for the Chang model.

**What the paper uses.** Theorem 6.1: if `κ` is a strongly inaccessible cardinal, then after forcing with `Col(ω, <κ)` every set of reals in the Chang model is Lebesgue measurable, and has the perfect set property and the property of Baire. The paper also says, without a proof, that the
Chang model need not satisfy the axiom of choice, and attributes this to Kunen. Here the failure of choice is derived from the same analysis of the Levy collapse.

**Status: proved.** `CollapseLike.lebMeas`, `CollapseLike.hasPSP` and `CollapseLike.hasBP`. The paper's statement is `theorem6_1`. The failure of choice is `CollapseLike.not_isZFC_chang` and `chang_not_choice`.

## The Lean statement

- The sets of reals are the elements of the Chang model of the extension that are subsets of `ω^ω`, for the perfect set property and the property of Baire, and of the Cantor space `2^ω`, for Lebesgue measurability.
- `LebMeas`: clopen sets approximate the set up to an arbitrarily small outer measure. The binary expansion transfers this from `2^ω` to `[0, 1]`: it preserves the measure, it is injective outside a countable set, and it is definable without parameters.
- `HasPSP`: the set is countable, or it contains all branches of a perfect tree. `HasBP`: the symmetric difference of the set and some open set is meager.

## The proofs

1. *Definitions* (`CollapseLike.exists_definition`, `CollapseLike.exists_decision`). A set of reals in the Chang model is defined from a parameter that belongs to an extension `W` by a small forcing notion. The truth in the Chang model of a statement about elements of `W` is the same for all generic filters on the collapse, by the construction of the proof of Theorem 6.2 with a given condition in the filter (`CollapseLike.relP_iff`). So a condition in `W` decides whether a real that is generic over `W` belongs to the set.
2. *The property of Baire.* The reals that are Cohen generic over `W` form a comeager set, because `W` has only countably many dense sets for Cohen forcing in the extension.
3. *The perfect set property.* If the set has an element that is not in `W`, then a name for it and a condition give a perfect tree of generic filters, whose reals are different and belong to the set.
4. *Lebesgue measurability.* The forcing notion consists of the trees of positive measure (random forcing). Almost every real is random over `W`. The trees that decide the membership are dense, and finitely many of them have a union of nearly full measure (`exists_fins_full`).
