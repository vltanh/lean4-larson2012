module

public import Larson2012.Sharps.Hulls.GenericSharps
public import Larson2012.Sharps.Hulls.StretchedModels

/-!
# The theory of a generic set of constants in larger models (Section 7)

Let `U` be a model of ZFC that is a transitive class of the model `N`, and let `A'` be a set of
constants of `U` that is given by a generic filter over the models `L_β(A)`, as in
`IsGenOver.Data`. If the theory `S` for `A` is also a theory with models `Γ(S, α)` in `N`, then the
theory for `A'` in `U` is the theory for `A'` in `N` (`IsGenOver.Data.isEMTheory_map`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

namespace IsGenOver

variable {U N : Type u} [L.Structure U] [L.Structure N]

/-- The conditions on the filter are absolute. -/
theorem map [IsZF U] [IsZF N] (E : EndEmb U N) {A v P R g : U} (h : IsGenOver A v P R g)
    (hB : IsPowBase (E A) (E v)) : IsGenOver (E A) (E v) (E P) (E R) (E g) where
  base := hB
  memP := by rw [← E.map_omega, ← E.map_union]; exact E.mem_iff.2 h.memP
  memR := by rw [← E.map_omega, ← E.map_union]; exact E.mem_iff.2 h.memR
  poset := E.isPoset_iff.2 h.poset
  sub q hq := by
    obtain ⟨q, hq', rfl⟩ := E.mem_map.1 hq
    exact E.mem_iff.2 (h.sub q hq')
  up p q hp hpq := by
    obtain ⟨p, hp', rfl⟩ := E.mem_map.1 hp
    obtain ⟨q, hq, rfl⟩ := E.mem_map.1 hpq.2.1
    exact E.mem_iff.2 (h.up p q hp' (E.le_iff.1 hpq))
  dir p q hp hq := by
    obtain ⟨p, hp', rfl⟩ := E.mem_map.1 hp
    obtain ⟨q, hq', rfl⟩ := E.mem_map.1 hq
    obtain ⟨r, hr, h1, h2⟩ := h.dir p q hp' hq'
    exact ⟨E r, E.mem_iff.2 hr, E.le_iff.2 h1, E.le_iff.2 h2⟩
  meets D hD hDP hd := by
    rw [← E.map_omega, ← E.map_union] at hD
    obtain ⟨D, hD', rfl⟩ := E.mem_map.1 hD
    obtain ⟨d, hdD, hdg⟩ := h.meets D hD' (E.subset_iff.1 hDP) fun p hp => by
      obtain ⟨d, hdD, h1⟩ := hd (E p) (E.mem_iff.2 hp)
      obtain ⟨d, hdD', rfl⟩ := E.mem_map.1 hdD
      exact ⟨d, hdD', E.le_iff.1 h1⟩
    exact ⟨E d, E.mem_iff.2 hdD, E.mem_iff.2 hdg⟩

/-- **The theory of a generic set of constants is absolute** between `U` and a larger model `N`, if
the theory for the set `A` of the ground model is one in both models. -/
theorem Data.isEMTheory_map [IsZFC U] [IsZFC N] (E : EndEmb U N)
    {r : ∀ B : ZModel.{u}, B → B → B} {A A' v P R g w S κ I : U}
    (h : Data r A A' v P R g w S κ I) (hB : IsPowBase (E A) (E v)) (hS : IsEMTheory (E A) (E S))
    (hB' : IsBase (E A')) {μ : N} (hμ : IsInacc μ) (hA : E A ∈ Vs μ) (hA' : E A' ∈ Vs μ) :
    IsEMTheory (E A') (E (emTh A' κ I)) := by
  obtain ⟨β, J, hJ, hot⟩ := hS.2 μ hμ.1.1.1
  obtain rfl := hJ.height_eq hB.isBase.notMem hμ.1.isCard (hμ.sizeLt_of_mem hA) hμ.2.1 hot
  -- the data for the images
  have hD : Data r (E A) (E A') (E v) (E P) (E R) (E g) (E w) (E S) β J :=
    ⟨h.gen.map E hB, h.fn, by rw [← E.map_omega, ← E.map_union]; exact E.mem_iff.2 h.param,
      by rw [← h.fn.map E, h.eq], fun y hy => by
        obtain ⟨y, hy', rfl⟩ := E.mem_map.1 hy
        obtain ⟨τ, hτ, rfl⟩ := h.names y hy'
        exact ⟨E τ, E.mem_iff.2 hτ, E.map_ev _ _⟩, hB', hμ, hA', hJ, hot⟩
  suffices h1 : ∀ z, z ∈ sentences (E A') → (z ∈ emTh (E A') β J ↔ z ∈ E (emTh A' κ I)) by
    have h2 : emTh (E A') β J = E (emTh A' κ I) := ext fun z =>
      ⟨fun hz => (h1 z (emTh_subset _ _ _ z hz)).1 hz, fun hz => (h1 z (E.map_sentences A' ▸
        E.subset_iff.2 (emTh_subset _ _ _) z hz)).2 hz⟩
    exact h2 ▸ hD.isEMTheory
  intro z hz
  rw [← E.map_sentences] at hz
  obtain ⟨z, hz', rfl⟩ := E.mem_map.1 hz
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz'
  obtain ⟨M, hM, hpM⟩ := exists_mem_FinSeq_union hp
  obtain ⟨q, hq, rfl⟩ := h.exists_names hM hpM
  obtain ⟨e, he, -⟩ := (isIncr_empty I).exists_extend h.model.isOrd_mem h.isLim_ot empty_mem_omega
    (succ_mem_omega hM) fun z hz => (notMem_empty z hz).elim
  have hq' : E q ∈ FinSeq (E A ∪ omega) := by
    rw [← E.map_omega, ← E.map_union, ← E.map_FinSeq]; exact E.mem_iff.2 hq
  have hpM' : valSeq (E g) (E q) ∈ FinSeq (E A' ∪ E M) := by
    rw [← E.map_valSeq, ← E.map_union, ← E.map_FinSeq]; exact E.mem_iff.2 hpM
  rw [E.map_opair, E.map_valSeq, hD.mem_emTh_iff (E.map_omega ▸ E.mem_iff.2 hM)
    (E.map_Vs_omega ▸ E.mem_iff.2 hc) hq' hpM' (E.isEM_iff.2 h.model) (e' := E e)
      (by rw [← E.map_succ]; exact E.isIncr_iff.2 he), ← E.map_valSeq, ← E.map_opair c q,
    ← E.map_opair c (valSeq g q), E.mem_iff, h.mem_emTh_iff hM hc hq hpM h.model he]
  exact (absProp_truthAt h.fn).iff E _ _ _ _

end IsGenOver

end Larson2012
