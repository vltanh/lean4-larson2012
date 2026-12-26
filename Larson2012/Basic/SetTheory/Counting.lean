module

public import Larson2012.Basic.SetTheory.CountingField
public import Larson2012.Basic.SetTheory.FiniteSizes

/-!
# Counting finite sets in an ordered field

The natural numbers of a model `V` of ZF embed into an ordered field `K`. So the finite sets of `V`
have a size in `K` (`exists_isCount`): the size of a disjoint union is the sum, the size of a
product is the product, and there is an injection of `V` from `s` to `t` if and only if the size of
`s` is at most the size of `t`. This allows calculations in an ordered field with the finite sets of
a model whose natural numbers may be nonstandard.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### The size in an ordered field -/

section Count

variable {K : Type*} [Field K] [LinearOrder K]

/-- The function `c` gives the sizes of the finite sets of `V` in the ordered field `K`. -/
structure IsCount (c : V → K) : Prop where
  empty : c ∅ = 0
  singleton : ∀ x, c (upair x x) = 1
  union : ∀ {s t}, IsFin s → IsFin t → (∀ z, z ∈ t → z ∉ s) → c (s ∪ t) = c s + c t
  prod : ∀ {s t}, IsFin s → IsFin t → c (prod s t) = c s * c t
  le_iff : ∀ {s t}, IsFin s → IsFin t → (c s ≤ c t ↔ s ≼ᶜ t)

namespace IsCount

variable {c : V → K} (hc : IsCount c)

include hc

theorem mono {s t : V} (ht : IsFin t) (h : s ⊆ t) : c s ≤ c t :=
  (hc.le_iff (ht.subset h) ht).2 (leC_of_subset h)

theorem nonneg {s : V} (hs : IsFin s) : 0 ≤ c s :=
  hc.empty ▸ hc.mono hs fun z hz => (notMem_empty z hz).elim

theorem equ {s t : V} (hs : IsFin s) (ht : IsFin t) (h : Equ s t) : c s = c t :=
  le_antisymm ((hc.le_iff hs ht).2 h.1) ((hc.le_iff ht hs).2 h.2)

theorem add_sdiff {s t : V} (ht : IsFin t) (h : s ⊆ t) : c s + c (t \ s) = c t := by
  have h1 : t \ s ⊆ t := fun z hz => (mem_sdiff.1 hz).1
  rw [← hc.union (ht.subset h) (ht.subset h1) fun z hz => (mem_sdiff.1 hz).2]
  refine congrArg c (ext fun z => ?_)
  rw [mem_union, mem_sdiff]
  by_cases hz : z ∈ s
  · simp [hz, h z hz]
  · simp [hz]

variable [IsStrictOrderedRing K]

theorem union_le {s t : V} (hs : IsFin s) (ht : IsFin t) : c (s ∪ t) ≤ c s + c t := by
  have h1 : t \ s ⊆ t := fun z hz => (mem_sdiff.1 hz).1
  rw [show s ∪ t = s ∪ (t \ s) from ext fun z => by
    rw [mem_union, mem_union, mem_sdiff]; tauto,
    hc.union hs (ht.subset h1) fun z hz => (mem_sdiff.1 hz).2]
  exact add_le_add_right (hc.mono ht h1) _

theorem pos {s x : V} (hs : IsFin s) (hx : x ∈ s) : 0 < c s := by
  have h := hc.mono hs (s := upair x x) fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hx
  rw [hc.singleton] at h
  exact lt_of_lt_of_le one_pos h

omit [IsStrictOrderedRing K] in
theorem two : c (succ (succ (∅ : V))) = 2 := by
  have h : ∀ {x : V}, x ∈ (omega : V) → c (succ x) = c x + 1 := fun {x} hx => by
    rw [succ_eq_union, hc.union (isFin_of_mem_omega hx) (isFin_singleton x), hc.singleton]
    intro z hz h
    rw [mem_upair, or_self] at hz; exact mem_irrefl x (hz ▸ h)
  rw [h (succ_mem_omega empty_mem_omega), h empty_mem_omega, hc.empty]; norm_num

end IsCount

end Count

variable (V) in
/-- **The size of the finite sets of `V`** in an ordered field. -/
theorem exists_isCount : ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K)
    (_ : IsStrictOrderedRing K) (c : V → K), IsCount c := by
  classical
  obtain ⟨K, _, _, _, ι, hι, hι0⟩ := exists_orderedField (NatOf V)
    (fun _ _ h => NatOf.eq_zero_of_add h) NatOf.exists_add
  let c : V → K := fun s => if h : ∃ m, m ∈ (omega : V) ∧ Equ s m then
    ι (⟨h.choose, h.choose_spec.1⟩ : NatOf V) else 0
  have hc : ∀ {s m}, (hm : m ∈ (omega : V)) → Equ s m → c s = ι (⟨m, hm⟩ : NatOf V) :=
      fun {s m} hm h => by
    have h1 : ∃ m, m ∈ (omega : V) ∧ Equ s m := ⟨m, hm, h⟩
    have h2 := eq_of_equ h1.choose_spec.1 hm (h1.choose_spec.2.symm.trans h)
    exact (dite_eq_left h1).trans (congrArg ι (Subtype.ext h2))
  have hle : ∀ {a b : NatOf V}, ι a ≤ ι b ↔ a.1 ≼ᶜ b.1 := fun {a b} => by
    obtain ⟨d, h | h⟩ := NatOf.exists_add a b
    · subst h
      refine ⟨fun _ => leC_of_subset (subset_addN _ _), fun _ => ?_⟩
      rw [map_add]; exact le_add_of_nonneg_right (hι0 d)
    · subst h
      by_cases hd : d = 0
      · rw [hd, add_zero]; exact ⟨fun _ => .refl _, fun _ => le_rfl⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [map_add] at h
          exact (hd (hι ((le_antisymm (by simpa using h) (hι0 d)).trans (map_zero ι).symm))).elim
        · refine (not_succ_leC b.2 (LeC.trans (leC_of_subset ?_) h)).elim
          have h1 : ∃ j, j ∈ (omega : V) ∧ d.1 = succ j := (omega_cases d.2).resolve_left
            fun h => hd (Subtype.ext h)
          obtain ⟨j, hj', hj⟩ := h1
          change succ b.1 ⊆ addN b.1 d.1
          rw [hj, addN_succ]
          have h2 := isOrd_of_mem_omega (addN_mem b.2 hj')
          have h3 := ((isOrd_of_mem_omega b.2).subset_iff h2).1 (subset_addN _ _)
          exact fun z hz => mem_succ.2 ((mem_succ.1 hz).elim (fun h => .inl (subset_addN _ _ _ h))
            fun h => h ▸ h3)
  have hadd : ∀ a b : NatOf V, ι (a + b) = ι a + ι b := map_add ι
  have hmul : ∀ a b : NatOf V, ι (a * b) = ι a * ι b := map_mul ι
  refine ⟨K, inferInstance, inferInstance, inferInstance, c, ?_, fun x => ?_,
    fun {s t} hs ht hd => ?_, fun {s t} hs ht => ?_, fun {s t} hs ht => ?_⟩
  · exact (hc empty_mem_omega (.refl _)).trans (map_zero ι)
  · refine (hc (succ_mem_omega empty_mem_omega) ?_).trans (map_one ι)
    rw [succ_eq_union, show (∅ : V) ∪ upair ∅ ∅ = upair ∅ ∅ from ext fun z => by simp]
    exact equ_singleton x ∅
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2, h3⟩ := equ_union_addN h1 ht hd
    rw [hc hk h1, hc hm h2, hc (addN_mem hk hm) h3]
    exact hadd ⟨k, hk⟩ ⟨m, hm⟩
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2, h3⟩ := equ_prod_mulN hk h1 hs ht
    rw [hc hk h1, hc hm h2, hc (mulN_mem hk hm) h3]
    exact hmul ⟨k, hk⟩ ⟨m, hm⟩
  · obtain ⟨k, hk, h1⟩ := exists_equ hs
    obtain ⟨m, hm, h2⟩ := exists_equ ht
    rw [hc hk h1, hc hm h2]
    refine (hle (a := ⟨k, hk⟩) (b := ⟨m, hm⟩)).trans ?_
    exact ⟨fun h => h1.1.trans (h.trans h2.2), fun h => h1.2.trans (h.trans h2.1)⟩

end SetModel
