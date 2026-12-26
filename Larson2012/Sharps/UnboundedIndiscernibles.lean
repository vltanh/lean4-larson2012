module

public import Larson2012.Sharps.MeasureIndiscernibles

/-!
# Remarkable indiscernibles from an unbounded set of indiscernibles (Section 7)

Let `κ` be an uncountable regular cardinal, and let `I` be an unbounded subset of `κ` that consists
of indiscernibles for `L_κ(A)` over the elements of `A`. Then there is an unbounded set of
remarkable indiscernibles (`exists_isRem_of_isUnbInd`), and `A^#` exists if `A` is the set of the
reals of `L(A)` and `L_κ(A)` is a model of ZF (`exists_isEMTheory_of_indiscernibles`). Therefore
the remarkability in the definition of `A^#` (`IsEM`) does not make it stronger than the existence
of indiscernibles.

The proof is the argument of Silver: among the unbounded sets `J` of indiscernibles, choose one with
the least possible element `ι ∈ J` such that the order type of `J ∩ ι` is a limit ordinal. If `J` is
not remarkable, then a formula defines from the increasing sequences `w` that extend a fixed
sequence `a` an ordinal `t(w)` below the next element of `w`, and `t(w)` changes if the part of `w`
above `a` is replaced by a larger one. The values cannot decrease. If they increase, then the values
`t(w)`, for the sequences `w` of a chain, form an unbounded set of indiscernibles with a smaller
element of this kind.

* `IsBelow N m w w'`: the sequences `w` and `w'` agree below `m`, and all values of `w` are less
  than the value of `w'` at `m`.
* `exists_cor_of_isBelow`: a set of pairs of sequences that preserves this relation gives an
  elementary correspondence that contains the pairs of the elements defined by a formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Blocks of indiscernibles -/

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A E J N S e i j m u w w' ι κ : V}

theorem IsIncr.mem_iff (hN : IsOrd N) (hw : IsIncr w N S) (hi : i ∈ N) (hj : j ∈ N) :
    app w i ∈ app w j ↔ i ∈ j := by
  refine ⟨fun h => ?_, hw.2 i j hj⟩
  rcases (hN.mem hi).trichotomy (hN.mem hj) with h1 | rfl | h1
  · exact h1
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (hw.2 j i hi h1)).elim

/-- The sequences `w` and `w'` agree below `m`, and all values of `w` are less than `w'(m)`. -/
def IsBelow (N m w w' : V) : Prop :=
  (∀ i, i ∈ m → app w i = app w' i) ∧ ∀ i, i ∈ N → app w i ∈ app w' m

@[defn] protected theorem DP.isBelow {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsBelow (f c) (g c) (h c) (k c) := by
  unfold Larson2012.IsBelow; prove_def

theorem IsBelow.lt_of_notMem (h : IsBelow N m w w') (hS : ∀ a, a ∈ S → IsOrd a) (hN : IsOrd N)
    (hm : m ∈ N) (hw' : IsIncr w' N S) (hi : i ∈ N) (hj : j ∈ N) (hjm : j ∉ m) :
    app w i ∈ app w' j := by
  have h1 := h.2 i hi
  rcases (hN.mem hm).trichotomy (hN.mem hj) with h2 | rfl | h2
  · exact (hS _ (hw'.1.app_mem hj)).trans h1 (hw'.2 m j hj h2)
  · exact h1
  · exact (hjm h2).elim

theorem IsBelow.lt_iff (h : IsBelow N m w w') (hS : ∀ a, a ∈ S → IsOrd a) (hN : IsOrd N)
    (hm : m ∈ N) (hw : IsIncr w N S) (hw' : IsIncr w' N S) (hi : i ∈ N) (hj : j ∈ N) :
    app w i ∈ app w' j ↔ j ∉ m ∨ i ∈ j := by
  by_cases hjm : j ∈ m
  · rw [← h.1 j hjm, hw.mem_iff hN hi hj]
    exact ⟨.inr, fun h' => h'.resolve_left (not_not.2 hjm)⟩
  · exact iff_of_true (h.lt_of_notMem hS hN hm hw' hi hj hjm) (.inl hjm)

theorem IsBelow.gt_iff (h : IsBelow N m w w') (hS : ∀ a, a ∈ S → IsOrd a) (hN : IsOrd N)
    (hm : m ∈ N) (hw : IsIncr w N S) (hw' : IsIncr w' N S) (hi : i ∈ N) (hj : j ∈ N) :
    app w' i ∈ app w j ↔ i ∈ m ∧ i ∈ j := by
  by_cases him : i ∈ m
  · rw [← h.1 i him, hw.mem_iff hN hi hj]
    exact ⟨fun h' => ⟨him, h'⟩, fun h' => h'.2⟩
  · exact iff_of_false (mem_asymm (h.lt_of_notMem hS hN hm hw' hj hi him)) fun h' => him h'.1

theorem IsBelow.trans (h : IsBelow N m w w') (hS : ∀ a, a ∈ S → IsOrd a) (hm : m ∈ N)
    (hu : IsIncr u N S) (h' : IsBelow N m w' u) : IsBelow N m w u :=
  ⟨fun i hi => (h.1 i hi).trans (h'.1 i hi), fun i hi =>
    (hS _ (hu.1.app_mem hm)).trans (h.2 i hi) (h'.2 m hm)⟩

/-- The pairs of the values of the pairs of sequences in `E`. -/
noncomputable def valPairs (J N E : V) : V := sep (prod J J) fun z => ∃ w w' i, opair w w' ∈ E ∧
  i ∈ N ∧ z = opair (app w i) (app w' i)

/-- **Blocks of indiscernibles.** Let `E` be a set of pairs of increasing sequences of
indiscernibles, such that the first and the second entries are in the same way below each other.
Then an elementary correspondence contains the pairs of the values of the two sequences of a pair in
`E`, and the pairs of the elements that a formula defines from the two sequences. -/
theorem exists_cor_of_isBelow (hκ : IsOrd κ) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hJ : J ⊆ κ)
    (hI : IsInd A κ J) (hN : N ∈ (omega : V)) (hm : m ∈ N)
    (hE : ∀ w w', opair w w' ∈ E → IsIncr w N J ∧ IsIncr w' N J)
    (h : ∀ w w' v v', opair w w' ∈ E → opair v v' ∈ E → (w = v ∧ w' = v') ∨
      (IsBelow N m w v ∧ IsBelow N m w' v') ∨ (IsBelow N m v w ∧ IsBelow N m v' w')) :
    ∃ ρ, Cor (Lv A κ) (Lv A κ) ρ ∧ idR A ⊆ ρ ∧ ∀ w w', opair w w' ∈ E →
      (∀ i, i ∈ N → opair (app w i) (app w' i) ∈ ρ) ∧ ∀ c p x, c ∈ Vs (omega : V) →
        p ∈ FinSeq (A ∪ N) → DefBy (Lv A κ) c (interp w p) x →
          ∃ x', DefBy (Lv A κ) c (interp w' p) x' ∧ opair x x' ∈ ρ := by
  have hNO := isOrd_of_mem_omega hN
  have hS : ∀ a, a ∈ J → IsOrd a := fun a ha => hκ.mem (hJ a ha)
  have hσ : valPairs J N E ⊆ prod J J := fun z hz => ((mem_sep (by prove_def)).1 hz).1
  have hP : PresMem (valPairs J N E) := fun x x' y y' hx hy => by
    obtain ⟨-, w, w', i, hw, hi, h1⟩ := (mem_sep (by prove_def)).1 hx
    obtain ⟨-, v, v', j, hv, hj, h2⟩ := (mem_sep (by prove_def)).1 hy
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    obtain ⟨h3, h4⟩ := hE w w' hw
    obtain ⟨h5, h6⟩ := hE v v' hv
    rcases h w w' v v' hw hv with ⟨rfl, rfl⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [h3.mem_iff hNO hi hj, h4.mem_iff hNO hi hj]
    · rw [h7.lt_iff hS hNO hm h3 h5 hi hj, h8.lt_iff hS hNO hm h4 h6 hi hj]
    · rw [h7.gt_iff hS hNO hm h5 h3 hi hj, h8.gt_iff hS hNO hm h6 h4 hi hj]
  have hC := hI.cor hκ hJ hA hσ hP
  refine ⟨_, hC.corCl, Subset.trans (fun z hz => mem_union.2 (.inl hz)) hC.subset_corCl,
    fun w w' hw => ?_⟩
  obtain ⟨h1, h2⟩ := hE w w' hw
  have hv : ∀ i, i ∈ N → opair (app w i) (app w' i) ∈ valPairs J N E := fun i hi => by
    rw [valPairs, mem_sep]
    exact ⟨opair_mem_prod.2 ⟨h1.1.app_mem hi, h2.1.app_mem hi⟩, w, w', i, hw, hi, rfl⟩
  refine ⟨fun i hi => hC.subset_corCl _ (mem_union.2 (.inr (hv i hi))), fun c p x hc hp hx => ?_⟩
  obtain ⟨q, hq, h3, h4⟩ := exists_interp_eq hA (fun z hz => mem_union.2 (.inl hz)) hN
    (fun i hi => mem_union.2 (.inr (hv i hi))) hp
  obtain ⟨x', h5, h6⟩ := hC.exists_image hc hq (h3.symm ▸ hx)
  exact ⟨x', h4 ▸ h5, h6⟩

/-- An increasing sequence can be changed from the index `m` on, to have a given value at `m`. -/
theorem IsIncr.exists_block (hS : ∀ a, a ∈ S → IsOrd a) (hl : IsLim (ot S)) (hN : N ∈ (omega : V))
    (hm : m ∈ N) (he : IsIncr e N S) (hι : ι ∈ S) (h : ∀ i, i ∈ m → app e i ∈ ι) :
    ∃ w, IsIncr w N S ∧ (∀ i, i ∈ m → app w i = app e i) ∧ app w m = ι := by
  have hNO := isOrd_of_mem_omega hN
  have hmω := isOrd_omega.trans hm hN
  obtain ⟨h1, h2⟩ := he.rst_of hNO (.inl hm)
  have h3 := h1.snoc_of hmω hι fun i hi => by rw [h2 i hi]; exact h i hi
  obtain ⟨w, hw, h4⟩ := h3.exists_extend hS hl (succ_mem_omega hmω) hN fun z hz =>
    (mem_succ.1 hz).elim (hNO.1 _ hm z) (· ▸ hm)
  refine ⟨w, hw, fun i hi => ?_, ?_⟩
  · rw [h4 i (mem_succ.2 (.inl hi)), app_snoc_of_mem h1.1 hι hi, h2 i hi]
  · rw [h4 m (mem_succ.2 (.inr rfl)), app_snoc_last h1.1 hι]

end ZF

/-! ### A chain of blocks -/

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {A I J N c m p t ι₀ κ : V}

/-- Let `J` be an unbounded subset of the regular cardinal `κ > ω`, and let `ι₀ ∈ J` be such that
the order type of `J ∩ ι₀` is a limit ordinal. Then a set `C` of increasing sequences of length `N`
from `J` is linearly ordered by `IsBelow`, contains a sequence `w₀` with `w₀(m) = ι₀` that is a
limit in this order, and has a subset of the order type `κ`. -/
theorem exists_chain (hκ : IsReg κ) (hω : omega ∈ κ) (hJ : J ⊆ κ)
    (hu : ∀ ξ, ξ ∈ κ → ∃ ι, ι ∈ J ∧ ξ ∈ ι) (hι₀ : ι₀ ∈ J) (hl₀ : IsLim (ot (J ∩ ι₀)))
    (hN : N ∈ (omega : V)) (hm : m ∈ N) : ∃ C w₀ g, w₀ ∈ C ∧ app w₀ m = ι₀ ∧
      (∀ w, w ∈ C → IsIncr w N J) ∧
      (∀ w v, w ∈ C → v ∈ C → w = v ∨ IsBelow N m w v ∨ IsBelow N m v w) ∧
      (∃ w, w ∈ C ∧ IsBelow N m w w₀) ∧
      (∀ w, w ∈ C → IsBelow N m w w₀ → ∃ v, v ∈ C ∧ IsBelow N m w v ∧ IsBelow N m v w₀) ∧
      IsFunc g κ C ∧ ∀ ξ η, η ∈ κ → ξ ∈ η → IsBelow N m (app g ξ) (app g η) := by
  have hκO := hκ.1.1
  have hS : ∀ a, a ∈ J → IsOrd a := fun a ha => hκO.mem (hJ a ha)
  have hNO := isOrd_of_mem_omega hN
  have hl : IsLim (ot J) := by rw [ot_eq_of_isReg hκ hJ hu]; exact hκ.1
  have hJ' : J ∩ ι₀ ⊆ J := fun z hz => (mem_inter.1 hz).1
  have hS' : ∀ a, a ∈ J ∩ ι₀ → IsOrd a := fun a ha => hS a (hJ' a ha)
  have hNl : N ⊆ ot (J ∩ ι₀) := hl₀.1.1 _ (omega_subset_of_isLim hl₀ _ hN)
  obtain ⟨u, hu₀, -⟩ := exists_isIncr hS' hNO hNl
  -- the sequences below `ι₀`
  obtain ⟨W, hW⟩ : ∃ W, ∀ w, w ∈ W ↔ IsIncr w N (J ∩ ι₀) ∧ ∀ i, i ∈ m → app w i = app u i :=
    ⟨sep (power (prod N (J ∩ ι₀))) fun w => IsIncr w N (J ∩ ι₀) ∧ ∀ i, i ∈ m → app w i = app u i,
      fun w => by
        rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1.1.1, h⟩⟩⟩
  obtain ⟨f, hf, -, hf'⟩ := exists_dc (S := W) (R := fun _ w w' => IsBelow N m w w') (by prove_def)
    ((hW u).2 ⟨hu₀, fun _ _ => rfl⟩) fun n _ w hw => by
      obtain ⟨h1, h2⟩ := (hW w).1 hw
      obtain ⟨ι, hι, h3⟩ := h1.exists_above hS' hl₀ hN
      obtain ⟨w', h4, h5, h6⟩ := h1.exists_block hS' hl₀ hN hm hι fun i hi => h3 i (hNO.1 _ hm i hi)
      exact ⟨w', (hW w').2 ⟨h4, fun i hi => (h5 i hi).trans (h2 i hi)⟩,
        fun i hi => (h5 i hi).symm, fun i hi => h6 ▸ h3 i hi⟩
  have hfW : ∀ k, k ∈ (omega : V) → IsIncr (app f k) N (J ∩ ι₀) ∧
      ∀ i, i ∈ m → app (app f k) i = app u i := fun k hk => (hW _).1 (hf.app_mem hk)
  -- the sequences above `ι₀`
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun ξ w => IsIncr w N J ∧ (∀ i, i ∈ m → app w i = app u i) ∧
    ξ ⊆ app w m ∧ ι₀ ⊆ app w m ∧ (ξ = ∅ → app w m = ι₀)) κ fun ξ hξ => by
      have h1 : ∀ i, i ∈ m → app u i ∈ ι₀ := fun i hi =>
        (mem_inter.1 (hu₀.1.app_mem (hNO.1 _ hm i hi))).2
      by_cases h0 : ξ = ∅
      · obtain ⟨w, h2, h3, h4⟩ := (hu₀.mono hJ').exists_block hS hl hN hm hι₀ h1
        exact ⟨w, h2, h3, fun z hz => (notMem_empty z (h0 ▸ hz)).elim, h4 ▸ Subset.refl _,
          fun _ => h4⟩
      · obtain ⟨ι, hι, h2⟩ := hu _ (hκO.union_mem hξ (hJ _ hι₀))
        have h3 := (hS ι hι).1 _ h2
        have h4 : ι₀ ⊆ ι := fun z hz => h3 z (mem_union.2 (.inr hz))
        obtain ⟨w, h5, h6, h7⟩ := (hu₀.mono hJ').exists_block hS hl hN hm hι fun i hi =>
          h4 _ (h1 i hi)
        exact ⟨w, h5, h6, h7 ▸ fun z hz => h3 z (mem_union.2 (.inl hz)), h7 ▸ h4,
          fun h => (h0 h).elim⟩
  obtain ⟨b, hb, hb'⟩ := exists_fn (R := fun ξ β => β ∈ κ ∧ ∀ i, i ∈ N → app (app c ξ) i ∈ β) κ
    fun ξ hξ => by
      obtain ⟨ι, hι, h1⟩ := (hc ξ hξ).1.exists_above hS hl hN
      exact ⟨ι, hJ ι hι, h1⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ η, η ∈ D ↔ η ∈ κ ∧ ∀ ζ, ζ ∈ η → ∀ i, i ∈ N → app (app c ζ) i ∈ η :=
    ⟨_, fun η => mem_sep (P := fun η => ∀ ζ, ζ ∈ η → ∀ i, i ∈ N → app (app c ζ) i ∈ η)
      (by prove_def)⟩
  have hDκ : D ⊆ κ := fun η hη => ((hD η).1 hη).1
  have hDu : ∀ ξ, ξ ∈ κ → ∃ η, η ∈ D ∧ ξ ∈ η := fun ξ hξ => by
    have hμ := hκ.smallCard hω
    obtain ⟨α, hα, hακ, -, h1⟩ := (statO_cof hμ).tail hμ hξ b (hb.isFunc fun ξ hξ => (hb' ξ hξ).1)
    refine ⟨α, (hD α).2 ⟨hακ, fun ζ hζ i hi => ?_⟩, ((mem_sep (by prove_def)).1 hα).2⟩
    exact (hκO.mem hακ).trans ((hb' ζ (hκO.trans hζ hακ)).2 i hi) (h1 ζ hζ)
  obtain ⟨e, he, -⟩ := exists_isIncr (fun a ha => hκO.mem (hDκ a ha)) hκO
    (by rw [ot_eq_of_isReg hκ hDκ hDu]; exact Subset.refl _)
  have h0D : ∅ ∈ D := (hD ∅).2 ⟨empty_mem_lim hκ.1, fun ζ hζ => (notMem_empty ζ hζ).elim⟩
  have h0κ := hDκ _ h0D
  -- the order of the sequences
  have hff : ∀ k l, l ∈ (omega : V) → k ∈ l → IsBelow N m (app f k) (app f l) := fun k l hl => by
    refine omega_induction (P := fun l => k ∈ l → IsBelow N m (app f k) (app f l)) (by prove_def)
      (fun h => (notMem_empty _ h).elim) (fun l hl ih h => ?_) hl
    rcases mem_succ.1 h with h | rfl
    · exact (ih h).trans hS' hm (hfW _ (succ_mem_omega hl)).1 (hf' l hl)
    · exact hf' _ hl
  have hfc : ∀ k ξ, k ∈ (omega : V) → ξ ∈ κ → IsBelow N m (app f k) (app c ξ) := fun k ξ hk hξ =>
    ⟨fun i hi => ((hfW k hk).2 i hi).trans ((hc ξ hξ).2.1 i hi).symm, fun i hi =>
      (hc ξ hξ).2.2.2.1 _ (mem_inter.1 ((hfW k hk).1.1.app_mem hi)).2⟩
  have hcc : ∀ ξ η, η ∈ D → ξ ∈ η → IsBelow N m (app c ξ) (app c η) := fun ξ η hη hξ => by
    have h1 := hDκ η hη
    have h2 := hκO.trans hξ h1
    exact ⟨fun i hi => ((hc ξ h2).2.1 i hi).trans ((hc η h1).2.1 i hi).symm, fun i hi =>
      (hc η h1).2.2.1 _ (((hD η).1 hη).2 ξ hξ i hi)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ w, w ∈ C ↔ (∃ k, k ∈ (omega : V) ∧ w = app f k) ∨
      ∃ η, η ∈ D ∧ w = app c η := ⟨repl omega (app f) ∪ repl D (app c), fun w => by
    rw [mem_union, mem_repl (by prove_def), mem_repl (by prove_def)]⟩
  refine ⟨C, app c ∅, lam κ fun ξ => app c (app e ξ), (hC _).2 (.inr ⟨∅, h0D, rfl⟩),
    (hc ∅ h0κ).2.2.2.2 rfl, fun w hw => ?_, fun w v hw hv => ?_,
    ⟨app f ∅, (hC _).2 (.inl ⟨∅, empty_mem_omega, rfl⟩), hfc _ _ empty_mem_omega h0κ⟩,
    fun w hw h => ?_, (isFn_lam _).isFunc fun ξ hξ => ?_, fun ξ η hη hξ => ?_⟩
  · rcases (hC w).1 hw with ⟨k, hk, rfl⟩ | ⟨η, hη, rfl⟩
    · exact (hfW k hk).1.mono hJ'
    · exact (hc η (hDκ η hη)).1
  · rcases (hC w).1 hw with ⟨k, hk, rfl⟩ | ⟨η, hη, rfl⟩ <;>
      rcases (hC v).1 hv with ⟨l, hl, rfl⟩ | ⟨ζ, hζ, rfl⟩
    · rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hl) with h | rfl | h
      · exact .inr (.inl (hff k l hl h))
      · exact .inl rfl
      · exact .inr (.inr (hff l k hk h))
    · exact .inr (.inl (hfc k ζ hk (hDκ ζ hζ)))
    · exact .inr (.inr (hfc l η hl (hDκ η hη)))
    · rcases (hκO.mem (hDκ η hη)).trichotomy (hκO.mem (hDκ ζ hζ)) with h | rfl | h
      · exact .inr (.inl (hcc η ζ hζ h))
      · exact .inl rfl
      · exact .inr (.inr (hcc ζ η hη h))
  · rcases (hC w).1 hw with ⟨k, hk, rfl⟩ | ⟨η, hη, rfl⟩
    · exact ⟨app f (succ k), (hC _).2 (.inl ⟨_, succ_mem_omega hk, rfl⟩), hf' k hk,
        hfc _ _ (succ_mem_omega hk) h0κ⟩
    · rcases isOrd_empty.trichotomy (hκO.mem (hDκ η hη)) with h0 | rfl | h0
      · exact (mem_asymm (h.2 m hm) ((hcc ∅ η hη h0).2 m hm)).elim
      · exact (mem_irrefl _ (h.2 m hm)).elim
      · exact (notMem_empty _ h0).elim
  · rw [app_lam hξ]; exact (hC _).2 (.inr ⟨_, he.1.app_mem hξ, rfl⟩)
  · rw [app_lam (hκO.trans hξ hη), app_lam hη]
    exact hcc _ _ (he.1.app_mem hη) (he.2 ξ η hη hξ)

/-! ### The minimal set of indiscernibles -/

/-- `J` is an unbounded subset of `κ` that consists of indiscernibles for `L_κ(A)`. -/
def IsUnbInd (A κ J : V) : Prop :=
  J ⊆ κ ∧ (∀ ξ, ξ ∈ κ → ∃ ι, ι ∈ J ∧ ξ ∈ ι) ∧ IsInd A κ J

@[defn] protected theorem DP.isUnbInd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsUnbInd (f c) (g c) (h c) := by
  unfold Larson2012.IsUnbInd; prove_def

/-- **The values that increase along a chain of blocks are indiscernibles.** Suppose that a formula
defines from each increasing sequence `w` of length `N` from `J` an ordinal `t(w) < w(m)`, and that
`t(w) < t(w')` if `w` is below `w'`. Let `ι₀ ∈ J` be such that the order type of `J ∩ ι₀` is a limit
ordinal. Then there is an unbounded set of indiscernibles that has such an element below `ι₀`. -/
theorem exists_isUnbInd_of_increasing (hκ : IsReg κ) (hω : omega ∈ κ)
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hJ : IsUnbInd A κ J) (hι₀ : ι₀ ∈ J)
    (hl₀ : IsLim (ot (J ∩ ι₀))) (hN : N ∈ (omega : V)) (hm : m ∈ N) (hc : c ∈ Vs (omega : V))
    (hp : p ∈ FinSeq (A ∪ N))
    (ht : ∀ w, IsIncr w N J → DefBy (Lv A κ) c (interp w p) (app t w) ∧ app t w ∈ app w m)
    (hi : ∀ w w', IsIncr w N J → IsIncr w' N J → IsBelow N m w w' → app t w ∈ app t w') :
    ∃ J' ι, IsUnbInd A κ J' ∧ ι ∈ J' ∧ IsLim (ot (J' ∩ ι)) ∧ ι ∈ ι₀ := by
  obtain ⟨hJκ, hu, hI⟩ := hJ
  have hκO := hκ.1.1
  obtain ⟨C, w₀, g, hw₀, hwm, hC, hlin, ⟨w₁, hw₁, h1⟩, hlim, hg, hg'⟩ :=
    exists_chain hκ hω hJκ hu hι₀ hl₀ hN hm
  have htκ : ∀ w, w ∈ C → app t w ∈ κ := fun w hw =>
    hκO.trans (ht w (hC w hw)).2 (hJκ _ ((hC w hw).1.app_mem hm))
  have hlt : ∀ w v, w ∈ C → v ∈ C → app t w ∈ app t v → IsBelow N m w v := fun w v hw hv h => by
    rcases hlin w v hw hv with rfl | h2 | h2
    · exact (mem_irrefl _ h).elim
    · exact h2
    · exact (mem_asymm h (hi v w (hC v hv) (hC w hw) h2)).elim
  obtain ⟨J', hJ'⟩ : ∃ J', ∀ x, x ∈ J' ↔ ∃ w, w ∈ C ∧ x = app t w :=
    ⟨repl C (app t), fun x => mem_repl (by prove_def)⟩
  have hJ'κ : J' ⊆ κ := fun x hx => by obtain ⟨w, hw, rfl⟩ := (hJ' x).1 hx; exact htκ w hw
  have hJ'O : ∀ a, a ∈ J' → IsOrd a := fun a ha => hκO.mem (hJ'κ a ha)
  refine ⟨J', app t w₀, ⟨hJ'κ, fun ξ hξ => ?_, fun N' e e' c' q hN' he he' hc' hq => ?_⟩,
    (hJ' _).2 ⟨w₀, hw₀, rfl⟩, isLim_ot (fun a ha => hJ'O a (mem_inter.1 ha).1)
      ⟨app t w₁, mem_inter.2 ⟨(hJ' _).2 ⟨w₁, hw₁, rfl⟩, hi _ _ (hC _ hw₁) (hC _ hw₀) h1⟩⟩
      fun x hx => ?_, hwm ▸ (ht w₀ (hC _ hw₀)).2⟩
  · -- `J'` is unbounded, because `ξ ≤ t(g(ξ))`
    have h2 : ∀ η, η ∈ κ → η ⊆ app t (app g η) := fun η =>
      mem_induction (P := fun η => η ∈ κ → η ⊆ app t (app g η)) (by prove_def)
        (fun η ih hη ζ hζ => by
          have hζκ := hκO.trans hζ hη
          have h3 := hg.app_mem hζκ
          have h4 := hg.app_mem hη
          exact (hκO.mem hζκ).mem_of_subset_of_mem (hκO.mem (htκ _ h4)) (ih ζ hζ hζκ)
            (hi _ _ (hC _ h3) (hC _ h4) (hg' ζ η hη hζ))) η
    have h3 := hκ.1.2.2 ξ hξ
    exact ⟨_, (hJ' _).2 ⟨_, hg.app_mem h3, rfl⟩, h2 _ h3 _ (mem_succ.2 (.inr rfl))⟩
  · -- `J'` consists of indiscernibles
    have hN'O := isOrd_of_mem_omega hN'
    obtain ⟨v, -, hv⟩ := exists_fn (R := fun i w => w ∈ C ∧ app e i = app t w) N' fun i hi =>
      (hJ' _).1 (he.1.app_mem hi)
    obtain ⟨v', -, hv'⟩ := exists_fn (R := fun i w => w ∈ C ∧ app e' i = app t w) N' fun i hi =>
      (hJ' _).1 (he'.1.app_mem hi)
    obtain ⟨E, hE⟩ : ∃ E, ∀ z, z ∈ E ↔ ∃ i, i ∈ N' ∧ z = opair (app v i) (app v' i) :=
      ⟨repl N' fun i => opair (app v i) (app v' i), fun z => mem_repl (by prove_def)⟩
    have h2 : ∀ i j, i ∈ j → j ∈ N' → IsBelow N m (app v i) (app v j) ∧
        IsBelow N m (app v' i) (app v' j) := fun i j hij hj => by
      have hi := hN'O.trans hij hj
      refine ⟨hlt _ _ (hv i hi).1 (hv j hj).1 ?_, hlt _ _ (hv' i hi).1 (hv' j hj).1 ?_⟩
      · rw [← (hv i hi).2, ← (hv j hj).2]; exact he.2 i j hj hij
      · rw [← (hv' i hi).2, ← (hv' j hj).2]; exact he'.2 i j hj hij
    obtain ⟨ρ, hρ, hAρ, h3⟩ := exists_cor_of_isBelow (E := E) hκO hA hJκ hI hN hm
      (fun w w' hw => by
        obtain ⟨i, hi, h4⟩ := (hE _).1 hw
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
        exact ⟨hC _ (hv i hi).1, hC _ (hv' i hi).1⟩)
      fun w w' u u' hw hu => by
        obtain ⟨i, hi, h4⟩ := (hE _).1 hw
        obtain ⟨j, hj, h5⟩ := (hE _).1 hu
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
        rcases (hN'O.mem hi).trichotomy (hN'O.mem hj) with h6 | rfl | h6
        · exact .inr (.inl (h2 i j h6 hj))
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (h2 j i h6 hi))
    obtain ⟨r, hr, h4, h5⟩ := exists_interp_eq (e := e) (e' := e') hA hAρ hN' (fun i hi => by
      obtain ⟨x', h6, h7⟩ := (h3 _ _ ((hE _).2 ⟨i, hi, rfl⟩)).2 c p _ hc hp
        (ht _ (hC _ (hv i hi).1)).1
      rw [(hv i hi).2, (hv' i hi).2, (ht _ (hC _ (hv' i hi).1)).1.unique h6]
      exact h7) hq
    rw [← h4, ← h5]
    exact hρ.2 c' hc' r hr
  · -- there is no largest element of `J'` below `t(w₀)`
    obtain ⟨hx, hx'⟩ := mem_inter.1 hx
    obtain ⟨w, hw, rfl⟩ := (hJ' x).1 hx
    obtain ⟨v, hv, h2, h3⟩ := hlim w hw (hlt w w₀ hw hw₀ hx')
    exact ⟨app t v, mem_inter.2 ⟨(hJ' _).2 ⟨v, hv, rfl⟩, hi _ _ (hC _ hv) (hC _ hw₀) h3⟩,
      hi _ _ (hC _ hw) (hC _ hv) h2⟩

/-- **Remarkable indiscernibles from an unbounded set of indiscernibles** (Silver). Let `κ > ω` be a
regular cardinal, and let `J` be an unbounded subset of `κ` that consists of indiscernibles for
`L_κ(A)`, such that the least `ι ∈ J` for which the order type of `J ∩ ι` is a limit ordinal is as
small as possible. Then `J` is remarkable. -/
theorem exists_isRem_of_isUnbInd (hκ : IsReg κ) (hω : omega ∈ κ)
    (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hI : IsUnbInd A κ I) : ∃ J, IsRem A κ J := by
  have hκO := hκ.1.1
  obtain ⟨ι₀, -, ⟨J, hJ, hι₀, hl₀⟩, hmin⟩ : ∃ ι₀, IsOrd ι₀ ∧ (∃ J, IsUnbInd A κ J ∧ ι₀ ∈ J ∧
      IsLim (ot (J ∩ ι₀))) ∧ ∀ ι, ι ∈ ι₀ → ¬ ∃ J, IsUnbInd A κ J ∧ ι ∈ J ∧ IsLim (ot (J ∩ ι)) := by
    obtain ⟨a, ha, h1⟩ := mem_ot.1 (ot_eq_of_isReg hκ hI.1 hI.2.1 ▸ hω)
    have haO := hκO.mem (hI.1 a ha)
    exact haO.exists_least (P := fun ι => ∃ J, IsUnbInd A κ J ∧ ι ∈ J ∧ IsLim (ot (J ∩ ι)))
      ⟨I, hI, ha, by rw [← col_eq_ot haO, ← h1]; exact isLim_omega⟩
  refine ⟨J, hJ.1, hJ.2.1, hJ.2.2, fun N m e e' c p x x' hN hm he he' hag hc hp hx hx' hxm => ?_⟩
  have hS : ∀ a, a ∈ J → IsOrd a := fun a ha => hκO.mem (hJ.1 a ha)
  have hNO := isOrd_of_mem_omega hN
  have hl : IsLim (ot J) := by rw [ot_eq_of_isReg hκ hJ.1 hJ.2.1]; exact hκ.1
  -- the function `t`
  obtain ⟨W, hW⟩ : ∃ W, ∀ w, w ∈ W ↔ IsIncr w N J :=
    ⟨sep (power (prod N J)) fun w => IsIncr w N J, fun w => by
      rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1.1, h⟩⟩⟩
  obtain ⟨t, -, ht⟩ := exists_fn (R := fun w y => DefBy (Lv A κ) c (interp w p) y ∧ y ∈ app w m) W
    fun w hw => by
      have hw := (hW w).1 hw
      obtain ⟨ρ, hρ, -, h1⟩ := exists_cor_of_isBelow (E := upair (opair e w) (opair e w)) hκO hA
        hJ.1 hJ.2.2 hN hm (fun u u' hu => by
          rw [mem_upair, or_self] at hu
          obtain ⟨rfl, rfl⟩ := opair_inj.1 hu; exact ⟨he, hw⟩) fun u u' v v' hu hv => by
          rw [mem_upair, or_self] at hu hv
          exact .inl (opair_inj.1 (hu.trans hv.symm))
      obtain ⟨h2, h3⟩ := h1 e w (by simp)
      obtain ⟨y, hy, h4⟩ := h3 c p x hc hp hx
      exact ⟨y, hy, (hρ.mem_iff h4 (h2 m hm)).1 hxm⟩
  replace ht : ∀ w, IsIncr w N J → DefBy (Lv A κ) c (interp w p) (app t w) ∧ app t w ∈ app w m :=
    fun w hw => ht w ((hW w).2 hw)
  have htO : ∀ w, IsIncr w N J → IsOrd (app t w) := fun w hw =>
    (hS _ (hw.1.app_mem hm)).mem (ht w hw).2
  -- the order of the values does not depend on the pair of blocks
  have htr : ∀ u v w w', IsIncr u N J → IsIncr v N J → IsIncr w N J → IsIncr w' N J →
      IsBelow N m u v → IsBelow N m w w' → (app t u ∈ app t v ↔ app t w ∈ app t w') ∧
        (app t v ∈ app t u ↔ app t w' ∈ app t w) := fun u v w w' hu hv hw hw' h h' => by
    obtain ⟨ρ, hρ, -, h1⟩ := exists_cor_of_isBelow (E := upair (opair u w) (opair v w')) hκO hA
      hJ.1 hJ.2.2 hN hm (fun a a' ha => by
        rcases (mem_upair.1 ha).imp opair_inj.1 opair_inj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hu, hw⟩, ⟨hv, hw'⟩]) fun a a' b b' ha hb => by
        rcases (mem_upair.1 ha).imp opair_inj.1 opair_inj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (mem_upair.1 hb).imp opair_inj.1 opair_inj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨h, h'⟩), .inr (.inr ⟨h, h'⟩), .inl ⟨rfl, rfl⟩]
    obtain ⟨y, hy, h2⟩ := (h1 u w (by simp)).2 c p _ hc hp (ht u hu).1
    obtain ⟨y', hy', h3⟩ := (h1 v w' (by simp)).2 c p _ hc hp (ht v hv).1
    rw [← (ht w hw).1.unique hy] at h2
    rw [← (ht w' hw').1.unique hy'] at h3
    exact ⟨hρ.mem_iff h2 h3, hρ.mem_iff h3 h2⟩
  -- the value does not change if the block is replaced by a larger one
  have key : ∀ u v, IsIncr u N J → IsIncr v N J → IsBelow N m u v → app t u = app t v :=
      fun u v hu hv h => by
    rcases (htO u hu).trichotomy (htO v hv) with h1 | h1 | h1
    · obtain ⟨J', ι, h2, h3, h4, h5⟩ := exists_isUnbInd_of_increasing hκ hω hA hJ hι₀ hl₀ hN hm hc
        hp ht fun w w' hw hw' h' => ((htr u v w w' hu hv hw hw' h h').1).1 h1
      exact (hmin ι h5 ⟨J', h2, h3, h4⟩).elim
    · exact h1
    · obtain ⟨β, -, ⟨w, hw, rfl⟩, h2⟩ := (htO u hu).exists_least
        (P := fun β => ∃ w, IsIncr w N J ∧ β = app t w) ⟨u, hu, rfl⟩
      obtain ⟨ι, hι, h3⟩ := hw.exists_above hS hl hN
      obtain ⟨w', hw', h4, h5⟩ := hw.exists_block hS hl hN hm hι fun i hi => h3 i (hNO.1 _ hm i hi)
      have h6 : IsBelow N m w w' := ⟨fun i hi => (h4 i hi).symm, fun i hi => h5 ▸ h3 i hi⟩
      exact (h2 _ (((htr u v w w' hu hv hw hw' h h6).2).1 h1) ⟨w', hw', rfl⟩).elim
  obtain ⟨ι₁, hι₁, h1⟩ := he.exists_above hS hl hN
  obtain ⟨ι₂, hι₂, h2⟩ := he'.exists_above hS hl hN
  obtain ⟨ι, hι, h3⟩ := hJ.2.1 _ (hκO.union_mem (hJ.1 _ hι₁) (hJ.1 _ hι₂))
  have h4 := (hS ι hι).1 _ h3
  have h5 : ∀ i, i ∈ N → app e i ∈ ι ∧ app e' i ∈ ι := fun i hi =>
    ⟨h4 _ (mem_union.2 (.inl (h1 i hi))), h4 _ (mem_union.2 (.inr (h2 i hi)))⟩
  obtain ⟨w, hw, h6, h7⟩ := he.exists_block hS hl hN hm hι fun i hi => (h5 i (hNO.1 _ hm i hi)).1
  rw [hx.unique (ht e he).1, hx'.unique (ht e' he').1,
    key e w he hw ⟨fun i hi => (h6 i hi).symm, fun i hi => h7 ▸ (h5 i hi).1⟩,
    key e' w he' hw ⟨fun i hi => (hag i hi).symm.trans (h6 i hi).symm, fun i hi =>
      h7 ▸ (h5 i hi).2⟩]

/-- **Existence from an unbounded set of indiscernibles.** Let `κ > ω` be a regular cardinal such
that `L_κ(A)` is a model of ZF, for a set `A` with the properties `IsBase`. If an unbounded subset
`I` of `κ` consists of indiscernibles for `L_κ(A)` over the elements of `A`, then some `B` is a
theory of remarkable indiscernibles with the models `Γ(B, α)` for all ordinals `α`. -/
theorem exists_isEMTheory_of_indiscernibles (hκ : IsReg κ) (hω : omega ∈ κ) (hB : IsBase A)
    (hZ : IsZFs (Lv A κ)) (hI : I ⊆ κ) (hu : ∀ ξ, ξ ∈ κ → ∃ ι, ι ∈ I ∧ ξ ∈ ι)
    (h : ∀ N e e' c p, N ∈ (omega : V) → IsIncr e N I → IsIncr e' N I → c ∈ Vs (omega : V) →
      p ∈ FinSeq (A ∪ N) → (interp e p ∈ Sat (Lv A κ) c ↔ interp e' p ∈ Sat (Lv A κ) c)) :
    ∃ B, IsEMTheory A B := by
  obtain ⟨J, hJ⟩ := exists_isRem_of_isUnbInd hκ hω hB.notMem ⟨hI, hu, h⟩
  refine ⟨_, hJ.isEMTheory hκ.1.1 (dc_of_choice V) hB hZ fun δ hδ hδ' => ?_⟩
  rw [ot_eq_of_isReg hκ hJ.subset hJ.unbounded]
  exact subset_of_leC_omega hκ.isCard hω hδ hδ'

end ZFC

end Larson2012
