module

public import Larson2012.Basic.SetTheory.DefinableHulls
public import Larson2012.Sharps.Frames

/-!
# Closure properties of the definable closure of an elementary correspondence

Let `ρ` be an elementary correspondence between two transitive models `M` and `M'` of ZF. The set
`corCl M M' ρ` of the pairs that are defined from corresponding parameters is closed under
definability (`opair_mem_corCl_of_corCl`) and under uniformly definable operations
(`opair_mem_corCl_of_up`). It contains the pairs of corresponding finite sequences
(`fsq_snq_mem_corCl`), and the pairs `⟨x, x⟩` for the hereditarily finite sets `x`
(`diag_mem_corCl`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M M' ρ s q x x' y y' : V}

/-- The definable closure is closed under definability. -/
theorem opair_mem_corCl_of_corCl (h : Cor M M' ρ)
    (hx : opair x x' ∈ corCl M M' (corCl M M' ρ)) : opair x x' ∈ corCl M M' ρ := by
  obtain ⟨S, hS⟩ : ∃ S, ∀ a, a ∈ S ↔ ∃ b, opair a b ∈ ρ := ⟨dom ρ, fun a => mem_dom⟩
  have hSM : S ⊆ M := fun a ha => let ⟨_, hb⟩ := (hS a).1 ha; h.fst_mem hb
  obtain ⟨d, q, hd, hq, h1, h2⟩ := opair_mem_corCl.1 hx
  have h3 : corCl M M' ρ ⊆ prod (dhull M S) M' := fun w hw => by
    obtain ⟨a, b, -, hb, rfl⟩ := mem_prod.1 (corCl_subset _ _ _ w hw)
    obtain ⟨c, t, hc, ht, h4, -⟩ := opair_mem_corCl.1 hw
    exact opair_mem_prod.2 ⟨mem_dhull.2 ⟨c, _, hc, fsq_mem_FinSeq (M' := M') (fun w hw => by
      obtain ⟨a, b, -, hb, rfl⟩ := mem_prod.1 (h.1 w hw)
      exact opair_mem_prod.2 ⟨(hS a).2 ⟨b, hw⟩, hb⟩) ht, h4⟩, hb⟩
  obtain ⟨c, s, hc, hs, h4⟩ := mem_dhull.1 (mem_dhull_of_defBy hSM hd (fsq_mem_FinSeq h3 hq) h1)
  obtain ⟨r, hr, rfl⟩ := exists_fsq_eq (fun a ha => (hS a).1 ha) hs
  obtain ⟨y, -, h5⟩ := h.exists_image hc hr h4
  rwa [← (h.corCl.corCl.eq_iff (h.corCl.subset_corCl _ h5) hx).1 rfl]

/-- The two sides of a finite sequence of pairs that is given by its entries. -/
theorem fsq_snq_sq (hρ : ρ ⊆ prod M M') : ∀ {n : ℕ} {c c' : Fin n → V},
    (∀ i, opair (c i) (c' i) ∈ ρ) → fsq (sq fun i => opair (c i) (c' i)) = sq c ∧
      snq (sq fun i => opair (c i) (c' i)) = sq c'
  | 0, _, _, _ => ⟨fsq_empty, snq_empty⟩
  | n + 1, c, c', hc => by
    obtain ⟨h2, h3⟩ := fsq_snq_sq hρ (c := fun i => c i.castSucc) (c' := fun i => c' i.castSucc)
      fun i => hc i.castSucc
    have h1 := sq_mem_FinSeq fun i : Fin n => hc i.castSucc
    exact ⟨by rw [sq, fsq_snoc_pair hρ h1 (hc _), h2]; rfl,
      by rw [sq, snq_snoc_pair hρ h1 (hc _), h3]; rfl⟩

/-- **The definable closure is closed under uniformly definable operations.** -/
theorem opair_mem_corCl_of_up (h : Cor M M' ρ) (hZ : IsZFs M) (hZ' : IsZFs M') [IsZF (setSub M)]
    [IsZF (setSub M')] {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop} (hP : UP P)
    {v : Fin n → setSub M} {v' : Fin n → setSub M'}
    (hv : ∀ i, opair (v i : V) (v' i) ∈ corCl M M' ρ) {x : setSub M} {x' : setSub M'}
    (hx : ∀ z : setSub M, P ⟨setSub M⟩ (Fin.snoc v z) ↔ z = x)
    (hx' : ∀ z : setSub M', P ⟨setSub M'⟩ (Fin.snoc v' z) ↔ z = x') :
    opair (x : V) x' ∈ corCl M M' ρ := by
  obtain ⟨c, hc, h1⟩ := Larson2012.exists_defBy_of_up.{u} (V := V) hP
  obtain ⟨h2, h3⟩ := fsq_snq_sq (corCl_subset M M' ρ) hv
  refine opair_mem_corCl_of_corCl h (opair_mem_corCl.2 ⟨c, SetModel.sq fun i =>
    opair (v i : V) (v' i), hc, sq_mem_FinSeq hv, ?_, ?_⟩)
  · rw [h2]; exact h1 M hZ v x hx
  · rw [h3]; exact h1 M' hZ' v' x' hx'

/-- An element that is defined by a uniformly definable property from the first sides of
corresponding pairs corresponds to an element of `M'`. -/
theorem exists_image_of_up (h : Cor M M' ρ) (hZ : IsZFs M) [IsZF (setSub M)]
    {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop} (hP : UP P) {v v' : Fin n → V}
    (hv : ∀ i, opair (v i) (v' i) ∈ corCl M M' ρ) (hvM : ∀ i, v i ∈ M) {x : setSub M}
    (hx : ∀ z : setSub M, P ⟨setSub M⟩ (Fin.snoc (fun i => ⟨v i, hvM i⟩) z) ↔ z = x) :
    ∃ x', opair (x : V) x' ∈ corCl M M' ρ := by
  obtain ⟨c, hc, h1⟩ := Larson2012.exists_defBy_of_up.{u} (V := V) hP
  obtain ⟨h2, -⟩ := fsq_snq_sq (corCl_subset M M' ρ) hv
  obtain ⟨x', -, h4⟩ := h.corCl.exists_image hc (q := SetModel.sq fun i => opair (v i) (v' i))
    (sq_mem_FinSeq hv) (x := x) (by rw [h2]; exact h1 M hZ _ x hx)
  exact ⟨x', opair_mem_corCl_of_corCl h h4⟩

/-- Pairs of corresponding elements correspond. -/
theorem opair_opair_mem_corCl (h : Cor M M' ρ) (hZ : IsZFs M) (hZ' : IsZFs M')
    (hx : opair x x' ∈ corCl M M' ρ) (hy : opair y y' ∈ corCl M M' ρ) :
    opair (opair x y) (opair x' y') ∈ corCl M M' ρ := by
  have := hZ.isZF
  have := hZ'.isZF
  have h5 := opair_mem_corCl_of_up h hZ hZ' (P := fun _ v => v 2 = opair (v 0) (v 1))
    (by prove_up) (v := ![⟨x, h.corCl.fst_mem hx⟩, ⟨y, h.corCl.fst_mem hy⟩])
    (v' := ![⟨x', h.corCl.snd_mem hx⟩, ⟨y', h.corCl.snd_mem hy⟩])
    (fun i => by fin_cases i <;> [exact hx; exact hy]) (x := opair _ _) (x' := opair _ _)
    (fun z => Iff.rfl) fun z => Iff.rfl
  rwa [show ((opair ⟨x, h.corCl.fst_mem hx⟩ ⟨y, h.corCl.fst_mem hy⟩ : setSub M) : V) =
    opair x y from (setEmb hZ.1).map_opair _ _, show ((opair ⟨x', h.corCl.snd_mem hx⟩
      ⟨y', h.corCl.snd_mem hy⟩ : setSub M') : V) = opair x' y' from
        (setEmb hZ'.1).map_opair _ _] at h5

/-- The two sides of a finite sequence of corresponding pairs correspond. -/
theorem fsq_snq_mem_corCl (h : Cor M M' ρ) (hZ : IsZFs M) (hZ' : IsZFs M')
    (hq : q ∈ FinSeq (corCl M M' ρ)) : opair (fsq q) (snq q) ∈ corCl M M' ρ := by
  have := hZ.isZF
  have := hZ'.isZF
  refine (FinSeq_induction_mem (Q := fun q => q ∈ FinSeq (corCl M M' ρ) ∧
    opair (fsq q) (snq q) ∈ corCl M M' ρ) ⟨empty_mem_FinSeq _, ?_⟩ (fun q w hq hw ih =>
      ⟨snoc_mem_FinSeq hq hw, ?_⟩) hq).2
  · rw [fsq_empty, snq_empty]
    have h1 := opair_mem_corCl_of_up h hZ hZ' (n := 0) (P := fun _ v => v 0 = ∅) (by prove_up)
      (v := ![]) (v' := ![]) (fun i => i.elim0) (x := ∅) (x' := ∅) (fun z => Iff.rfl)
      fun z => Iff.rfl
    rwa [show ((∅ : setSub M) : V) = ∅ from (setEmb hZ.1).map_empty,
      show ((∅ : setSub M') : V) = ∅ from (setEmb hZ'.1).map_empty] at h1
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (corCl_subset _ _ _ w hw)
    have h1 := corCl_subset _ _ _ _ ih.2
    rw [opair_mem_prod] at h1
    rw [fsq_snoc_pair h.corCl.1 hq hw, snq_snoc_pair h.corCl.1 hq hw]
    have h2 := opair_mem_corCl_of_up h hZ hZ' (P := fun _ v => v 2 = snoc (v 0) (v 1))
      (by prove_up) (v := ![⟨fsq q, h1.1⟩, ⟨a, ha⟩]) (v' := ![⟨snq q, h1.2⟩, ⟨b, hb⟩])
      (fun i => by fin_cases i <;> [exact ih.2; exact hw]) (x := snoc ⟨fsq q, h1.1⟩ ⟨a, ha⟩)
      (x' := snoc ⟨snq q, h1.2⟩ ⟨b, hb⟩) (fun z => Iff.rfl) fun z => Iff.rfl
    rwa [show ((snoc ⟨fsq q, h1.1⟩ ⟨a, ha⟩ : setSub M) : V) = snoc (fsq q) a from
      (setEmb hZ.1).map_snoc _ _, show ((snoc ⟨snq q, h1.2⟩ ⟨b, hb⟩ : setSub M') : V) =
        snoc (snq q) b from (setEmb hZ'.1).map_snoc _ _] at h2

/-- The hereditarily finite sets are fixed by the definable closure. -/
theorem diag_mem_corCl (h : Cor M M' ρ) (hZ : IsZFs M) (hZ' : IsZFs M')
    (hx : x ∈ Vs (omega : V)) : opair x x ∈ corCl M M' ρ := by
  have h1 : ∀ y, y ∈ Vs (omega : V) → ∃ y', opair y y' ∈ corCl M M' ρ := fun y hy => by
    obtain ⟨d, s, hd, hs, h2⟩ := mem_dhull.1 (Vs_omega_subset_dhull hZ (S := (∅ : V))
      (fun z hz => (notMem_empty z hz).elim) y hy)
    obtain rfl : s = ∅ := by
      refine eq_empty_iff.2 fun z hz => ?_
      obtain ⟨-, h4⟩ := mem_FinSeq_dom hs
      obtain ⟨a, b, -, hb, -⟩ := mem_prod.1 (h4.1 z hz)
      exact notMem_empty b hb
    obtain ⟨y', -, h5⟩ := h.exists_image hd (empty_mem_FinSeq ρ) (x := y)
      (by rw [fsq_empty]; exact h2)
    exact ⟨y', h5⟩
  obtain ⟨y, hy⟩ := h1 x hx
  rwa [h.corCl.eq_of_mem_Vs_omega hZ'.1 h1 x hx y hy] at hy

/-- Every element of `M'` that is definable from the range of an elementary correspondence has a
preimage in `M`. -/
theorem exists_preimage_of_defBy {d : V} (h : Cor M M' ρ) (hd : d ∈ Vs (omega : V))
    (hq : q ∈ FinSeq ρ) (hx : DefBy M' d (snq q) x') :
    ∃ x, DefBy M d (fsq q) x ∧ opair x x' ∈ corCl M M' ρ := by
  obtain ⟨d', hd', h1⟩ := exists_defBy_code hd (mem_FinSeq_dom hq).1
  have h2 := (h.2 d' hd' q hq).2 ((h1 M' _ (snq_mem_FinSeq h.1 hq) (dom_snq q)).2 ⟨x', hx⟩)
  obtain ⟨x, hx'⟩ := (h1 M _ (fsq_mem_FinSeq h.1 hq) (dom_fsq q)).1 h2
  exact ⟨x, hx', opair_mem_corCl.2 ⟨d, q, hd, hq, hx', hx⟩⟩

/-- The definable closure is monotone. -/
theorem corCl_mono_rel {ρ' : V} (h : ρ ⊆ ρ') : corCl M M' ρ ⊆ corCl M M' ρ' := fun w hw => by
  obtain ⟨u, v, -, -, rfl⟩ := mem_prod.1 (corCl_subset _ _ _ w hw)
  obtain ⟨d, q, hd, hq, h1⟩ := opair_mem_corCl.1 hw
  exact opair_mem_corCl.2 ⟨d, q, hd, FinSeq_mono h _ hq, h1⟩

/-- Corresponding finite sequences are the two sides of a finite sequence of corresponding pairs. -/
theorem exists_pairs_of_mem_corCl {s' : V} (h : Cor M M' ρ) (hZ : IsZFs M)
    (hZ' : IsZFs M') (hs : s' ∈ FinSeq M') (hss : opair s s' ∈ corCl M M' ρ) :
    ∃ q, q ∈ FinSeq (corCl M M' ρ) ∧ fsq q = s ∧ snq q = s' := by
  have := hZ.isZF
  have := hZ'.isZF
  obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
  have hsM := h.corCl.fst_mem hss
  have hsM' := h.corCl.snd_mem hss
  have h0 := diag_mem_corCl h hZ hZ' (mem_Vs_omega_of_mem_omega hd)
  have hfn : IsFn s (dom s') := by
    have h1 := (h.corCl.up_iff (P := fun _ v => IsFn (v 0) (v 1)) (by prove_up)
      (c := ![⟨s, hsM⟩, ⟨dom s', h.corCl.fst_mem h0⟩])
      (c' := ![⟨s', hsM'⟩, ⟨dom s', h.corCl.snd_mem h0⟩]) fun i => by
        fin_cases i <;> [exact hss; exact h0]).2 ((setEmb hZ'.1).isFn_iff.1 hs'.isFn)
    exact (setEmb hZ.1).isFn_iff.2 h1
  have happ : ∀ i, i ∈ dom s' → opair (app s i) (app s' i) ∈ corCl M M' ρ := fun i hi => by
    have h1 := diag_mem_corCl h hZ hZ' (mem_Vs_omega_of_mem_omega (mem_omega_subset hd _ hi))
    have h2 := opair_mem_corCl_of_up h hZ hZ' (P := fun _ v => v 2 = app (v 0) (v 1)) (by prove_up)
      (v := ![⟨s, hsM⟩, ⟨i, h.corCl.fst_mem h1⟩]) (v' := ![⟨s', hsM'⟩, ⟨i, h.corCl.snd_mem h1⟩])
      (fun j => by fin_cases j <;> [exact hss; exact h1]) (x := app _ _) (x' := app _ _)
      (fun z => Iff.rfl) fun z => Iff.rfl
    rwa [show ((app ⟨s, hsM⟩ ⟨i, h.corCl.fst_mem h1⟩ : setSub M) : V) = app s i from
      (setEmb hZ.1).map_app _ _, show ((app ⟨s', hsM'⟩ ⟨i, h.corCl.snd_mem h1⟩ : setSub M') : V) =
        app s' i from (setEmb hZ'.1).map_app _ _] at h2
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom s') fun i => opair (app s i) (app s' i) := ⟨_, rfl⟩
  have h1 : IsFn q (dom s') := hq ▸ isFn_lam _
  have h2 : ∀ i, i ∈ dom s' → app q i = opair (app s i) (app s' i) := fun i hi => hq ▸ app_lam hi
  have h3 := h1.dom_eq
  refine ⟨q, mem_FinSeq_of_isFunc hd (h1.isFunc fun i hi => h2 i hi ▸ happ i hi),
    (h3 ▸ isFn_fsq q).ext hfn fun i hi => ?_, (h3 ▸ isFn_snq q).ext hs'.isFn fun i hi => ?_⟩
  · rw [app_fsq_of_mem (h3.symm ▸ hi), h2 i hi, pfst_opair]
  · rw [app_snq_of_mem (h3.symm ▸ hi), h2 i hi, psnd_opair]

end SetModel
