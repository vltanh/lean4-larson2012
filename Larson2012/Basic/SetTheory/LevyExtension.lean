module

public import SetModel.Forcing.SymmetricChain
public import SetModel.Reflection.SymmetricLevel
public import SetModel.StationaryTower.OmegaClosed
public import SetModel.UniversallyBaire.GenericPoints

/-!
# Countable sequences in the extension by the Levy collapse

Let `δ` be inaccessible and let `H` be a generic filter on `Col(ω, <δ)`. Every `ω`-sequence in
`V[H]` of elements of `V` belongs to `V[H ∩ Col(ω, <γ)]` for some `γ < δ`
(`Generic.exists_restrict_of_seq`), and `δ` is the first uncountable cardinal of `V[H]`
(`Generic.isOmega1_chk_levyCol`). The orders `Col(ω, <β)`, for `β < δ`, belong to `V_δ`
(`colR_mem_Vs`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel.Generic

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (H : Generic (levyCol δ))

omit [IsZFC V] in
/-- A name for an `ω`-sequence of elements of `V`: if the conditions of a generic filter `k ⊆ H`
decide its values, then the sequence belongs to `V[k]`. -/
theorem exists_name_of_decides [IsZF V] {ℙ ℚ : ForcingNotion V} (H : Generic ℙ) (k : Generic ℚ)
    (hk : ∀ q, q ∈ k → q ∈ H) {y : H.Ext} (hy : IsFn y omega) {Q : V → V → V → Prop}
    (hQ : DP fun c : Fin 3 → V => Q (c 0) (c 1) (c 2))
    (hQ1 : ∀ n v, (∃ p, p ∈ H ∧ Q p n v) → app y (H.chkEmb n) = H.chkEmb v)
    (hdec : ∀ n, n ∈ (omega : V) → ∃ q, q ∈ k ∧ ∃ v, Q q n v) {s : H.Ext}
    (hs : ∀ x, x ∈ s ↔ ∃ q, q ∈ k ∧ x = H.chkEmb q) : ∃ a, y = ev s (H.chkEmb a) := by
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨β, hβ⟩ := H.exists_eq_chk_of_isOrd (isOrd_rk (repl omega (app y)))
  have hβO : IsOrd β := H.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk _)
  have hyβ : ∀ n q v, n ∈ (omega : V) → q ∈ k → Q q n v → v ∈ Vs β := fun n q v hn hq h => by
    have h1 := rk_mem (mem_repl_of_mem (F := app y) (H.chkEmb.mem_omega_iff.2 hn))
    rw [hQ1 n v ⟨q, hk q hq, h⟩, ← hβ, ← H.chkEmb.map_rk, H.chkEmb.mem_iff] at h1
    exact (mem_Vs hβO).2 h1
  have hs' : ∀ q, H.chkEmb q ∈ s ↔ q ∈ k := fun q =>
    (hs _).trans ⟨fun ⟨q', h1, h2⟩ => H.chkEmb.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let T : V := sep (prod (prod omega (Vs β)) ℚ.P) fun w =>
    Q (psnd w) (pfst (pfst w)) (psnd (pfst w))
  have hT : ∀ q n v, opair (opair n v) q ∈ T ↔ ((n ∈ (omega : V) ∧ v ∈ Vs β) ∧ q ∈ ℚ.P) ∧
      Q q n v := fun q n v => by
    rw [show opair (opair n v) q ∈ T ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  refine ⟨selN T, ?_⟩
  rw [← evEmb_val H.chkEmb hs']
  refine SetModel.ext fun x => ?_
  rw [EndEmb.mem_map]
  constructor
  · intro hx
    obtain ⟨n', hn', rfl⟩ := hy.mem_iff.1 hx
    obtain ⟨n, hn, rfl⟩ := H.chkEmb.exists_omega hn'
    obtain ⟨q, hq, v, h3⟩ := hdec n hn
    refine ⟨k.chkEmb (opair n v), k.mem_sel.2 ⟨_, q, (hT _ _ _).2
      ⟨⟨⟨hn, hyβ n q v hn hq h3⟩, k.mem_P hq⟩, h3⟩, hq, rfl⟩, ?_⟩
    rw [k.chkEmb_apply, evEmb_chk, H.chkEmb.map_opair, hQ1 n v ⟨q, hk q hq, h3⟩]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, q, h1, hq, rfl⟩ := k.mem_sel.1 hw
    obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).1
    rw [evEmb_chk, H.chkEmb.map_opair, hy.mem_iff]
    exact ⟨_, H.chkEmb.mem_omega_iff.2 hn, by
      rw [hQ1 n v ⟨q, hk q hq, ((hT _ _ _).1 h1).2⟩]⟩

/-- **Countable sequences are in bounded extensions.** An `ω`-sequence of elements of `V` in the
extension by the Levy collapse of an inaccessible cardinal belongs to the extension by the
restriction of the filter to a smaller ordinal. -/
theorem exists_restrict_of_seq (hδ : IsInacc δ) {y : H.Ext} (hy : IsFn y omega)
    (hy' : ∀ n, n ∈ (omega : H.Ext) → ∃ v, app y n = H.chkEmb v) :
    ∃ γ, γ ∈ δ ∧ ∃ (k : Generic (levyCol γ)) (s : H.Ext), (∀ q, q ∈ k ↔ q ∈ H ∧ q ∈ colP γ) ∧
      (∀ x, x ∈ s ↔ ∃ q, q ∈ k ∧ x = H.chkEmb q) ∧ ∃ a, y = ev s (H.chkEmb a) := by
  have hδO : IsOrd δ := hδ.1.1.1
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := H.exists_decides y
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨γ, hγ, hγQ⟩ := hδ.exists_closure_point (Q := fun q n => ∃ v, Q q n v) (by prove_def)
  have hγδ := hδO.1 γ hγ
  -- the conditions of `Col(ω, <γ)` decide the values
  have hdec : ∀ n, n ∈ (omega : V) → ∃ q, q ∈ H ∧ q ∈ colP γ ∧ ∃ v, Q q n v := fun n hn => by
    obtain ⟨q, hq, h1⟩ := H.meets' (D := fun q =>
        q ∈ colP δ ∧ ((∃ v, Q (q ∩ colS γ) n v) ∨
          ¬ ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v)) (by prove_def) fun q hq => by
      by_cases h1 : ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v
      · obtain ⟨r, hr, h2, h3⟩ := hγQ _ (inter_colS_mem hq γ) n hn h1
        have h4 := union_mem_colP (hδO.mem hγ) hγδ hr (Subset.refl _) hq h2
        refine ⟨r ∪ q, le_colR.2 ⟨h4, hq, fun z hz => mem_union.2 (.inr hz)⟩, h4, .inl ?_⟩
        rwa [show (r ∪ q) ∩ colS γ = r from SetModel.ext fun z =>
          ⟨fun hz => (mem_union.1 (mem_inter.1 hz).1).elim (fun h => h) fun h5 =>
            h2 z (mem_inter.2 ⟨h5, (mem_inter.1 hz).2⟩),
            fun hz => mem_inter.2 ⟨mem_union.2 (.inl hz), colP_subset hr hz⟩⟩]
      · exact ⟨q, (levyCol δ).isPoset.refl hq, hq, .inr h1⟩
    have hqγ := inter_colS_mem h1.1 γ
    have h2 : q ∩ colS γ ∈ H :=
      H.up hq (le_colR.2 ⟨h1.1, colP_mono hγδ _ hqγ, fun z hz => (mem_inter.1 hz).1⟩)
    rcases h1.2 with h3 | h3
    · exact ⟨_, h2, hqγ, h3⟩
    · obtain ⟨v, h4⟩ := hy' _ (H.chkEmb.mem_omega_iff.2 hn)
      obtain ⟨r, hr, h5⟩ := (hQ1 n v).2 h4
      obtain ⟨t, ht, h6, h7⟩ := H.dir hr h2
      exact (h3 ⟨t, H.mem_P ht, (le_colR.1 h7).2.2, v, hQ2 _ _ _ _ h5 h6⟩).elim
  obtain ⟨k, hk⟩ := H.exists_restrict_levyCol hδO hγ
  have hs : ∀ x, x ∈ H.gen ∩ H.chkEmb (colP γ) ↔ ∃ q, q ∈ k ∧ x = H.chkEmb q := fun x => by
    rw [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, hq, rfl⟩ := H.chkEmb.mem_map.1 h2
      exact ⟨q, (hk q).2 ⟨H.chk_mem_gen.1 h1, hq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨H.chk_mem_gen.2 ((hk q).1 hq).1, H.chkEmb.mem_iff.2 ((hk q).1 hq).2⟩
  exact ⟨γ, hγ, k, _, hk, hs, H.exists_name_of_decides k (fun q hq => ((hk q).1 hq).1) hy hQ
    (fun n v => (hQ1 n v).1) (fun n hn =>
      let ⟨q, hq, hqγ, h⟩ := hdec n hn; ⟨q, (hk q).2 ⟨hq, hqγ⟩, h⟩) hs⟩

theorem caught_levyCol (hδ : IsInacc δ) : H.chkEmb.Caught δ := fun F hF hFv => by
  obtain ⟨γ, hγ, k, s, -, hs, h⟩ := H.exists_restrict_of_seq hδ hF hFv
  exact ⟨levyCol γ, colP_mem_Vs hδ.1.1 hδ.2.1 hγ, k, s, hs, h⟩

/-- **The collapsed cardinal is `ω₁`.** -/
theorem isOmega1_chk_levyCol (hδ : IsInacc δ) : IsOmega1 (H.chkEmb δ) := by
  have hδO : IsOrd δ := hδ.1.1.1
  refine ⟨H.chkEmb.isOrd_iff.2 hδO, fun α => ⟨fun hα => ?_, fun ⟨hα, hαω⟩ => ?_⟩⟩
  · obtain ⟨β, hβ, rfl⟩ := H.chkEmb.mem_map.1 hα
    refine ⟨H.chkEmb.isOrd_iff.2 (hδO.mem hβ), ?_⟩
    -- the number of an element of `β` is the first one with this value of the generic function
    have h1 : ∀ ξ, ξ ∈ H.chkEmb β → ∃ n, n ∈ (omega : H.Ext) ∧ ∃ q, q ∈ H.gen ∧
        opair (opair (H.chkEmb β) n) ξ ∈ q := fun ξ hξ => by
      obtain ⟨ξ, hξ', rfl⟩ := H.chkEmb.mem_map.1 hξ
      obtain ⟨q, hq, n, hn, h2⟩ := H.meets' (D := fun q => ∃ n, n ∈ (omega : V) ∧
          opair (opair β n) ξ ∈ q) (by prove_def) fun q hq => by
        obtain ⟨r, hr, hqr, n, hn, ζ, h2, h3⟩ :=
          GenericPoints.exists_new (e := lam β fun x => x) hδO hβ hq hξ'
        have hζ : ζ ∈ β := (mem_colP.1 hr).2.2 _ _ _ h2
        rw [app_lam hξ', app_lam hζ] at h3
        exact ⟨r, le_colR.2 ⟨hr, hq, hqr⟩, n, hn, h3 ▸ h2⟩
      exact ⟨_, H.chkEmb.mem_omega_iff.2 hn, _, H.chk_mem_gen.2 hq, by
        rw [← H.chkEmb.map_opair, ← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h2⟩
    have h2 : ∀ ξ, ξ ∈ H.chkEmb β → _ := fun ξ hξ =>
      let ⟨n, hn, h⟩ := h1 ξ hξ
      lst_spec (P := fun n => n ∈ (omega : H.Ext) ∧ ∃ q, q ∈ H.gen ∧
        opair (opair (H.chkEmb β) n) ξ ∈ q) (isOrd_of_mem_omega hn) ⟨hn, h⟩
    refine leC_of (F := fun ξ => lst fun n => n ∈ (omega : H.Ext) ∧ ∃ q, q ∈ H.gen ∧
      opair (opair (H.chkEmb β) n) ξ ∈ q) (fun ξ hξ => (h2 ξ hξ).2.1.1) fun ξ ζ hξ hζ h3 => ?_
    obtain ⟨-, ⟨-, q, hq, h4⟩, -⟩ := h2 ξ hξ
    obtain ⟨-, ⟨-, r, hr, h5⟩, -⟩ := h2 ζ hζ
    rw [← h3] at h5
    obtain ⟨q, hq', rfl⟩ := H.mem_gen.1 hq
    obtain ⟨r, hr', rfl⟩ := H.mem_gen.1 hr
    obtain ⟨t, ht, h6, h7⟩ := H.dir hq' hr'
    obtain ⟨z, ξ, h8, h9, rfl⟩ :=
      H.chkEmb.opair_mem.1 (H.chkEmb.subset_iff.2 (le_colR.1 h6).2.2 _ h4)
    obtain ⟨z', ζ, h10, h11, rfl⟩ :=
      H.chkEmb.opair_mem.1 (H.chkEmb.subset_iff.2 (le_colR.1 h7).2.2 _ h5)
    obtain rfl := H.chkEmb.eq_iff.1 (h9.symm.trans h11)
    rw [(mem_colP.1 (H.mem_P ht)).2.1 z ξ ζ h8 h10]
  · -- a countable ordinal is not above `δ`
    refine (hα.mem_or_subset (H.chkEmb.isOrd_iff.2 hδO)).resolve_right fun h => ?_
    have h0 : H.chkEmb ∅ ∈ H.chkEmb δ := H.chkEmb.mem_iff.2 (empty_mem_lim hδ.1.1)
    obtain ⟨y, hy, h1, h2⟩ := exists_enum_omega (H.chkEmb ∅) ((leC_of_subset h).trans hαω)
    have h3 : ∀ n, n ∈ (omega : H.Ext) → app y n ∈ H.chkEmb δ := fun n hn =>
      (h1 n hn).elim (fun h => h) fun h => h ▸ h0
    obtain ⟨γ, hγ, k, s, -, hs, a, ha⟩ := H.exists_restrict_of_seq hδ hy fun n hn =>
      let ⟨v, _, hv⟩ := H.chkEmb.mem_map.1 (h3 n hn); ⟨v, hv⟩
    have hs' : ∀ q, H.chkEmb q ∈ s ↔ q ∈ k := fun q =>
      (hs _).trans ⟨fun ⟨q', h1, h2⟩ => H.chkEmb.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
    let E : EndEmb k.Ext H.Ext := evEmb H.chkEmb hs'
    have hE : ∀ x, E (k.chkEmb x) = H.chkEmb x := fun x => evEmb_chk H.chkEmb hs' x
    have hEy : E (k.val a) = y := (evEmb_val H.chkEmb hs' a).trans ha.symm
    have h4 : IsInacc (k.chkEmb δ) := k.isInacc_chk hδ (colP_mem_Vs hδ.1.1 hδ.2.1 hγ)
    have h5 : IsFunc (k.val a) omega (k.chkEmb δ) := by
      rw [← E.isFunc_iff, hEy, hE, E.map_omega]; exact hy.isFunc h3
    obtain ⟨β, hβ, h6⟩ := h4.1.2 _ h4.2.1 _ h5
    obtain ⟨n, hn, h7⟩ := h2 (E β) (by rw [← hE]; exact E.mem_iff.2 hβ)
    obtain ⟨m, hm, rfl⟩ := E.exists_omega hn
    rw [← hEy, ← E.map_app, E.eq_iff] at h7
    exact mem_irrefl β (h7 ▸ h6 m hm)

/-- The orders `Col(ω, <β)`, for `β < δ`, belong to `V_δ`. -/
theorem _root_.Larson2012.colR_mem_Vs {V : Type u} [L.Structure V] [IsZFC V] {δ β : V}
    (hl : IsLim δ) (hω : omega ∈ δ) (hβ : β ∈ δ) : colR β ∈ Vs δ := by
  have h1 := colP_mem_Vs hl hω hβ
  exact isTrans_mem_Vs hl (fun z hz => ((mem_sep (by prove_def)).1 hz).1) (prod_mem_Vs hl h1 h1)

end SetModel.Generic
