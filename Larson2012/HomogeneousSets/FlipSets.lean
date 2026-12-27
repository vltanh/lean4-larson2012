module

public import Larson2012.External.FengMagidorWoodin.PropertyOfBaire
public import Larson2012.ForcingApplications.Equivalence
public import SetModel.UniversallyBaire.FlipOfChoice
public import SetModel.Determinacy.RepresentedOrdinals
public import SetModel.Forcing.Prikry

/-!
# A set of reals without trees for one Cohen real (Section 8, 8.12)

A flip set is a set of reals whose membership changes whenever one digit is changed from `0` to `1`.
The axiom of choice gives a flip set (`exists_flip_of_pick` of SetModel). If two trees project to
complements after forcing with `Col(ω, ω)`, then the projection of the first one has the property of
Baire, and a flip set does not have it (`not_complProj_of_flip`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

variable (V) in
/-- The name of the generic real for `Col(ω, ω)`: the condition `p` gives the elements of `p`. -/
noncomputable def cohN : V :=
  sep (prod (FinSeq omega) (prod omega omega)) fun w => psnd w ∈ pfst w

theorem mem_cohN {p z : V} : opair p z ∈ cohN V ↔ p ∈ FinSeq (omega : V) ∧ z ∈ p := by
  rw [cohN, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, prod_mono (mem_omega_subset (mem_FinSeq_dom h.1).1)
    (Subset.refl _) z ((mem_FinSeq_dom h.1).2.1 z h.2)⟩, h.2⟩⟩

theorem coh_cohN : Coh (colSeq (omega : V)).P (colSeq (omega : V)).R (cohN V) := by
  refine ⟨fun z hz => ((mem_sep).1 hz).1, fun r q q' k m m' h1 h2 h3 h4 => ?_⟩
  obtain ⟨hr, -, h5⟩ := le_colSeq.1 h1
  obtain ⟨-, -, h6⟩ := le_colSeq.1 h2
  have h7 := h5 _ (mem_cohN.1 h3).2
  have h8 := h6 _ (mem_cohN.1 h4).2
  have h9 := (mem_FinSeq_dom hr).2
  have h10 := (opair_mem_prod.1 (h9.1 _ h7)).1
  exact ((h9.opair_mem_iff h10).1 h7).trans ((h9.opair_mem_iff h10).1 h8).symm

/-- The filter of the finite restrictions of the real `x`. -/
noncomputable def cohG (x : V) : V := sep (FinSeq omega) fun p => p ⊆ x

@[defn] protected theorem DT.cohG {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cohG (f c) := by unfold Larson2012.cohG; prove_def

theorem mem_cohG {x p : V} : p ∈ cohG x ↔ p ∈ FinSeq (omega : V) ∧ p ⊆ x :=
  mem_sep (P := fun p => p ⊆ x)

theorem mem_nb_iff_subset {x s : V} (hs : s ∈ FinSeq (omega : V)) :
    x ∈ nb s ↔ IsFunc x omega omega ∧ s ⊆ x := by
  rw [mem_nb]
  refine and_congr_right fun hx => ⟨fun h => h ▸ rst_subset, fun h => ?_⟩
  obtain ⟨hn, hs'⟩ := mem_FinSeq_dom hs
  have hn' := mem_omega_subset hn
  refine (hx.rst hn').ext hs' fun k hk => ?_
  rw [hx.app_rst hn' hk]
  exact ((hx.opair_mem_iff (hn' k hk)).1 (h _ (hs'.opair_app_mem hk))).symm

/-- The filter of the restrictions of a real belongs to the space of the name of the generic real,
and it gives this real. -/
theorem cohG_mem_spc {x : V} (hx : IsFunc x omega omega) : rdn (cohN V) (cohG x) = x ∧
    cohG x ∈ spc (colSeq (omega : V)).P (colSeq (omega : V)).R (cohN V) := by
  have h1 : rdn (cohN V) (cohG x) = x := ext fun z => by
    constructor
    · intro hz
      obtain ⟨k, m, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      obtain ⟨-, q, hq, h1⟩ := opair_mem_rdn.1 hz
      exact (mem_cohG.1 hq).2 _ (mem_cohN.1 h1).2
    · intro hz
      obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (hx.1 z hz)
      have h2 := hx.rst_mem_FinSeq (succ_mem_omega hk)
      exact opair_mem_rdn.2 ⟨⟨hk, hm⟩, rst x (succ k), mem_cohG.2 ⟨h2, rst_subset⟩,
        mem_cohN.2 ⟨h2, mem_rst_iff.2 ⟨hz, k, by simp, m, rfl⟩⟩⟩
  refine ⟨h1, mem_spc.2 ⟨⟨fun p hp => (mem_cohG.1 hp).1, ⟨∅, mem_cohG.2 ⟨empty_mem_FinSeq _,
    fun z hz => (notMem_empty z hz).elim⟩⟩, fun p q hp hpq => ?_, fun p q hp hq => ?_⟩,
      h1.symm ▸ hx⟩⟩
  · obtain ⟨-, h2, h3⟩ := le_colSeq.1 hpq
    exact mem_cohG.2 ⟨h2, Subset.trans h3 (mem_cohG.1 hp).2⟩
  · obtain ⟨hp1, hp2⟩ := mem_cohG.1 hp
    obtain ⟨hq1, hq2⟩ := mem_cohG.1 hq
    obtain ⟨N, hN, h2, h3⟩ := exists_omega_max (mem_FinSeq_dom hp1).1 (mem_FinSeq_dom hq1).1
    have h4 := hx.rst_mem_FinSeq hN
    have h5 : ∀ {t}, t ∈ FinSeq (omega : V) → t ⊆ x → dom t ⊆ N → t ⊆ rst x N :=
      fun {t} ht htx h z hz => by
        obtain ⟨k, m, hk, -, rfl⟩ := mem_prod.1 ((mem_FinSeq_dom ht).2.1 z hz)
        exact mem_rst_iff.2 ⟨htx _ hz, k, h k hk, m, rfl⟩
    exact ⟨rst x N, mem_cohG.2 ⟨h4, rst_subset⟩, le_colSeq.2 ⟨h4, hp1, h5 hp1 hp2 h2⟩,
      le_colSeq.2 ⟨h4, hq1, h5 hq1 hq2 ((isOrd_of_mem_omega hN).1 _ h3)⟩⟩

/-- **A flip set has no trees for `Col(ω, ω)`.** If the change of one digit from `0` to `1` always
changes the membership in `p[S]`, then no tree `T` projects to the complement of `p[S]` after
forcing with `Col(ω, ω)`. -/
theorem not_complProj_of_flip [Countable V] {S T γ : V} (hS : IsTreeOn S γ) (hT : IsTreeOn T γ)
    (h : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ →
      (z ∈ proj S γ ↔ flp n z ∉ proj S γ)) : ¬ ComplProj (colSeq omega) S T γ := fun hc => by
  obtain ⟨U, N, hU, hN, h1⟩ := exists_witBP_of_complProj hS hT hc coh_cohN
  -- the nowhere dense sets of reals
  let N' : V := lam omega fun k => sep (Rl V) fun x => cohG x ∈ app N k
  have hN' : ∀ {k x}, k ∈ (omega : V) → IsFunc x omega omega → x ∉ app N' k → cohG x ∉ app N k :=
    fun {k x} hk hx h2 h3 => h2 (by
      rw [show app N' k = _ from app_lam hk]; exact (mem_sep).2 ⟨mem_Rl.2 hx, h3⟩)
  have hnwd : ∀ k, k ∈ (omega : V) → IsNwd (opR V) (app N' k) := fun k hk O hO ⟨x, hx⟩ => by
    obtain ⟨n, hn, h2⟩ := (mem_opR.1 hO).2 x hx
    have hxf := mem_Rl.1 ((mem_opR.1 hO).1 x hx)
    obtain ⟨r, h3, h4⟩ := hN k hk _ (hxf.rst_mem_FinSeq hn)
    obtain ⟨hr, h5, h6⟩ := le_colSeq.1 h3
    refine ⟨nb r, nb_mem_opR hr, exists_mem_nb hr, fun y hy => ?_, fun y hy h7 => ?_⟩
    · obtain ⟨hy1, hy2⟩ := (mem_nb_iff_subset hr).1 hy
      have h8 := (mem_nb.1 ((mem_nb_iff_subset h5).2 ⟨hy1, Subset.trans h6 hy2⟩)).2
      rw [(hxf.rst (mem_omega_subset hn)).dom_eq] at h8
      exact h2 y (mem_Rl.2 hy1) h8
    · obtain ⟨hy1, hy2⟩ := (mem_nb_iff_subset hr).1 hy
      rw [show app N' k = _ from app_lam hk] at h7
      exact h4 _ (cohG_mem_spc hy1).2 (mem_cohG.2 ⟨hr, hy2⟩) ((mem_sep).1 h7).2
  -- a finite sequence that decides the open set
  obtain ⟨s, hs, b, hb⟩ : ∃ s, s ∈ FinSeq (omega : V) ∧ ∃ b : Prop, ∀ x, x ∈ nb s →
      (cohG x ∈ U ↔ b) := by
    by_cases hU0 : ∃ x, IsFunc x omega omega ∧ cohG x ∈ U
    · obtain ⟨x, hx, hxU⟩ := hU0
      obtain ⟨q, hq, h2⟩ := (mem_opn.1 hU).2 _ hxU
      have hq' := (mem_cohG.1 hq).1
      refine ⟨q, hq', True, fun y hy => iff_true_intro ?_⟩
      obtain ⟨hy1, hy2⟩ := (mem_nb_iff_subset hq').1 hy
      exact h2 _ (cohG_mem_spc hy1).2 (mem_cohG.2 ⟨hq', hy2⟩)
    · exact ⟨∅, empty_mem_FinSeq _, False, fun x hx => iff_false_intro fun h2 =>
        hU0 ⟨x, (mem_nb.1 hx).1, h2⟩⟩
  have key : ∀ x, x ∈ nb s → (∀ k, k ∈ (omega : V) → x ∉ app N' k) → (x ∈ proj S γ ↔ b) :=
    fun x hx h2 => by
      have hxf := (mem_nb.1 hx).1
      obtain ⟨h3, h4⟩ := cohG_mem_spc hxf
      rw [← hb x hx, ← h1 _ h4 fun k hk => hN' hk hxf (h2 k hk), h3]
  -- two reals that extend it and differ at one digit
  obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
  have hs0 := snoc_mem_FinSeq hs (empty_mem_omega (V := V))
  obtain ⟨z, hz, h2⟩ := exists_avoid_flp (n := dom s) hnwd hs0
  obtain ⟨hzf, hz'⟩ := (mem_nb_iff_subset hs0).1 hz
  have hzs : z ∈ nb s := (mem_nb_iff_subset hs).2 ⟨hzf, Subset.trans (subset_snoc s ∅) hz'⟩
  have hz0 : app z (dom s) = ∅ := ((hzf.opair_mem_iff hn).1
    (hz' _ ((opair_mem_snoc hsf).2 (.inr ⟨rfl, rfl⟩)))).symm
  have hz1 : flp (dom s) z ∈ nb s := by
    refine mem_nb.2 ⟨isFunc_flp hzf, ?_⟩
    rw [rst_flp hzf (mem_omega_subset hn), (mem_nb.1 hzs).2]
    refine (isFunc_flp hsf).ext hsf fun i hi => app_flp_ne hi ?_
    rintro rfl; exact mem_irrefl _ hi
  have h3 := key z hzs fun k hk => (h2 k hk).1
  have h4 := key _ hz1 fun k hk => (h2 k hk).2
  have h5 := h _ hn z hzf hz0
  tauto

/-- There is a set of reals such that the change of one digit from `0` to `1` always changes the
membership in it. -/
theorem exists_flip_set : ∃ A : V, A ⊆ Rl V ∧ ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega →
    app z n = ∅ → (z ∈ A ↔ flp n z ∉ A) := by
  obtain ⟨g, hg⟩ := exists_choice (Rl V)
  exact exists_flip_of_pick (G := app g) fun C hC ⟨x, hx⟩ =>
    hg C hC fun h => notMem_empty x (h ▸ hx)

end Larson2012
