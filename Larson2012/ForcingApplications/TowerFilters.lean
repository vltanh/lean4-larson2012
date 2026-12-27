module

public import Larson2012.Basic.Forcing.UniformEvaluation
public import Larson2012.ForcingApplications.QuotientNames
public import Larson2012.StationaryTower.GenericUltrapower
public import Larson2012.StationaryTower.WellfoundedPart
public import SetModel.Reflection.WoodinModelTrees

/-!
# Generic filters in the ultrapowers of the countable tower

Let `ℙ` be a partial order, `p₀` a condition, and `X ∈ V_α` a transitive infinite set that contains
the elements and the subsets of `ℙ`. For each countable `Y ⊆ X` with `p₀ ∈ Y` there is a filter
`F(Y)` on `ℙ ∩ Y` that contains `p₀` and meets the sets `D ∈ Y` that are dense in `Y`. For a generic
filter `G ⊆ ℚ_{<α}`, the set of the `p` with `j(p) ∈ [F]_G` is a `V`-generic filter on `ℙ` that
contains `p₀` (`IsFiltFn.exists_generic`), and it belongs to `Ult(V, G)`. It has the name
`filtN ℙ α X p₀ F` (`IsFiltFn.exists_name`). The value of a name `t ∈ X` for this filter, computed
in `Ult(V, G)`, is represented by the function `valFn ℙ X p₀ F t` of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {U : Type u} [L.Structure U] [IsZF U]

/-- `s` is a filter on `P ∩ Y` that contains `p₀` and meets the sets `D ∈ Y` that are dense in
`Y`. -/
def FiltAt (s P R Y p₀ : U) : Prop :=
  p₀ ∈ s ∧ (∀ p, p ∈ s → p ∈ P ∧ p ∈ Y) ∧ (∀ p, p ∈ s → ∀ q, q ∈ Y → Le P R p q → q ∈ s) ∧
  (∀ p, p ∈ s → ∀ q, q ∈ s → ∃ r, r ∈ s ∧ Le P R r p ∧ Le P R r q) ∧
  ∀ D, D ∈ Y → (∀ p, p ∈ Y → p ∈ P → ∃ d, d ∈ D ∧ d ∈ Y ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ s

theorem UP.filtAt : UP.{u} fun _ (c : Fin 5 → _) => FiltAt (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold FiltAt; prove_up

@[defn] protected theorem DP.filtAt {n : ℕ} {f g h k l : (Fin n → U) → U} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => FiltAt (f c) (g c) (h c) (k c) (l c) := by
  have h1 := (UP.filtAt.dp ⟨U⟩).subst (t := ![f, g, h, k, l])
    (Fin.cases hf (Fin.cases hg (Fin.cases hh (Fin.cases hk (Fin.cases hl nofun)))))
  exact h1

theorem exists_filtAt {P R Y p₀ : U} (hP : IsPoset P R) (hY : Y ≼ᶜ omega) (h0 : p₀ ∈ P)
    (h0' : p₀ ∈ Y) : ∃ s, FiltAt s P R Y p₀ := by
  have hle : ∀ p q, Le (P ∩ Y) R p q ↔ p ∈ Y ∧ q ∈ Y ∧ Le P R p q := fun p q => by
    unfold Le; rw [mem_inter, mem_inter]; tauto
  have hP' : IsPoset (P ∩ Y) R :=
    ⟨⟨p₀, mem_inter.2 ⟨h0, h0'⟩⟩, fun p hp => (hle p p).2
      ⟨(mem_inter.1 hp).2, (mem_inter.1 hp).2, hP.refl (mem_inter.1 hp).1⟩, fun p q r h1 h2 => by
      rw [hle] at h1 h2 ⊢; exact ⟨h1.1, h2.2.1, hP.trans h1.2.2 h2.2.2⟩⟩
  have hPc : P ∩ Y ≼ᶜ omega := (leC_of_subset fun _ hx => (mem_inter.1 hx).2).trans hY
  have hDc : repl Y (fun D => D ∩ Y) ≼ᶜ omega :=
    (repl_leC_of_leC_ord isOrd_omega hY (F := fun D => D ∩ Y) (by prove_def)).trans hY
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_genIn hP' hPc hDc (mem_inter.2 ⟨h0, h0'⟩)
  refine ⟨s, h1, fun p hp => mem_inter.1 (h2 p hp), fun p hp q hq hpq =>
    h3 p hp q ((hle p q).2 ⟨(mem_inter.1 (h2 p hp)).2, hq, hpq⟩), fun p hp q hq => ?_,
    fun D hD hd => ?_⟩
  · obtain ⟨r, hr, h6, h7⟩ := h4 p hp q hq
    exact ⟨r, hr, ((hle _ _).1 h6).2.2, ((hle _ _).1 h7).2.2⟩
  · obtain ⟨d, h6, h7⟩ := h5 (D ∩ Y) ((mem_repl).2 ⟨D, hD, rfl⟩) fun p hp => by
      obtain ⟨d, h6, h7, h8⟩ := hd p (mem_inter.1 hp).2 (mem_inter.1 hp).1
      exact ⟨d, mem_inter.2 ⟨h6, h7⟩, (hle _ _).2 ⟨h7, (mem_inter.1 hp).2, h8⟩⟩
    exact ⟨d, (mem_inter.1 h6).1, h7⟩

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {α X p₀ : V}
  {h : Suits (some omega) α}

/-- The set of the countable subsets of `X` that contain `p₀`. -/
noncomputable def cntAt (X p₀ : V) : V := sep (pkEq X omega) fun Y => p₀ ∈ Y

@[defn] protected theorem DT.cntAt {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cntAt (f c) (g c) := by unfold Larson2012.cntAt; prove_def

/-- The function `F` maps each countable `Y ⊆ X` with `p₀ ∈ Y` to a filter on `ℙ ∩ Y` that contains
`p₀` and meets the sets `D ∈ Y` that are dense in `Y`. -/
def IsFiltFn (ℙ : ForcingNotion V) (X p₀ F : V) : Prop :=
  IsFn F (cntAt X p₀) ∧ ∀ Y, Y ∈ cntAt X p₀ → FiltAt (app F Y) ℙ.P ℙ.R Y p₀

@[defn] protected theorem DP.isFiltFn {n : ℕ} {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hk : DT k) : DP fun c => IsFiltFn ℙ (f c) (g c) (k c) := by unfold IsFiltFn; prove_def

theorem exists_isFiltFn (X : V) (h0 : p₀ ∈ ℙ.P) : ∃ F, IsFiltFn ℙ X p₀ F :=
  exists_fn (R := fun Y s => FiltAt s ℙ.P ℙ.R Y p₀) (cntAt X p₀) fun _ hY =>
    exists_filtAt ℙ.isPoset (mem_pkEq.1 ((mem_sep).1 hY).1).2.1 h0 ((mem_sep).1 hY).2

/-- The name of the set of the `p ∈ ℙ` with `j(p) ∈ [F]_G`. -/
noncomputable def filtN (ℙ : ForcingNotion V) (α X p₀ F : V) : V :=
  selN (sep (prod ℙ.P (tow (some omega) α)) fun z =>
    psnd z = sep (cntAt X p₀) (fun Y => pfst z ∈ app F Y) ∧ sUnion (psnd z) = X)

@[defn] protected theorem DT.filtN {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => filtN ℙ α X (f c) (g c) := by unfold Larson2012.filtN; prove_def

theorem onLevel_cntAt (hX : X ∈ Vs α) (hω : omega ≼ᶜ X) (h0 : p₀ ∈ X)
    (G : Generic (towF (some omega) α h)) : OnLevel G X (cntAt X p₀) := by
  have hF : Fits (some omega) X :=
    ⟨nonempty_iff.2 ⟨p₀, h0⟩, fun κ hκ => Option.some.inj hκ ▸ hω⟩
  have h1 : pkEq X omega ∈ G := gen_subs_of_fits (meetsSize_countable G) hX hF
  have h2 : sUnion (pkEq X omega) = X := h.sUnion_subs hF
  have h3 := gen_fine h1 (x := p₀) (h2.symm ▸ h0)
  rwa [h2] at h3

/-- The image of `F(Y) ∩ Y` under the transitive collapse of `X ∩ Y`. The function
`Y ↦ filtCol ℙ X F Y` represents the generic filter as a subset of the wellfounded part. -/
noncomputable def filtCol (ℙ : ForcingNotion V) (X F Y : V) : V :=
  repl (app F Y ∩ (ℙ.P ∩ Y)) (col (X ∩ Y))

@[defn] protected theorem DT.filtCol {n : ℕ} {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hk : DT k) : DT fun c => filtCol ℙ (f c) (g c) (k c) := by
  unfold Larson2012.filtCol; prove_def

/-- The function that maps `Y` to the value of the image of the name `t` under the transitive
collapse of `X ∩ Y`, for the image of the filter `F(Y)`. -/
noncomputable def valFn (ℙ : ForcingNotion V) (X p₀ F t : V) : V :=
  lam (cntAt X p₀) fun Y => ev (filtCol ℙ X F Y) (col (X ∩ Y) t)

@[defn] protected theorem DT.valFn {n : ℕ} {f g k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hk : DT k) (hl : DT l) : DT fun c => valFn ℙ (f c) (g c) (k c) (l c) := by
  unfold Larson2012.valFn; prove_def

/-- A function on a condition `a ∈ G` represents the same element as `Y ↦ F(Y)`. -/
theorem cl_lam_app {o : Option V} {h : Suits o α} {G : Generic (towF o α h)} {a F : V} (ha : a ∈ G)
    (hF : IsFn F a) : cl G F = cl G (lam a (app F)) := by
  rw [cl_eq_iff_sep ha hF (isFn_lam _)]
  refine (gen_mono ha (fun Y hY => (mem_sep).2 ⟨hY, (app_lam hY).symm⟩) fun Y hY => ?_)
  exact gen_subset ha _ ((mem_sep).1 hY).1

/-- The function `F` that maps each `Y` to a filter on `ℙ ∩ Y` that meets the sets `D ∈ Y` that are
dense in `Y` represents a set whose inverse image under `j` is a `V`-generic filter. -/
theorem IsFiltFn.exists_generic {F : V} (hF : IsFiltFn ℙ X p₀ F) (hX : X ∈ Vs α)
    (hω : omega ≼ᶜ X) (hP : power ℙ.P ⊆ X) (hPX : ℙ.P ⊆ X) (h0 : p₀ ∈ ℙ.P)
    (G : Generic (towF (some omega) α h)) : ∃ k : Generic ℙ, p₀ ∈ k ∧
      ∀ p, p ∈ k ↔ p ∈ ℙ.P ∧ (uf G).j p ∈ cl G F := by
  obtain ⟨ha, hU⟩ := onLevel_cntAt hX hω (hPX _ h0) G
  have h2 : FiltAt (cl G F) ((uf G).j ℙ.P) ((uf G).j ℙ.R) (im G X)
      ((uf G).j p₀) := by
    rw [cl_lam_app ha hF.1, im_eq ha (fun x hx => by rwa [hU]), ← cl_const ha,
      ← cl_const ha, ← cl_const ha]
    refine up_lam_of UP.filtAt ha (F := ![app F, fun _ => ℙ.P, fun _ => ℙ.R, fun Y => X ∩ Y,
      fun _ => p₀]) ?_ fun Y hY => ?_
    · exact Fin.cases (by simp; prove_def) (Fin.cases (.const _) (Fin.cases (.const _)
        (Fin.cases (by simp; prove_def) (Fin.cases (.const _) nofun))))
    · have h3 := hF.2 Y hY
      have h4 : X ∩ Y = Y := SetModel.ext fun x => mem_inter.trans
        ⟨fun h => h.2, fun h => ⟨(mem_pkEq.1 ((mem_sep).1 hY).1).1 x h, h⟩⟩
      simpa [h4] using h3
  -- the elements of `[F]_G` are the `j(p)` for `p` in the filter
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2
  have h8 : ∀ z, z ∈ cl G F → ∃ p, p ∈ ℙ.P ∧ z = (uf G).j p :=
      fun z hz => by
    obtain ⟨p, -, rfl⟩ := (mem_im hX).1 (h4 z hz).2
    exact ⟨p, j_mem_j_iff.1 (h4 _ hz).1, rfl⟩
  have hj : ∀ {p}, p ∈ ℙ.P → (uf G).j p ∈ im G X := fun hp => (j_mem_im hX).2 (hPX _ hp)
  have hle : ∀ p q, Le ((uf G).j ℙ.P) ((uf G).j ℙ.R) ((uf G).j p) ((uf G).j q) ↔ Le ℙ.P ℙ.R p q :=
    fun p q => up_j_iff (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) (uf G)
      ![ℙ.P, ℙ.R, p, q]
  refine ⟨⟨{p | p ∈ ℙ.P ∧ (uf G).j p ∈ cl G F}, fun h => h.1,
    fun {p q} h9 h10 => ⟨h10.2.1, h5 _ h9.2 _ (hj h10.2.1) ((hle p q).2 h10)⟩,
    fun {p q} h9 h10 => ?_, fun D hD => ?_⟩, ⟨h0, h3⟩, fun p => Iff.rfl⟩
  · obtain ⟨z, hz, h11, h12⟩ := h6 _ h9.2 _ h10.2
    obtain ⟨r, hr, rfl⟩ := h8 z hz
    exact ⟨r, ⟨hr, hz⟩, (hle _ _).1 h11, (hle _ _).1 h12⟩
  · have hD' : sep ℙ.P (fun d => d ∈ D) ∈ X := hP _ (mem_power.2 fun d hd => ((mem_sep).1 hd).1)
    obtain ⟨z, h11, h12⟩ := h7 _ ((j_mem_im hX).2 hD') fun z hz hz' => by
      obtain ⟨p, -, rfl⟩ := (mem_im hX).1 hz
      obtain ⟨d, hd, h13⟩ := hD p (j_mem_j_iff.1 hz')
      exact ⟨_, j_mem_j_iff.2 ((mem_sep).2 ⟨h13.1, hd⟩), hj h13.1, (hle _ _).2 h13⟩
    obtain ⟨d, hd, rfl⟩ := h8 z h12
    exact ⟨d, ((mem_sep).1 (j_mem_j_iff.1 h11)).2, hd, h12⟩

/-- **A name for a generic filter that belongs to the ultrapower.** For every condition `p₀`, the
name `filtN ℙ α X p₀ F` is a `ℚ_{<α}`-name `σ` for a `V`-generic filter on `ℙ` that contains `p₀`,
and `σ_G` belongs to `Ult(V, G)`, as a subset `u` of the wellfounded part. The value of a name
`t ∈ X` for the filter `u` is represented by `valFn ℙ X p₀ F t`. -/
theorem IsFiltFn.exists_name [Countable V] {F : V} (hF : IsFiltFn ℙ X p₀ F) (hX : X ∈ Vs α)
    (ht : IsTrans X) (hω : omega ≼ᶜ X) (hP : power ℙ.P ⊆ X) (hPX : ℙ.P ⊆ X) (h0 : p₀ ∈ ℙ.P) :
    ∃ hσ : NamesGen (towF (some omega) α h) ℙ (filtN ℙ α X p₀ F), (∀ G, p₀ ∈ hσ.gen G) ∧
      ∀ G, ∃ u : (uf G).Ult, (∀ p, p ∈ Vs α → (wf G p ∈ u ↔ p ∈ hσ.gen G)) ∧
        ∀ t, t ∈ X → ev u (wf G t) = cl G (valFn ℙ X p₀ F t) := by
  have h1 := hF.exists_generic (h := h) hX hω hP hPX h0
  have h2 : ∀ (G : Generic (towF (some omega) α h)) p, p ∈ ℙ.P →
      (G.chkEmb p ∈ G.val (filtN ℙ α X p₀ F) ↔ (uf G).j p ∈ cl G F) := fun G p hp => by
    obtain ⟨ha, hU⟩ := onLevel_cntAt hX hω (hPX _ h0) G
    have h3 : (uf G).j p ∈ cl G F ↔ OnLevel G X (sep (cntAt X p₀) fun Y => p ∈ app F Y) := by
      rw [← cl_const ha, cl_mem_iff_sep ha (isFn_lam _) hF.1, hU]
      refine iff_of_eq (congrArg _ (SetModel.ext fun Y => ?_))
      rw [mem_sep, mem_sep]
      exact and_congr_right fun hY => by rw [app_lam hY]
    rw [h3]
    refine G.mem_sel.trans ⟨fun ⟨q, b, h4, h5, h6⟩ => ?_, fun h4 => ⟨p, _, (mem_sep).2
      ⟨opair_mem_prod.2 ⟨hp, G.mem_P h4.1⟩, ?_⟩, h4.1, rfl⟩⟩
    · obtain rfl := G.chkEmb.eq_iff.1 h6
      have h7 := ((mem_sep).1 h4).2
      simp only [pfst_opair, psnd_opair] at h7
      exact h7.1 ▸ ⟨h5, h7.2⟩
    · simp only [pfst_opair, psnd_opair]; exact ⟨trivial, h4.2⟩
  have h3 : ∀ (G : Generic (towF (some omega) α h)) x, x ∈ G.val (filtN ℙ α X p₀ F) →
      ∃ p, p ∈ ℙ.P ∧ x = G.chkEmb p := fun G x hx => by
    obtain ⟨p, b, h4, -, h5⟩ := G.mem_sel.1 hx
    exact ⟨p, (opair_mem_prod.1 ((mem_sep).1 h4).1).1, h5⟩
  have hσ : NamesGen (towF (some omega) α h) ℙ (filtN ℙ α X p₀ F) := fun G => by
    obtain ⟨k, -, hk⟩ := h1 G
    refine ⟨k, fun x => ⟨fun hx => ?_, fun ⟨p, hp, hx⟩ => ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := h3 G x hx
      exact ⟨p, (hk p).2 ⟨hp, (h2 G p hp).1 hx⟩, rfl⟩
    · exact hx ▸ (h2 G p (k.mem_P hp)).2 ((hk p).1 hp).2
  have h4 : ∀ G p, p ∈ hσ.gen G ↔ p ∈ ℙ.P ∧ (uf G).j p ∈ cl G F := fun G p =>
    ⟨fun hp => ⟨(hσ.gen G).mem_P hp, (h2 G p ((hσ.gen G).mem_P hp)).1 (hσ.mem_gen.1 hp)⟩,
      fun hp => hσ.mem_gen.2 ((h2 G p hp.1).2 hp.2)⟩
  have hPα : ℙ.P ∈ Vs α := isTrans_mem_Vs h.lim hPX hX
  refine ⟨hσ, fun G => ?_, fun G =>
    ⟨repl (cl G F ∩ im G ℙ.P) (col (im G X)), fun p hp => ?_, fun t ht' => ?_⟩⟩
  · obtain ⟨k, hk0, hk⟩ := h1 G
    exact (h4 G p₀).2 ((hk p₀).1 hk0)
  · rw [mem_repl, h4]
    constructor
    · rintro ⟨z, hz, h5⟩
      obtain ⟨q, hq, rfl⟩ := (mem_im hPα).1 (mem_inter.1 hz).2
      rw [← wf_eq hX ht (hPX _ hq), wf_eq_wf_iff hp (h.mem_Vs_of_mem hq hPα)] at h5
      exact h5 ▸ ⟨hq, (mem_inter.1 hz).1⟩
    · rintro ⟨hq, h5⟩
      exact ⟨_, mem_inter.2 ⟨h5, (j_mem_im hPα).2 hq⟩, wf_eq hX ht (hPX _ hq)⟩

  · obtain ⟨ha, hU⟩ := onLevel_cntAt hX hω (hPX _ h0) G
    have hXa : X ⊆ sUnion (cntAt X p₀) := fun x hx => by rwa [hU]
    rw [wf_eq_cl_col ht ht' ha hXa, cl_lam_app ha hF.1, im_eq ha hXa,
      im_eq ha (Subset.trans hPX hXa)]
    have h5 := ut_lam (t := fun _ (c : Fin 3 → _) => repl (c 0 ∩ c 1) (col (c 2))) (by prove_up) ha
      (F := ![app F, fun Y => ℙ.P ∩ Y, fun Y => X ∩ Y]) (Fin.cases (by simp; prove_def)
        (Fin.cases (by simp; prove_def) (Fin.cases (by simp; prove_def) nofun)))
    have h6 := ut_lam (t := fun _ (c : Fin 2 → _) => ev (c 0) (c 1)) (by prove_up) ha
      (F := ![filtCol ℙ X F, fun Y => col (X ∩ Y) t]) (Fin.cases (by simp; prove_def)
        (Fin.cases (by simp; prove_def) nofun))
    exact (congrArg (fun u => ev u _) h5).trans h6

end Larson2012
