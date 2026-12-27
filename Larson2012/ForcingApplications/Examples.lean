module

public import Larson2012.Basic.SetTheory.StationaryOrdinals
public import Larson2012.ForcingApplications.Factors
public import Larson2012.ForcingApplications.IterationExtensions
public import Larson2012.Wellfoundedness.CollapseMap
public import Larson2012.External.Presat.Iteration
public import Larson2012.External.Presat.IteratedHull
public import Larson2012.Wellfoundedness.Closure
public import SetModel.Reflection.CompareTrees
public import SetModel.Suslin.TreeTypes

/-!
# Applications below a Woodin cardinal (Section 4, 4.5 to 4.7)

Theories are sets of codes of sentences, in the coding of `SetModel.SetTheory.Satisfaction`: the
sentence with the code `c` is true in `(M, ∈)` if and only if `∅ ∈ Sat M c`.

* `theorem4_5`: a theory that holds in some `V_α` of an extension by `ℙ`, for `α > 0`, holds in some
  `V_β`, for `β > 0`, of a further extension of each extension by `ℚ`. The step in the generic
  ultrapower is `forces_modelsTh_image`.
* `cofPts`, `example4_6`, `example4_6_extension`: the condition that changes the cofinality of a
  regular cardinal `λ` to `γ`.
* `realColl`, `example4_7`, `example4_7_extension`: the condition that adds a real from which `V_κ`
  is constructible, for a measurable cardinal `κ`. The iterated hulls of a countable elementary
  submodel, and the iteration of its transitive collapse, are in `example4_7_iteration`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u v

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `(M, ∈) ⊨ T`, for a set `T` of codes of sentences: the empty assignment satisfies every element
of `T` in `(M, ∈)`. -/
def ModelsTh (M T : V) : Prop := ∀ c, c ∈ T → ∅ ∈ Sat M c

section

theorem up_modelsTh : UP.{u} fun _ (c : Fin 2 → _) => ∀ x, x ∈ c 1 → ∅ ∈ Sat (Vs (c 0)) x := by
  prove_up

/-- The levels of the cumulative hierarchy are preserved by an isomorphism with a transitive class
that contains the elements of the level. -/
theorem map_Vs_of_forall {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (E : EndEmb W U) {β : W} (hβ : IsOrd β) (h : ∀ x, x ∈ Vs (E β) → ∃ w, x = E w) :
    E (Vs β) = Vs (E β) := E.eq_of fun u =>
  ⟨fun hu => by obtain ⟨w, rfl⟩ := h u hu; exact ⟨w, (E.mem_Vs_iff hβ).1 hu, rfl⟩,
    fun ⟨w, hw, h1⟩ => h1 ▸ (E.mem_Vs_iff hβ).2 hw⟩

theorem ModelsTh.map {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] (E : EndEmb W U) {M T : W} (h : ModelsTh M T) : ModelsTh (E M) (E T) :=
  E.forall_mem.2 fun c hc => by
    rw [← E.map_Sat, ← E.map_empty, E.mem_iff]
    exact h c hc

/-- The embedding of the extension of a transitive class `W` of `U`, by the trace of a generic
filter over `U`. Its range contains the values of the names in `W`. -/
theorem exists_pullEmb_val {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) {ℙ : ForcingNotion W} (K : Generic (e.mapF ℙ)) :
    ∃ E : EndEmb (K.pull e).Ext K.Ext, ∀ a, E ((K.pull e).val a) = K.val (e a) :=
  ⟨Generic.evEmb (G := K.pull e) (K.chkEmb.comp e) (g := K.gen) fun q => by
    rw [EndEmb.comp_apply]
    exact K.chk_mem_gen, fun a => (Generic.evEmb_val (G := K.pull e) (K.chkEmb.comp e) _ a).trans
      (K.ev_gen _)⟩

variable {δ α T : V}

/-- The Woodin cardinal `δ` is regular in `V[G]`: it is regular in `M`, since `j(δ) = δ`, and `M`
contains the functions of `V[G]` from smaller ordinals to `δ`. -/
theorem isReg_chk_tower (hδ : IsWoodin δ) {h : Suits none δ} (G : Generic (towF none δ h)) :
    IsReg (G.chkEmb δ) := by
  obtain ⟨-, π, hπ, h1, h2, -⟩ := corollary3_11 hδ G
  refine ⟨G.chkEmb.isLim_iff.2 h.lim, G.chkEmb.forall_mem.2 fun γ hγ f hf => ?_⟩
  obtain ⟨u, rfl⟩ := h2 γ hγ f hf.isFn fun y hy => by
    obtain ⟨x, hx⟩ := mem_ran.1 hy
    have h3 := (opair_mem_prod.1 (hf.1 _ hx)).2
    rw [← h1, ← hπ.emb_apply] at h3
    obtain ⟨w, -, rfl⟩ := hπ.emb.mem_map.1 h3
    exact ⟨w, rfl⟩
  have h4 : IsReg ((uf G).j δ) :=
    (up_j_iff (P := fun _ c => IsReg (c 0)) (by prove_up) (uf G) ![δ]).2 hδ.1.1
  rw [← h1, ← hπ.map_wf (ord_mem_Vs h.lim hγ)] at hf
  have h5 : wf G γ ∈ (uf G).j δ := by
    rw [← hπ.mem_iff, hπ.map_wf (ord_mem_Vs h.lim hγ), h1]; exact G.chkEmb.mem_iff.2 hγ
  obtain ⟨β, hβ, h6⟩ := h4.2 _ h5 u (hπ.emb.isFunc_iff.1 hf)
  refine ⟨π β, by rw [← h1]; exact (hπ.mem_iff _ _).2 hβ, ?_⟩
  rw [← hπ.map_wf (ord_mem_Vs h.lim hγ)]
  exact hπ.emb.forall_mem.2 fun ξ hξ => by
    have h7 := hπ.emb.mem_iff.2 (h6 ξ hξ)
    rwa [hπ.emb.map_app] at h7

variable [Countable V]

/-- **Proof of Theorem 4.5** (`thm:4.5-image`). If `ℙ ∈ V_δ` forces `V_α ⊨ T`, for `α > 0`, then in
`V[G]` the partial order `j(ℙ)` forces `V_{j(α)} ⊨ T`, and `j(α) > 0`. It forces this in `M`, and
every element of rank less than `j(α)` of an extension of `V[G]` by `j(ℙ)` has a name in
`V_δ^{V[G]} = V_δ^M`. -/
theorem forces_modelsTh_image (hδ : IsWoodin δ) (hα₀ : ∅ ∈ α) (hα : α ∈ δ) {ℙ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ H : Generic ℙ, ModelsTh (Vs (H.chkEmb α)) (H.chkEmb T)) {h : Suits none δ}
    (G : Generic (towF none δ h)) : ∃ 𝕊 : ForcingNotion G.Ext, ∀ K : Generic 𝕊,
      ∃ β, IsOrd β ∧ ∅ ∈ β ∧ ModelsTh (Vs β) (K.chkEmb (G.chkEmb T)) := by
  obtain ⟨-, π, hπ, h1, -, h2⟩ := corollary3_11 hδ G
  have hαO := h.lim.1.mem hα
  obtain ⟨χ, hχ⟩ := up_modelsTh.{u}
  -- the ultrapower satisfies that `j(ℙ)` forces `V_{j(α)} ⊨ T`
  have h3 : PosetForces χ ⟨V⟩ (Fin.cons ℙ.P (Fin.cons ℙ.R ![α, T])) :=
    posetForces_iff.2 ⟨ℙ.isPoset, fun H => (hχ ⟨H.Ext⟩ fun i => H.chkEmb (![α, T] i)).1 (hf H)⟩
  have h4 := (up_j_iff (up_posetForces χ) (uf G) _).2 h3
  have : Countable (uf G).Ult := by
    have h5 : Function.Surjective (cl G) := fun u =>
      let ⟨_, f, _, _, h⟩ := exists_cl u; ⟨f, h.symm⟩
    exact h5.countable
  obtain ⟨h5, h6⟩ := (posetForces_iff (U := (uf G).Ult) (a := (uf G).j ℙ.P) (r := (uf G).j ℙ.R)
    (v := ![(uf G).j α, (uf G).j T])).1 (by
      convert h4 using 1
      funext i
      fin_cases i <;> rfl)
  let 𝕊 : ForcingNotion (uf G).Ult := ⟨_, _, h5⟩
  refine ⟨hπ.emb.mapF 𝕊, fun K => ?_⟩
  obtain ⟨E, hE⟩ := exists_pullEmb_val hπ.emb K
  have h7 : ModelsTh (Vs ((K.pull hπ.emb).chkEmb ((uf G).j α)))
    ((K.pull hπ.emb).chkEmb ((uf G).j T)) := (hχ ⟨(K.pull hπ.emb).Ext⟩ _).2 (h6 (K.pull hπ.emb))
  have hjα : IsOrd ((uf G).j α) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![α]).2 hαO
  have hE' : ∀ x, E ((K.pull hπ.emb).chkEmb x) = K.chkEmb (π x) := fun x => by
    rw [Generic.chkEmb_apply, hE, EndEmb.map_chk]; rfl
  have hT' : π ((uf G).j T) = G.chkEmb T := by
    rw [j_eq_wf_of_subset_Vs_omega hT, hπ.map_wf (isTrans_mem_Vs h.lim hT
      (Vs_mem_Vs h.lim h.omega_mem))]
  have hL : IsLim (G.chkEmb δ) := G.chkEmb.isLim_iff.2 h.lim
  have h8 : π ((uf G).j α) ∈ G.chkEmb δ := by rw [← h1, hπ.mem_iff]; exact j_mem_j_iff.2 hα
  have hV : ∀ {x}, x ∈ Vs δ → π ((uf G).j x) ∈ Vs (G.chkEmb δ) := fun {x} hx =>
    (h2 _).2 ⟨_, (up_j_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (uf G) ![x, δ]).2 hx, rfl⟩
  -- the elements of `V_{j(α)}` in the extension by `K` have names in `M`
  have h9 : ∀ x, x ∈ Vs (E ((K.pull hπ.emb).chkEmb ((uf G).j α))) → ∃ w, x = E w := fun x hx => by
    have h10 : x ∈ Vs (K.chkEmb (G.chkEmb δ)) := by
      rw [hE'] at hx
      have h11 := K.chkEmb.mem_iff.2 h8
      have hO := K.chkEmb.isOrd_iff.2 hL.1
      exact Vs_mono (hO.mem h11) hO (hO.1 _ h11) x hx
    obtain ⟨c, hc, rfl⟩ := K.exists_name_of_isReg (isReg_chk_tower hδ G) (hV hP) h10
    obtain ⟨u, -, rfl⟩ := (h2 c).1 hc
    exact ⟨_, (hE u).symm⟩
  have h10 := h7.map E
  rw [map_Vs_of_forall E (EndEmb.isOrd_iff _ |>.2 hjα) h9, hE', hE', hT'] at h10
  have h11 : ∅ ∈ K.chkEmb (π ((uf G).j α)) := by
    have h12 := (up_j_iff (P := fun _ c => ∅ ∈ c 0) (by prove_up) (uf G) ![α]).2 hα₀
    rw [← K.chkEmb.map_empty, K.chkEmb.mem_iff, ← hπ.emb.map_empty]
    exact hπ.emb.mem_iff.2 h12
  exact ⟨_, K.chkEmb.isOrd_iff.2 (hL.1.mem h8), h11, h10⟩

end

/-- **Theorem 4.5** (`thm:4.5`). Suppose that `δ` is a Woodin cardinal, `0 < α < δ`, `ℙ` and `ℚ`
are partial orders in `V_δ`, and `ℙ` forces that `V_α ⊨ T`, for some theory `T`. Then there is a
`ℚ`-name `τ` for a partial order such that in the `ℚ ∗ τ`-extension there is an ordinal `β > 0` with
`V_β ⊨ T`. The ordinals `α` and `β` are positive because a structure is nonempty, and `V_0 = ∅`.

The application that the paper names before the theorem is the case where there is exactly one huge
cardinal (or extendible cardinal, or cardinal `κ` that is `2^κ`-supercompact) and `ℚ` makes it
countable. Take the trivial partial order for `ℙ`, and for `T` the one sentence that there is such a
cardinal. If `V_α ⊨ T` for some `α < δ`, then in a further extension of the `ℚ`-extension some `V_β`
has such a cardinal.

Departure from the paper: Remark 4.3 needs an infinite partial order, and it is applied to `ℚ × ω`,
which has a dense embedding in `ℚ`. An extension by `(ℚ × ω) ∗ τ₀` is an extension `V[G]` by
`ℙ_{<δ}` below the condition `[P(ℚ × ω)]^{ℵ₀}`, and there `j(ℙ)` forces `V_{j(α)} ⊨ T`
(`forces_modelsTh_image`). This gives a name for `ℚ × ω`, and the name `τ` for `ℚ` is obtained from
the dense embedding. -/
theorem theorem4_5 [Countable V] {δ α T : V} (hδ : IsWoodin δ) (hα₀ : ∅ ∈ α) (hα : α ∈ δ)
    {ℙ ℚ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ) (hQ : ℚ.P ∈ Vs δ) (hT : T ⊆ Vs omega)
    (hf : ∀ H : Generic ℙ, ModelsTh (Vs (H.chkEmb α)) (H.chkEmb T)) :
    ∃ A R h, ∀ K : Generic (iterF ℚ A R h), ∃ β, IsOrd β ∧ ∅ ∈ β ∧
      ModelsTh (Vs β) (K.chkEmb T) := by
  have hL : IsLim δ := hδ.1.1.1
  have hω : omega ∈ δ := hδ.1.2.1
  let h : Suits none δ := ⟨hL, hω, fun _ h => by cases h⟩
  have hU : UP.{u} fun _ (c : Fin 1 → _) =>
      ∃ β, IsOrd β ∧ ∅ ∈ β ∧ ∀ x, x ∈ c 0 → ∅ ∈ Sat (Vs β) x := by prove_up
  obtain ⟨χ, hχ⟩ := hU
  have hχ' : ∀ {U : Type u} [L.Structure U] [IsZFC U] {c : Fin 1 → U},
      χ.Realize Empty.elim c ↔ ∃ β, IsOrd β ∧ ∅ ∈ β ∧ ModelsTh (Vs β) (c 0) := fun {U} _ _ {c} =>
    (hχ ⟨U⟩ c).symm
  -- the forcing notion `ℙ_{<δ}` below the condition `[P(ℚ × ω)]^{ℵ₀}`
  have hQ' : (copiesF ℚ).P ∈ Vs δ := prod_mem_Vs hL hQ (ord_mem_Vs hL hω)
  have hQω := omega_leC_copiesF ℚ
  obtain ⟨hb, hb'⟩ := (remark4_3_tower hQ').2 (hQω.trans (leC_power_self _)) h
  let 𝔻 := belowF (towF none δ h) hb
  have hO : IsOpenPart 𝔻 (towF none δ h) := isOpenPart_belowF hb
  obtain ⟨A, R, hA, hE⟩ := remark4_3 (ℚ := 𝔻) hQω fun D => by
    obtain ⟨E, hE, hE'⟩ := hO.exists_ext D
    have h1 := hb' (hO.lift D) (mem_lift_belowF hb D)
    rw [← hE] at h1
    exact (up_iff_of_surjective (P := fun _ c => c 0 ≼ᶜ omega) (by prove_up) E hE'
      ![D.chkEmb (power (copiesF ℚ).P)]).1 h1
  have h1 : ∀ K : Generic (iterF (copiesF ℚ) A R hA), HasForcing χ K.Ext fun i =>
      K.chkEmb (![T] i) := fun K => by
    obtain ⟨D, E, h2, h3⟩ := hE.exists_ext K
    obtain ⟨F, h4, h5⟩ := hO.exists_ext D
    refine .map_inv (F.comp E) (h5.comp h3) (k := (hO.lift D).chkEmb) (fun x => ?_) ?_
    · rw [EndEmb.comp_apply, h2, h4]
    · obtain ⟨𝕊, h6⟩ := forces_modelsTh_image hδ hα₀ hα hP hT hf (hO.lift D)
      exact ⟨𝕊, fun K => hχ'.2 (h6 K)⟩
  have h2 : ∀ H : Generic (copiesF ℚ), HasForcing χ H.Ext fun i => H.chkEmb (![T] i) := fun H => by
    obtain ⟨A', R', hA', h3⟩ := exists_iterF_forall (χ := χ) ⟨H.val A, H.val R, hA H⟩
      (fun i => H.chkEmb (![T] i)) fun L => by
        obtain ⟨K, -, E, h3, h4⟩ := exists_iterF_generic hA H L
        exact .map_inv (i := fun x => L.chkEmb (H.chkEmb x)) E h4 h3 (h1 K)
    exact ⟨_, h3⟩
  obtain ⟨A', R', hA', h3⟩ := exists_iterF_forall (χ := χ) ℚ ![T] fun H => by
    obtain ⟨E, h3, h4⟩ := (isDenseEmb_copiesF ℚ).exists_ext_pull H
    simpa only [h3] using (h2 _).map E h4
  exact ⟨A', R', hA', fun K => hχ'.1 (h3 K)⟩

/-- The condition `b` of Example 4.6: the set of the ordinals `ξ < λ` of cofinality `γ`. -/
noncomputable def cofPts (l γ : V) : V := sep l fun ξ => cof ξ = γ

theorem mem_cofPts {l γ ξ : V} : ξ ∈ cofPts l γ ↔ ξ ∈ l ∧ cof ξ = γ := mem_sep

section

variable {γ l κ : V}

@[defnu] protected theorem _root_.SetModel.UT.cof {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UT fun A c => cof (f A c) := by
  unfold SetModel.cof; prove_up

theorem omega_mem_of_isReg_mem (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) : omega ∈ l :=
  isOrd_omega.mem_of_subset_of_mem hl.1.1 (omega_subset_of_isLim hγ.1) hγl

/-- The ordinals of cofinality `γ` are unbounded in `λ`. -/
theorem sUnion_cofPts (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) :
    sUnion (cofPts l γ) = l := ext fun z => by
  rw [mem_sUnion]
  refine ⟨fun ⟨β, hβ, hz⟩ => hl.1.1.trans hz (mem_cofPts.1 hβ).1, fun hz => ?_⟩
  have hS := hl.smallCard (omega_mem_of_isReg_mem hl hγ hγl)
  obtain ⟨α, h1, -, ⟨β, hβ⟩, h2⟩ := statO_cof_eq hS hγ hγl (lam l fun _ => z) ((isFn_lam _).isFunc
    fun x hx => by rwa [app_lam hx])
  have h3 := h2 β hβ
  rw [app_lam (hl.1.1.trans hβ (mem_cofPts.1 h1).1)] at h3
  exact ⟨α, h1, h3⟩

/-- For regular cardinals `γ < λ`, the set of the ordinals `ξ < λ` of cofinality `γ` is a stationary
subset of `P(λ)`: if `g(β) > β` is closed under `f : λ^{<ω} → λ` for all `β < λ`, then every closure
point of `g` is closed under `f`. -/
theorem stat_cofPts (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) : Stat (cofPts l γ) := by
  have hO := hl.1
  have hω := omega_mem_of_isReg_mem hl hγ hγl
  rw [stat_iff, sUnion_cofPts hl hγ hγl]
  refine ⟨nonempty_iff.2 ⟨_, hγl⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun β α => α ∈ l ∧ succ β ⊆ α ∧ ClosedSeq f α) l
    fun β hβ => exists_closedSeq_ord hl hω hf (hO.2.2 β hβ)
  obtain ⟨α, h2, h3, h4, h5⟩ := statO_cof_eq (hl.smallCard hω) hγ hγl g
    (hg.isFunc fun β hβ => (h1 β hβ).1)
  refine ⟨α, h2, fun s hs => ?_⟩
  have hαO := hO.1.mem h3
  have h6 : ∀ {β}, β ∈ α → succ β ⊆ app g β ∧ ClosedSeq f (app g β) := fun hβ =>
    (h1 _ (hO.1.trans hβ h3)).2
  have hL : IsLim α := ⟨hαO, h4, fun β hβ =>
    (hαO.mem hβ).succ.mem_of_subset_of_mem hαO (h6 hβ).1 (h5 β hβ)⟩
  obtain ⟨β, hβ, h7⟩ := hL.exists_mem_FinSeq hs
  exact hαO.trans ((h6 hβ).2 s (FinSeq_subset
    (fun z hz => (h6 hβ).1 z (mem_succ.2 (.inl hz))) s h7)) (h5 β hβ)

/-- The condition `b` belongs to `ℙ_{<κ}`. -/
theorem cofPts_mem_tow (hl : IsReg l) (hγ : IsReg γ) (hγl : γ ∈ l) (hκ : IsLim κ) (hlκ : l ∈ κ) :
    cofPts l γ ∈ tow none κ :=
  mem_tow_none.2 ⟨isTrans_mem_Vs hκ (fun _ h => (mem_cofPts.1 h).1) (ord_mem_Vs hκ hlκ),
    stat_cofPts hl hγ hγl⟩

section

variable {h : Suits none κ} {G : Generic (towF none κ h)} (hl : IsReg l) (hγ : IsReg γ)
  (hγl : γ ∈ l) (hlκ : l ∈ κ) (hG : cofPts l γ ∈ G)
include hl hγ hγl hlκ hG

/-- For `b ∈ G`, the set `j[λ]` belongs to `j(b)`, by Lemma 1.11(3). -/
theorem im_mem_j_cofPts : im G l ∈ (uf G).j (cofPts l γ) := by
  have h1 := (lemma1_11_3 G (cofPts_mem_tow hl hγ hγl h.lim hlκ)).1 hG
  rwa [sUnion_cofPts hl hγ hγl] at h1

/-- In the ultrapower, `j[λ]` is an ordinal of cofinality `j(γ)`. -/
theorem cof_im_of_cofPts : cof (im G l) = (uf G).j γ :=
  (up_j_iff (P := fun _ c => ∀ ξ, ξ ∈ c 0 → cof ξ = c 1) (by prove_up) (uf G) ![cofPts l γ, γ]).2
    (fun _ hξ => (mem_cofPts.1 hξ).2) _ (im_mem_j_cofPts hl hγ hγl hlκ hG)

theorem im_mem_j_of_cofPts : im G l ∈ (uf G).j l :=
  j_subset_j_iff.2 (fun _ hξ => (mem_cofPts.1 hξ).1) _ (im_mem_j_cofPts hl hγ hγl hlκ hG)

/-- The set `j[λ]` is an ordinal below `j(λ)`, so that `λ` is the critical point of `j`. -/
theorem isCritOf_cofPts : IsCritOf (uf G).j l := by
  have hV := ord_mem_Vs h.lim hlκ
  have h1 := im_mem_j_of_cofPts hl hγ hγl hlκ hG
  have h2 : IsOrd ((uf G).j l) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![l]).2 hl.1.1
  refine ⟨hl.1.1, fun β hβ z hz => ?_, _, h1, fun β hβ h3 => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_im hV).1 ((h2.mem h1).trans hz ((j_mem_im hV).2 hβ))
    exact ⟨x, j_mem_j_iff.1 hz, rfl⟩
  · exact mem_irrefl _ (h3 ▸ (j_mem_im hV).2 hβ)

/-- In the ultrapower, `λ` is the ordinal `j[λ]`. -/
theorem im_eq_wf_of_cofPts : im G l = wf G l := by
  have h2 : IsOrd ((uf G).j l) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (uf G) ![l]).2 hl.1.1
  rw [← ot_im_of_isTrans (ord_mem_Vs h.lim hlκ) hl.1.1.1,
    ot_eq_self (h2.mem (im_mem_j_of_cofPts hl hγ hγl hlκ hG)).1]

end

/-- Below the critical point, the embedding is the identity on ordinals and on their subsets. -/
theorem IsCritOf.im_eq {h : Suits none κ} {G : Generic (towF none κ h)} (hc : IsCritOf (uf G).j l)
    (hlκ : l ∈ κ) {β : V} (hβ : β ∈ l) : im G β = (uf G).j β :=
  (im_eq_j_iff (ord_mem_Vs h.lim (h.lim.1.trans hβ hlκ))).2 (hc.2.1 β hβ)

/-- If `2^ξ` is below the critical point, then every subset of `ξ` in the ultrapower is in the
ground model. -/
theorem IsCritOf.exists_eq_wf {h : Suits none κ} {G : Generic (towF none κ h)}
    (hc : IsCritOf (uf G).j l) (hlκ : l ∈ κ) {ξ : V} (hξ : ξ ∈ l) (h2 : SizeLt (power ξ) l)
    {u : (uf G).Ult} (hu : u ⊆ wf G ξ) : ∃ x, x ⊆ ξ ∧ u = wf G x := by
  have hV : ∀ {β}, β ∈ l → β ∈ Vs κ := fun hβ => ord_mem_Vs h.lim (h.lim.1.trans hβ hlκ)
  have hξt := (hc.1.mem hξ).1
  obtain ⟨θ, hθ, h3⟩ := h2
  have h4 := im_eq_j_of_leC (power_mem_Vs h.lim (hV hξ)) (hV hθ) (hc.im_eq hlκ hθ) h3
  have h5 : (uf G).j (power ξ) = power ((uf G).j ξ) :=
    (up_j_iff (P := fun _ c => c 0 = power (c 1)) (by prove_up) (uf G) ![power ξ, ξ]).2 rfl
  have h6 := fun {x} => j_eq_wf_of_subset (x := x) (hV hξ) hξt (hc.im_eq hlκ hξ)
  rw [← h6 (Subset.refl _), ← mem_power, ← h5, ← h4, mem_im (power_mem_Vs h.lim (hV hξ))] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  exact ⟨x, mem_power.1 hx, h6 (mem_power.1 hx)⟩

end

/-- **Example 4.6** (`ex:4.6`). Suppose that `γ < λ < κ` are infinite regular cardinals and `κ` is a
Woodin cardinal. Below the condition `b = {ξ < λ : cof(ξ) = γ}` of `ℙ_{<κ}`, the critical point of
`j` is `λ`, and `λ` has cofinality `γ` in `M = Ult(V, G)`. If `2^ξ < λ`, then all subsets of `ξ` in
`M` are in `V`. The paper prints "below a Woodin cardinal `κ`" for the last cardinal itself. -/
theorem example4_6 {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} : cofPts l γ ∈ tow none κ ∧
    ∀ G : Generic (towF none κ h), cofPts l γ ∈ G →
      im G l ∈ (uf G).j (cofPts l γ) ∧ IsCritOf (uf G).j l ∧ cof (wf G l) = wf G γ ∧
      ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ wf G ξ → ∃ x, u = wf G x := by
  refine ⟨cofPts_mem_tow hl hγ hγl hκ.1.1.1 hlκ, fun G hG => ?_⟩
  have hc := isCritOf_cofPts hl hγ hγl hlκ hG
  refine ⟨im_mem_j_cofPts hl hγ hγl hlκ hG, hc, ?_, fun ξ hξ h1 u hu =>
    (hc.exists_eq_wf hlκ hξ h1 hu).imp fun _ h => h.2⟩
  rw [← im_eq_wf_of_cofPts hl hγ hγl hlκ hG, cof_im_of_cofPts hl hγ hγl hlκ hG]
  exact j_eq_wf_of_subset (ord_mem_Vs h.lim (h.lim.1.trans hγl hlκ)) hγ.1.1.1
    (hc.im_eq hlκ hγl) (Subset.refl _)

/-- **Example 4.6** (`ex:4.6-extension`). These facts hold in `V[G]` also. -/
theorem example4_6_extension {γ l κ : V} (hγ : IsReg γ) (hl : IsReg l) (hγl : γ ∈ l) (hlκ : l ∈ κ)
    (hκ : IsWoodin κ) {h : Suits none κ} (G : Generic (towF none κ h)) (hG : cofPts l γ ∈ G) :
    cof (G.chkEmb l) = G.chkEmb γ ∧
    ∀ ξ, ξ ∈ l → SizeLt (power ξ) l → ∀ u, u ⊆ G.chkEmb ξ → ∃ x, u = G.chkEmb x := by
  obtain ⟨-, π, hπ, h1, -, h2⟩ := corollary3_11 hκ G
  obtain ⟨-, h3⟩ := example4_6 hγ hl hγl hlκ hκ (h := h)
  obtain ⟨-, hc, h4, -⟩ := h3 G hG
  have hL : IsLim (G.chkEmb κ) := G.chkEmb.isLim_iff.2 h.lim
  have hV : ∀ {β}, β ∈ κ → G.chkEmb β ∈ Vs (G.chkEmb κ) := fun hβ =>
    ord_mem_Vs hL (G.chkEmb.mem_iff.2 hβ)
  have hO : ∀ {β}, β ∈ κ → π (wf G β) = G.chkEmb β := fun hβ => hπ.map_wf (ord_mem_Vs h.lim hβ)
  have hγκ := h.lim.1.trans hγl hlκ
  constructor
  · have h5 := hπ.emb.map_cof (isOrd_wf hl.1.1).1 fun β hβ f hf => by
      rw [h4] at hβ
      obtain ⟨ξ, hξ, rfl⟩ := (mem_wf (ord_mem_Vs h.lim hγκ)).1 hβ
      have hξκ := h.lim.1.trans hξ hγκ
      rw [hπ.emb_apply, hπ.emb_apply, hO hξκ, hO hlκ] at hf
      obtain ⟨u, -, h6⟩ := (h2 f).1 (isTrans_mem_Vs hL hf.1 (prod_mem_Vs hL (hV hξκ) (hV hlκ)))
      exact ⟨u, h6⟩
    rwa [h4, hπ.emb_apply, hπ.emb_apply, hO hlκ, hO hγκ] at h5
  · intro ξ hξ h5 u hu
    have hξκ := h.lim.1.trans hξ hlκ
    obtain ⟨v, -, rfl⟩ := (h2 u).1 (isTrans_mem_Vs hL hu (hV hξκ))
    rw [← hO hξκ, ← hπ.emb_apply, ← hπ.emb_apply, hπ.emb.subset_iff] at hu
    obtain ⟨x, hx, rfl⟩ := hc.exists_eq_wf hlκ hξ h5 hu
    exact ⟨x, hπ.map_wf (isTrans_mem_Vs h.lim hx (ord_mem_Vs h.lim hξκ))⟩

/-- The condition `a` of Example 4.7: the set of the `X ≺ V_κ` such that `ot(X ∩ κ) = κ` and the
transitive collapse of `X` is constructible from a real. The paper prints "`ot(X ∩ κ)`" without
"`= κ`". -/
noncomputable def realColl (κ : V) : V :=
  sep (power (Vs κ)) fun X => IsElemSub X (Vs κ) ∧ ot (X ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot X)

@[defnu] protected theorem UP.isComplUF {n : ℕ} {f g k : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hk : UT k) :
    UP fun A c => IsComplUF (f A c) (g A c) (k A c) := by simp only [isComplUF_iff]; prove_up

@[defnu] protected theorem UP.isMeasurable {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UP fun A c => IsMeasurable (f A c) := by unfold IsMeasurable; prove_up

theorem mem_realColl {κ X : V} : X ∈ realColl κ ↔ X ⊆ Vs κ ∧ IsElemSub X (Vs κ) ∧
    ot (X ∩ κ) = κ ∧ ∃ r, r ∈ Rl V ∧ InL r (ot X) := by
  rw [realColl, mem_sep, mem_power]

/-- **Example 4.7** (`ex:4.7-iteration`). Let `U` be a `κ`-complete nonprincipal ultrafilter on the
measurable cardinal `κ`, and let `λ > κ` be a regular cardinal. Let `Y` be a countable elementary
submodel of a structure `(V_λ, ∈, g, c)`, where `g` is a choice function and `c` is a constant, with
`U ∈ Y`. The function `g` makes the sets `Y_α` below elementary submodels, and each set of `V_λ`
belongs to such a `Y`. There is a chain `⟨Y_α : α ≤ κ⟩` of elementary submodels of `V_λ` such that
`Y_0 = Y`, each `Y_{α+1}` has the form `Y_α[γ] = {f(γ) | f : κ → V_λ, f ∈ Y_α}` for some
`γ ∈ ⋂ (Y_α ∩ U)`, and `Y_α` is the union of the earlier sets for limit ordinals `α`. The order type
of `Y_κ ∩ κ` is `κ`.

Let `M_α` be the transitive collapse of `Y_α`, and let `M` be that of `Y`. The sequence
`⟨M_α : α ≤ κ⟩`, with the elementary maps `i_{αβ} : M_α → M_β` that are induced by the inclusions
`Y_α ⊆ Y_β`, is the iteration of `M` of length `κ` by the image of `U` (`IsIteration`): `M_{α+1}` is
the ultrapower of `M_α` by the image `U_α` of `U`, formed with the functions in `M_α`, and the
stages at limit ordinals are direct limits. The image `κ_α` in `M_{α+1}` of the ordinal `γ` that is
added at the step `α` generates the ultrapower: for `i = i_{α,α+1}`, a set `A ∈ M_α` of ordinals
less than the image of `κ` belongs to `U_α` if and only if `κ_α ∈ i(A)`, and each element of
`M_{α+1}` is `i(f)(κ_α)` for a function `f ∈ M_α`. The iteration of a set by an ultrafilter is
unique (`IsIteration.unique`).

All `M_α` belong to `L(M)`, which is the model that the paper writes as `L[M]`. The paper gives no
argument for this step. Here the iterates are computed in `L(M)` through the finite iterated
measures. The elements of `Y_α` are `f(γ_{η_1}, …, γ_{η_n})` for the functions `f ∈ Y` on the finite
sequences of elements of `κ` and the chosen `γ_η`, `η < α`. The membership relation between two such
elements is decided by the image of the iterated measures `U^m` in `M`, so that it is in `L(M)`, as
a relation between the pairs of the image of `f` in `M` and the sequence `⟨η_1, …, η_n⟩`. The model
`L(M)` contains the collapse `M_α` of this relation (`IsExtendable.inL_clp_hullChain`).

The chain is `hullChain`. The paper takes any countable `Y ≺ V_λ`. It has a normal ultrafilter `U`,
which is not needed, and writes "`M` is the transitive collapse of `X`" for that of `Y`. -/
theorem example4_7_iteration {l g c κ U Y : V} (hl : IsReg l) (hB : IsAlg (Vs l) g c)
    (hU : IsMeasOn U κ) (hY : IsElem (Vs l) g c Y) (hYc : Y ≼ᶜ omega) (hUY : U ∈ Y) :
    let Yc : V → V := hullChain l g c Y κ U
    let i : V → V → V := fun α β => colMap (Yc α) (Yc β)
    Yc ∅ = Y ∧
    (∀ α, α ∈ κ → ∃ γ, γ ∈ κ ∧ (∀ A, A ∈ Yc α → A ∈ U → γ ∈ A) ∧
      Yc (succ α) = repl (sep (Yc α) fun f => IsFunc f κ (Vs l)) (fun f => app f γ) ∧
      (∀ A, A ∈ clp (Yc α) → A ⊆ col (Yc α) κ →
        (A ∈ col (Yc α) U ↔ col (Yc (succ α)) γ ∈ app (i α (succ α)) A)) ∧
      ∀ z, z ∈ clp (Yc (succ α)) → ∃ f, f ∈ clp (Yc α) ∧ IsFn f (col (Yc α) κ) ∧
        z = app (app (i α (succ α)) f) (col (Yc (succ α)) γ)) ∧
    (∀ α, α ∈ succ κ → IsLim α → Yc α = bigU α Yc) ∧
    (∀ α β, β ∈ succ κ → α ∈ succ β → ∀ a, a ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (clp (Yc α)) →
      (cmp (i α β) s ∈ Sat (clp (Yc β)) a ↔ s ∈ Sat (clp (Yc α)) a)) ∧
    IsIteration (clp Y) (col Y U) (col Y κ) κ (lam (succ κ) fun α => clp (Yc α))
      (lam (prod (succ κ) (succ κ)) fun p => i (pfst p) (psnd p)) ∧
    (∀ α, α ∈ succ κ → IsElemSub (Yc α) (Vs l) ∧ InL (clp Y) (clp (Yc α))) ∧
    ot (Yc κ ∩ κ) = κ := by
  have h : IsExtendable l g c κ U Y :=
    ⟨hl.1, hB, hY, hU, hUY, omega, hU.omega_mem, hYc⟩
  have hκ := hU.card.1
  have hE : ∀ α, α ∈ succ κ → IsElemSub (hullChain l g c Y κ U α) (Vs l) ∧
      InL (clp Y) (clp (hullChain l g c Y κ U α)) := fun α hα => by
    have h1 : IsOrd α := hκ.succ.mem hα
    have h2 : α ⊆ κ := (h1.mem_succ_iff hκ).1 hα
    exact ⟨(h.isElem_hullChain h2 h1).isElemSub hl.1 hB, h.inL_clp_hullChain hl h2 h1⟩
  refine ⟨hullChain_empty, fun α hα => ?_, fun α _ hα => ext fun z => ?_, fun α β hβ hα a ha s hs =>
    ?_, h.isIteration hl, hE, h.ot_hullChain⟩
  · have h1 := h.hullChain_of_mem hα
    refine ⟨_, h1.isSeed.1, h1.isSeed.2, ?_⟩
    simp only [h.hullChain_succ hα]
    exact ⟨h1.isSeed.hullAt_eq hl.1 hB h1.elem hU hl (hU.mem_of_mem hl.1 hB h1.elem h1.mem),
      fun A hA hAκ => h1.col_mem_col_iff_seed h1.isSeed hA hAκ, fun z hz => by
        obtain ⟨f, hf, h2⟩ := h1.exists_eq_app_seed h1.isSeed hl hz
        exact ⟨f, (mem_fnsIn.1 hf).1, (mem_fnsIn.1 hf).2, h2⟩⟩
  · rw [mem_hullChain_lim hα, mem_bigU (by prove_def)]
  · have h1 := (hκ.succ.mem hβ).succ.mem hα
    have h2 := (h1.mem_succ_iff (hκ.succ.mem hβ)).1 hα
    have h3 := (h1.mem_succ_iff hκ).2 (Subset.trans h2 (((hκ.succ.mem hβ).mem_succ_iff hκ).1 hβ))
    exact (hE α h3).1.mem_Sat_colMap hl.1 (hE β hβ).1 (hullChain_mono h2) ha hs

/-- **Example 4.7** (`ex:4.7`). If `κ` is a measurable cardinal, then the set `a` of the `X ≺ V_κ`
such that `ot(X ∩ κ) = κ` and the transitive collapse of `X` is constructible from a real is
stationary.

As in the paper, a countable elementary submodel `Y` of some `V_λ`, which contains a given function
`F` on the finite sequences of elements of `V_κ`, is extended `κ` times by the hull of an element of
`⋂ (Y_α ∩ U)`. The set `Y_κ ∩ V_κ` is closed under `F`, and its transitive collapse is an element of
the transitive collapse of `Y_κ`, which belongs to `L(M)` for the transitive collapse `M` of `Y`
(`example4_7_iteration`). Since `M` is countable, it is constructible from a real. -/
theorem example4_7 {κ : V} (hκ : IsMeasurable κ) :
    IsStatIn (power (Vs κ)) (Vs κ) (realColl κ) := by
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  have hV : Vs κ ≠ ∅ := nonempty_iff.2 ⟨_, ord_mem_Vs hU.isLim (empty_mem_lim hU.isLim)⟩
  refine isStatIn_iff.2 ⟨hV, fun X hX => ((mem_sep).1 hX).1, fun f hf => ?_⟩
  obtain ⟨f₁, hf₁, h1⟩ := remark1_2_mem hV
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_and hf hf₁
  obtain ⟨A, hA, h3, h4, h5⟩ := exists_closedSeq_inL hκ hf₂
  obtain ⟨h6, h7⟩ := h2 A hA h3
  exact ⟨A, (mem_sep).2 ⟨mem_power.2 hA, h1 A hA h7, h4, h5⟩, mem_power.2 hA, h6⟩

section

variable {κ δ : V} {h : Suits none δ} {G : Generic (towF none δ h)} (hκ : IsMeasurable κ)
  (hκδ : κ ∈ δ) (hG : realColl κ ∈ G)
include hκ hκδ hG

/-- For `a ∈ G`, the set `j[V_κ]` belongs to `j(a)`, by Lemma 1.11(3). -/
theorem im_mem_j_realColl : im G (Vs κ) ∈ (uf G).j (realColl κ) := by
  have h1 := stat_sUnion (example4_7 hκ)
  have h2 : realColl κ ∈ tow none δ := mem_tow_none.2
    ⟨isTrans_mem_Vs h.lim (fun _ hX => mem_power.2 (mem_realColl.1 hX).1) (power_mem_Vs h.lim
      (Vs_mem_Vs h.lim hκδ)), by unfold Stat; rw [h1]; exact example4_7 hκ⟩
  have h3 := (lemma1_11_3 G h2).1 hG
  rwa [h1] at h3

/-- In the ultrapower, `ot(j[κ]) = j(κ)`, and the transitive collapse `V_κ` of `j[V_κ]` is
constructible from a real. -/
theorem j_eq_wf_of_realColl :
    (uf G).j κ = wf G κ ∧ ∃ r, r ∈ Rl (uf G).Ult ∧ InL r (wf G (Vs κ)) := by
  have hκo := hκ.1.1
  have hV := Vs_mem_Vs h.lim hκδ
  have h1 := (up_j_iff (P := fun A c => ∀ X, X ∈ c 0 → ot (X ∩ c 1) = c 1 ∧
    ∃ r, r ∈ Rl A ∧ ∃ α, IsOrd α ∧ ot X ∈ Lv r α) (by prove_up) (uf G) ![realColl κ, κ]).2
    (fun X hX => (mem_realColl.1 hX).2.2) _ (im_mem_j_realColl hκ hκδ hG)
  rw [ot_im_of_isTrans hV (isTrans_Vs hκo)] at h1
  refine ⟨?_, h1.2⟩
  have hκV := ord_mem_Vs h.lim hκδ
  have hκL := hκ.isInacc.1.1
  have h2 : ot (im G (Vs κ) ∩ (uf G).j κ) = (uf G).j κ := h1.1
  rw [← ot_im_of_isTrans hκV hκo.1, ← h2]
  refine congrArg ot (ext fun z => ?_)
  rw [mem_inter, mem_im hV, mem_im hκV]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hx⟩
    exact ⟨x, j_mem_j_iff.1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ord_mem_Vs hκL hx, rfl⟩, j_mem_j_iff.2 hx⟩

end

/-- **Example 4.7** (`ex:4.7-extension`). If `δ > κ` is a Woodin cardinal, then forcing with
`ℙ_{<δ}` below `a` adds a real from which `V_κ` is constructible. The associated embedding maps `κ`
to `κ`, and `κ` is still measurable in `M` and in `V[G]`. -/
theorem example4_7_extension {κ δ : V} (hκ : IsMeasurable κ) (hδ : IsWoodin δ) (hκδ : κ ∈ δ)
    {h : Suits none δ} (G : Generic (towF none δ h)) (hG : realColl κ ∈ G) :
    (∃ r, r ∈ Rl G.Ext ∧ InL r (G.chkEmb (Vs κ))) ∧ (uf G).j κ = wf G κ ∧
      IsMeasurable (wf G κ) ∧ IsMeasurable (G.chkEmb κ) := by
  obtain ⟨h1, r, hr, α, hα, hrα⟩ := j_eq_wf_of_realColl hκ hκδ hG
  obtain ⟨-, π, hπ, h2, -, h3⟩ := corollary3_11 hδ G
  have h4 : IsMeasurable (wf G κ) := h1 ▸ (up_j_iff (P := fun _ c => IsMeasurable (c 0))
    (by prove_up) (uf G) ![κ]).2 hκ
  have hL : IsLim (G.chkEmb δ) := G.chkEmb.isLim_iff.2 h.lim
  have h5 : hπ.emb (wf G κ) = G.chkEmb κ := hπ.map_wf (ord_mem_Vs h.lim hκδ)
  have h6 : hπ.emb (wf G (Vs κ)) = G.chkEmb (Vs κ) := hπ.map_wf (Vs_mem_Vs h.lim hκδ)
  refine ⟨⟨hπ.emb r, hπ.emb.mem_Rl_iff.2 hr, hπ.emb α, hπ.emb.isOrd_iff.2 hα, ?_⟩, h1, h4, ?_⟩
  · rw [← h6, ← hπ.emb.map_Lv]; exact hπ.emb.mem_iff.2 hrα
  · rw [← h5]
    refine hπ.emb.map_isMeasurable h4 hL (h5 ▸ G.chkEmb.mem_iff.2 hκδ) fun x hx => ?_
    obtain ⟨u, -, hu⟩ := (h3 x).1 hx
    exact ⟨u, hu⟩

end Larson2012
