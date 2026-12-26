module

public import Larson2012.CompletelyJonsson.ElementaryTraces
public import Larson2012.CompletelyJonsson.LocalFormula
public import Larson2012.Basic.SetTheory.ConstructibleFragment
public import Larson2012.Basic.SetTheory.DefinableIn
public import Larson2012.StationaryTower.WellfoundedPart
public import SetModel.Reflection.SymmetricLevel

/-!
# Collapses of elementary submodels as rank initial segments

The parts of the argument of Remark 2.6 that do not mention stationary sets of a special form.

* `IsElemSub.rIn_iff`, `IsElemSub.isExt`, `rIn_ot`: a set `Y ≺ M`, for a transitive `M`, is
  isomorphic to its transitive collapse `ot Y`, and the formulas true in `Y` are those of `M`.
* `nextIn φ u x`: the least ordinal of `u` above `x` that satisfies `φ` in `(u, ∈)`.
* `RankInit φ w v`: the set `w` is a rank initial segment of `v`, and `φ` is true of the same
  ordinals in both, below the height of `w`. `RankInit.inter_nextIn`: if this holds for the collapse
  `w` of some `Y ≺ M`, then the part of `v` below its next ordinal with `φ` is the order type of the
  part of `Y` below that of `M`.
* `rk_wf`: the identification of `V_α` with a part of `Ult(V, G)` preserves ranks. `rankInit_wf`: if
  `V_κ` is an element of `Ult(V, G)`, then the sets `V_γ`, for `γ < κ`, are rank initial segments of
  it.
* `exists_elemSub_lift`: the lift of a condition to a set of elementary submodels.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M Y : V}

/-! ### Elementary submodels and their collapses -/

/-- The formulas of the language of set theory have the same truth value in `X ≺ M` and in `M`. -/
theorem IsElemSub.rIn_iff (hY : IsElemSub Y M) (φ : L.BoundedFormula Empty n) {c : Fin n → V}
    (hc : ∀ i, c i ∈ Y) : RIn Y φ c ↔ RIn M φ c := by
  rw [← sq_mem_Sat φ hc, ← sq_mem_Sat φ fun i => hY.1 _ (hc i)]
  exact hY.2.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc)

/-- An elementary submodel of a transitive set is extensional. -/
theorem IsElemSub.isExt (hY : IsElemSub Y M) (hM : IsTrans M) : IsExt Y := fun x y hx hy h => by
  by_contra hne
  obtain ⟨z, hz, h1⟩ := hY.exists_tup (A := fun _ => True) (Q := fun v z => ¬ (z ∈ v 0 ↔ z ∈ v 1))
    (v := ![x, y]) ((TupOn.mem (Fin.last 2) 0).iff (TupOn.mem (Fin.last 2) 1)).not
    (fun i => by fin_cases i <;> assumption) (fun _ => trivial) (by
      by_contra hcon
      push Not at hcon
      exact hne (ext fun z => ⟨fun hz => (hcon z (hM x (hY.1 x hx) z hz)).1 hz,
        fun hz => (hcon z (hM y (hY.1 y hy) z hz)).2 hz⟩))
  exact h1 (h z hz)

/-- An extensional set `Y` is isomorphic to its transitive collapse. -/
theorem rIn_ot (hY : IsExt Y) (φ : L.BoundedFormula Empty n) {c : Fin n → V} (hc : ∀ i, c i ∈ Y) :
    RIn (ot Y) φ (fun i => col Y (c i)) ↔ RIn Y φ c :=
  rIn_iso (fun _ hx => col_mem_ot hx) (fun _ hy => mem_ot.1 hy)
    (fun _ _ hx _ => hY.col_mem_iff hx) (fun _ _ hx hy => hY.col_inj hx hy) φ hc

/-! ### The next ordinal with a property -/

/-- The least ordinal `l ∈ u` above `x` that satisfies `φ` in the structure `(u, ∈)`. -/
noncomputable def nextIn (φ : L.BoundedFormula Empty 1) (u x : V) : V :=
  lst fun l => l ∈ u ∧ x ∈ l ∧ RIn u φ fun _ => l

theorem nextIn_eq {φ : L.BoundedFormula Empty 1} {u x l : V} (hl : IsOrd l) (hlu : l ∈ u)
    (hxl : x ∈ l) (h1 : RIn u φ fun _ => l)
    (h2 : ∀ γ, γ ∈ l → γ ∈ u → x ∈ γ → ¬ RIn u φ fun _ => γ) : nextIn φ u x = l :=
  (lst_eq_iff.2 (.inl ⟨hl, ⟨hlu, hxl, h1⟩, fun γ hγ h => h2 γ hγ h.1 h.2.1 h.2.2⟩)).symm

/-- The set `w` is a rank initial segment of `v`, and `φ` is true of the same ordinals in `(w, ∈)`
and in `(v, ∈)`, below the height of `w`. -/
def RankInit (φ : L.BoundedFormula Empty 1) (w v : V) : Prop :=
  ∃ γ, IsOrd γ ∧ w = v ∩ Vs γ ∧ ∀ δ, δ ∈ γ → (RIn w φ (fun _ => δ) ↔ RIn v φ fun _ => δ)

/-- Let `Y ≺ M`, where `M` is transitive, let `α, β ∈ Y`, where `β` is the least ordinal of `M`
above `α` that satisfies `φ` in `M`, and let `α` be the order type of `Y ∩ α`. If the collapse of
`Y` is a rank initial segment of `v`, in the sense of `RankInit`, then the least ordinal `β̄` of
`v` above `α` that satisfies `φ` in `v` is the image of `β` under the collapse, and `v ∩ β̄` is the
order type of `Y ∩ β`. -/
theorem RankInit.inter_nextIn {φ : L.BoundedFormula Empty 1} {v α β : V} (hM : IsTrans M)
    (hY : IsElemSub Y M) (hαY : α ∈ Y) (hβY : β ∈ Y) (hβ : IsOrd β) (hαβ : α ∈ β)
    (h1 : RIn M φ fun _ => β) (h2 : ∀ γ, γ ∈ β → α ∈ γ → ¬ RIn M φ fun _ => γ)
    (hot : ot (Y ∩ α) = α) (h : RankInit φ (ot Y) v) : v ∩ nextIn φ v α = ot (Y ∩ β) := by
  have hE := hY.isExt hM
  have hα : col Y α = α := by rw [col_eq_ot (hβ.mem hαβ), hot]
  have hβ' : IsOrd (col Y β) := hβ.col.1
  obtain ⟨γ, hγ, hw, h3⟩ := h
  -- the ordinals of the collapse of `Y`
  have h4 : col Y β ∈ v ∩ Vs γ := hw ▸ col_mem_ot hβY
  obtain ⟨h5, h6⟩ := mem_inter.1 h4
  have h7 : col Y β ∈ γ := by rwa [mem_Vs hγ, rk_ord hβ'] at h6
  have h8 : ∀ z, z ∈ Y → col Y z ∈ γ → (RIn v φ (fun _ => col Y z) ↔ RIn M φ fun _ => z) :=
    fun z hz hzγ => (h3 _ hzγ).symm.trans
      ((rIn_ot hE φ (c := fun _ => z) fun _ => hz).trans (hY.rIn_iff φ fun _ => hz))
  have h9 : nextIn φ v α = col Y β := by
    refine nextIn_eq hβ' h5 (hα ▸ col_mem_col hαβ hαY) ((h8 β hβY h7).2 h1) fun δ hδ _ hαδ h10 => ?_
    obtain ⟨z, hzβ, hz, rfl⟩ := mem_col.1 hδ
    rw [← hα, hE.col_mem_iff hαY] at hαδ
    exact h2 z hzβ hαδ ((h8 z hz (hγ.trans hδ h7)).1 h10)
  rw [h9, ← col_eq_ot hβ]
  refine Subset.antisymm (fun z hz => (mem_inter.1 hz).2) fun z hz => mem_inter.2 ⟨?_, hz⟩
  obtain ⟨y, -, hy, rfl⟩ := mem_col.1 hz
  exact (mem_inter.1 (hw ▸ col_mem_ot hy : col Y y ∈ v ∩ Vs γ)).1

@[defn] protected theorem DT.nextIn (φ : L.BoundedFormula Empty 1) {f g : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) : DT fun c => nextIn φ (f c) (g c) :=
  DT.lst (P := fun c l => l ∈ f c ∧ g c ∈ l ∧ RIn (f c) φ fun _ => l) (DP.and (by prove_def)
    (DP.and (by prove_def) (DP.rIn φ (hf.comp_init) fun _ => .var _)))

theorem up_rankInit (φ : L.BoundedFormula Empty 1) :
    UP.{u} fun (A : ZModel.{u}) (c : Fin 2 → A) => Larson2012.RankInit φ (c 0) (c 1) := by
  unfold Larson2012.RankInit
  refine UP.ex (P := fun A c γ => IsOrd γ ∧ c 0 = c 1 ∩ Vs γ ∧
    ∀ δ, δ ∈ γ → (RIn (c 0) φ (fun _ => δ) ↔ RIn (c 1) φ fun _ => δ)) ?_
  refine UP.and (by prove_up) (UP.and (by prove_up) ?_)
  refine UP.all (P := fun A c δ => δ ∈ c (Fin.last 2) →
    (RIn (c 0) φ (fun _ => δ) ↔ RIn (c 1) φ fun _ => δ)) ?_
  exact UP.imp (by prove_up) (UP.iff (UP.rIn φ (by prove_up) fun _ => by prove_up)
    (UP.rIn φ (by prove_up) fun _ => by prove_up))

@[defn] protected theorem DP.rankInit (φ : L.BoundedFormula Empty 1) {f g : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) : DP fun c => RankInit φ (f c) (g c) :=
  ((up_rankInit φ).dp ⟨V⟩).subst (t := ![f, g]) fun i => by fin_cases i <;> assumption

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ : V} {h : Suits o α}
  {G : Generic (towF o α h)}

/-! ### Rank initial segments in the generic ultrapower -/

/-- The identification of `V_α` with a part of `Ult(V, G)` preserves ranks. -/
theorem rk_wf {x : V} (hx : x ∈ Vs α) : rk (wf G x) = wf G (rk x) := by
  obtain ⟨T, hT, ht, hxT, -⟩ := exists_isTrans_mem h.lim hx hx
  have hO := isOrd_rk T
  have hR : rk T ∈ Vs α := ord_mem_Vs h.lim ((mem_Vs h.lim.1).1 hT)
  have hj : ∀ y, rk ((uf G).j y) = (uf G).j (rk y) := fun y =>
    ((up_j_iff (P := fun _ c => c 0 = rk (c 1)) (by prove_up) (uf G) ![rk y, y]).2 rfl).symm
  -- `wf G` is the collapse of `j[T]` on `T` and the collapse of `j[rk T]` on `rk T`
  have key : ∀ u, u ∈ im G T → rk (col (im G T) u) = col (im G (rk T)) (rk u) := fun u hu => by
    refine mem_induction (P := fun u => u ∈ im G T →
      rk (col (im G T) u) = col (im G (rk T)) (rk u)) (by prove_def) (fun u ih hu => ?_) u hu
    obtain ⟨y, hy, rfl⟩ := (mem_im hT).1 hu
    have hyα := h.mem_Vs_of_mem hy hT
    have hryα := isTrans_Vs h.lim.1 _ hR _ (rk_mem hy)
    rw [hj, ← wf_eq hT ht hy, ← wf_eq hR hO.1 (rk_mem hy)]
    have hc : ∀ w, w ∈ y → succ (rk (wf G w)) = wf G (succ (rk w)) := fun w hw => by
      have hw' := ht y hy w hw
      rw [wf_succ (h.mem_Vs_of_mem (rk_mem hw') hR), wf_eq hT ht hw',
        ih _ (j_mem_j_iff.2 hw) ((j_mem_im hT).2 hw'), hj, ← wf_eq hR hO.1 (rk_mem hw')]
    have hs : ∀ w, w ∈ y → succ (rk w) ∈ Vs α := fun w hw =>
      ord_mem_Vs h.lim (h.lim.2.2 _ ((mem_Vs h.lim.1).1 (h.mem_Vs_of_mem hw hyα)))
    refine ext fun z => ?_
    rw [mem_rk, mem_wf hryα]
    constructor
    · rintro ⟨v, hv, hz⟩
      obtain ⟨w, hw, rfl⟩ := (mem_wf hyα).1 hv
      rw [hc w hw, mem_wf (hs w hw)] at hz
      obtain ⟨ξ, hξ, rfl⟩ := hz
      exact ⟨ξ, mem_rk.2 ⟨w, hw, hξ⟩, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨w, hw, hξ⟩ := mem_rk.1 hξ
      exact ⟨wf G w, (mem_wf hyα).2 ⟨w, hw, rfl⟩, by
        rw [hc w hw, mem_wf (hs w hw)]; exact ⟨ξ, hξ, rfl⟩⟩
  have h1 := key _ ((j_mem_im hT).2 hxT)
  rwa [hj, ← wf_eq hT ht hxT, ← wf_eq hR hO.1 (rk_mem hxT)] at h1

/-- If `M ⊆ V_α` is identified with the element `w` of `Ult(V, G)`, then the formulas true in `M`
are those true in `w`. -/
theorem rIn_wf_iff {M : V} (hM : M ⊆ Vs α) {w : (uf G).Ult}
    (hw : ∀ z, z ∈ w ↔ ∃ x, x ∈ M ∧ z = wf G x) {n : ℕ} (φ : L.BoundedFormula Empty n)
    {c : Fin n → V} (hc : ∀ i, c i ∈ M) : RIn w φ (fun i => wf G (c i)) ↔ RIn M φ c :=
  rIn_iso (f := fun x => wf G x) (fun x hx => (hw _).2 ⟨x, hx, rfl⟩) (fun _ hz => (hw _).1 hz)
    (fun x y hx hy => wf_mem_wf_iff (hM x hx) (hM y hy))
    (fun x y hx hy => (wf_eq_wf_iff (hM x hx) (hM y hy)).1) φ hc

/-- Suppose that `V_α` is the element `u` of `Ult(V, G)`. Then `V_γ`, for `γ < α`, is a rank initial
segment of `u`. If the truth of `φ` at an ordinal `δ < γ` is the same in `V_γ` and in `V_α`, then
this holds in the sense of `RankInit`. -/
theorem rankInit_wf {u : (uf G).Ult} (hu : ∀ z, z ∈ u ↔ ∃ x, x ∈ Vs α ∧ z = wf G x)
    {φ : L.BoundedFormula Empty 1} {γ : V} (hγ : γ ∈ α)
    (h1 : ∀ δ, δ ∈ γ → (RIn (Vs γ) φ (fun _ => δ) ↔ RIn (Vs α) φ fun _ => δ)) :
    RankInit φ (wf G (Vs γ)) u := by
  have hγO := h.lim.1.mem hγ
  have hγα := ord_mem_Vs h.lim hγ
  have hV := Vs_mem_Vs h.lim hγ
  refine ⟨wf G γ, (isOrd_wf hγO).1, ext fun z => ?_, fun d hd => ?_⟩
  · rw [mem_inter, hu, mem_wf hV]
    have h2 : ∀ x, x ∈ Vs α → (wf G x ∈ Vs (wf G γ) ↔ x ∈ Vs γ) := fun x hx => by
      rw [mem_Vs (isOrd_wf hγO).1, rk_wf hx, wf_mem_wf_iff (ord_mem_Vs h.lim
        ((mem_Vs h.lim.1).1 hx)) hγα, mem_Vs hγO]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := h.mem_Vs_of_mem hx hV
      exact ⟨⟨x, hx', rfl⟩, (h2 x hx').2 hx⟩
    · rintro ⟨⟨x, hx, rfl⟩, h3⟩
      exact ⟨x, (h2 x hx).1 h3, rfl⟩
  · obtain ⟨δ, hδ, rfl⟩ := (mem_wf hγα).1 hd
    have hδγ := ord_subset_Vs_self hγO δ hδ
    exact (rIn_wf_iff (isTrans_Vs h.lim.1 _ hV) (fun z => mem_wf hV) φ (c := fun _ => δ)
      fun _ => hδγ).trans ((h1 δ hδ).trans (rIn_wf_iff (Subset.refl _) hu φ (c := fun _ => δ)
        fun _ => h.mem_Vs_of_mem hδγ hV).symm)

/-! ### Lifting to elementary submodels -/

/-- Let `d` be a condition of `ℙ_{<κ}`, let `M ∈ V_κ` with `⋃ d ⊆ M`, and let `p, q ∈ M`. The set of
the `Y ≺ M` with `p, q ∈ Y` and `Y ∩ ⋃ d ∈ d` is a condition below `d`, by the projection lemma and
Remark 1.2. -/
theorem exists_elemSub_lift (hκ : IsLim κ) {d M p q : V} (hd : d ∈ tow none κ) (hM : M ∈ Vs κ)
    (hdM : sUnion d ⊆ M) (hp : p ∈ M) (hq : q ∈ M) : ∃ c, c ∈ tow none κ ∧ sUnion c = M ∧ Pr c d ∧
      ∀ Y, Y ∈ c → IsElemSub Y M ∧ p ∈ Y ∧ q ∈ Y := by
  let c : V := sep (power M) fun Y => Y ∩ sUnion d ∈ d ∧ IsElemSub Y M ∧ p ∈ Y ∧ q ∈ Y
  have hc : ∀ Y, Y ∈ c ↔ Y ∈ power M ∧ Y ∩ sUnion d ∈ d ∧ IsElemSub Y M ∧ p ∈ Y ∧ q ∈ Y :=
    fun Y => mem_sep (by prove_def)
  have hcM : c ⊆ power M := fun Y hY => ((hc Y).1 hY).1
  have h1 : IsStatIn (power M) M c := by
    have h0 : M ≠ ∅ := nonempty_iff.2 ⟨p, hp⟩
    refine isStatIn_iff.2 ⟨h0, hcM, fun f hf => ?_⟩
    obtain ⟨f₁, hf₁, h1⟩ := remark1_2_mem h0
    obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_const hp
    obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_const hq
    obtain ⟨g₁, hg₁, h4⟩ := exists_closedSeq_and hf hf₁
    obtain ⟨g₂, hg₂, h5⟩ := exists_closedSeq_and hf₂ hf₃
    obtain ⟨g, hg, h6⟩ := exists_closedSeq_and hg₁ hg₂
    obtain ⟨Y, hY, hYM, hcl⟩ := (isStatIn_iff.1 (lemma1_3_2 hdM (mem_tow_none.1 hd).2)).2.2 g hg
    have hYM' := mem_power.1 hYM
    obtain ⟨h7, h8⟩ := h6 Y hYM' hcl
    obtain ⟨h9, h10⟩ := h4 Y hYM' h7
    obtain ⟨h11, h12⟩ := h5 Y hYM' h8
    exact ⟨Y, (hc Y).2 ⟨hYM, ((mem_sep (by prove_def)).1 hY).2, h1 Y hYM' h10, h2 Y h11, h3 Y h12⟩,
      hYM, h9⟩
  have hU := stat_sUnion h1
  exact ⟨c, mem_tow_none.2 ⟨isTrans_mem_Vs hκ hcM (power_mem_Vs hκ hM), by unfold Stat; rwa [hU]⟩,
    hU, ⟨hU ▸ hdM, fun Y hY => ((hc Y).1 hY).2.1⟩, fun Y hY => ((hc Y).1 hY).2.2⟩

end ZFC

end Larson2012
