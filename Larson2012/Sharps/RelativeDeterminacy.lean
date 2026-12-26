module

public import SetModel.OrdinalDefinability.InL
public import SetModel.Reflection.SymmetricLevel
public import SetModel.Suslin.PointedTrees
public import SetModel.Suslin.SecondPeriodicity

/-!
# Failures of determinacy in the levels of `L(R)`

Let `R` be a set of reals. This file describes a failure of determinacy in `L(R)` by a property of
`R` and of a level `L_a(R)` that is absolute between transitive models.

* `RDet R S`: the game with the payoff set `S` is determined relative to `R`. One of the players has
  a strategy that is coded by an element of `R` and wins against all plays in `R`.
* `lvSet R x a α β n`: the set of the `r ∈ R` for which `L_a(R)` satisfies that `r` belongs to the
  set that is defined from `x` by the ordinals `α`, `β` and the number `n`.
* `Bad R x a α β n`: this set is not determined relative to `R`.
* `LeastBad R x a α β n`: the first tuple with this property for the real `x`.
* `ad_inL_of_not_bad`: if `R` is the set of the reals of `L(R)` and no tuple is bad, then `L(R)`
  satisfies the Axiom of Determinacy.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Relative determinacy -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The play `x` follows at the moves in `E` the strategy that is coded by the real `d`: the value of
the strategy at `x ↾ n` is the value of `d` at the code of `x ↾ n`. -/
def FolC (d E x : V) : Prop := ∀ n, n ∈ (omega : V) → n ∈ E → app x n = app d (encn x n)

/-- The game with the payoff set `S` is **determined relative to the set `R` of reals**. -/
def RDet (R S : V) : Prop :=
  (∃ d, d ∈ R ∧ ∀ x, x ∈ R → FolC d evs x → x ∈ S) ∨
    ∃ d, d ∈ R ∧ ∀ x, x ∈ R → FolC d (omega \ evs) x → x ∉ S

end Defs

@[defnu] protected theorem UP.rDet {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun A c => RDet (f A c) (g A c) := by unfold RDet FolC; prove_up

section EndEmb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem _root_.SetModel.EndEmb.folC_iff {d E x : W} : FolC (e d) (e E) (e x) ↔ FolC d E x := by
  unfold FolC
  rw [← e.map_omega, e.forall_mem]
  simp only [e.mem_iff, ← e.map_app, ← e.map_encn, e.eq_iff]

/-- Relative determinacy is absolute. -/
theorem _root_.SetModel.EndEmb.rDet_iff {R S : W} : RDet (e R) (e S) ↔ RDet R S := by
  unfold RDet
  rw [← e.map_evs, ← e.map_omega, ← e.map_sdiff, e.exists_mem, e.exists_mem]
  simp only [e.forall_mem, e.folC_iff, e.mem_iff]

end EndEmb

section Codes

variable {V : Type u} [L.Structure V] [IsZF V]

/-- A strategy that is coded by a real wins if it wins against all plays. -/
theorem isDet_of_rDet {S : V} (h : RDet (Rl V) S) : IsDet omega evs S := by
  have key : ∀ d, d ∈ Rl V → IsFunc (lam (FinSeq omega) fun s => app d (cs s)) (FinSeq omega)
      (omega : V) ∧ ∀ E x, x ∈ Rl V → Follows (lam (FinSeq omega) fun s => app d (cs s)) E x →
        FolC d E x := fun d hd => by
    refine ⟨(isFn_lam _).isFunc fun s hs => ?_, fun E x hx hf n hn hnE => ?_⟩
    · rw [app_lam hs]; exact (mem_Rl.1 hd).app_mem (cs_mem hs)
    · rw [hf n hn hnE, app_lam ((mem_Rl.1 hx).rst_mem_FinSeq hn), cs_rst hx hn]
  rcases h with ⟨d, hd, h⟩ | ⟨d, hd, h⟩
  · exact .inl ⟨_, (key d hd).1, fun x hx hf =>
      h x (mem_Rl.2 hx) ((key d hd).2 _ x (mem_Rl.2 hx) hf)⟩
  · exact .inr ⟨_, (key d hd).1, fun x hx hf => mem_sdiff.2 ⟨mem_Rl.2 hx,
      h x (mem_Rl.2 hx) ((key d hd).2 _ x (mem_Rl.2 hx) hf)⟩⟩

/-- Every strategy is coded by a real. -/
theorem rDet_of_isDet {S : V} (h : IsDet omega evs S) : RDet (Rl V) S := by
  have key : ∀ σ : V, IsFunc σ (FinSeq omega) omega → ∃ d, d ∈ Rl V ∧
      ∀ E x, x ∈ Rl V → FolC d E x → Follows σ E x := fun σ hσ => by
    let Q : V → V → Prop := fun m v => v ∈ (omega : V) ∧
      ∀ z k, z ∈ Rl V → k ∈ (omega : V) → encn z k = m → v = app σ (rst z k)
    have hQ : ∀ m, m ∈ (omega : V) → Q m (lst (Q m)) := fun m hm => by
      obtain ⟨z, k, hz, hk, rfl⟩ := exists_encn hm
      have h1 := hσ.app_mem ((mem_Rl.1 hz).rst_mem_FinSeq hk)
      refine (lst_spec (P := Q (encn z k)) (isOrd_of_mem_omega h1)
        ⟨h1, fun z' k' hz' hk' h2 => ?_⟩).2.1
      obtain ⟨rfl, h3⟩ := encn_inj hz' hz hk' hk h2
      rw [h3]
    refine ⟨lam omega fun m => lst (Q m),
      mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by rw [app_lam hm]; exact (hQ m hm).1),
      fun E x hx hf n hn hnE => ?_⟩
    rw [hf n hn hnE, app_lam (encn_mem hx hn)]
    exact (hQ _ (encn_mem hx hn)).2 x n hx hn rfl
  rcases h with ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
  · obtain ⟨d, hd, h1⟩ := key σ hσ
    exact .inl ⟨d, hd, fun x hx hf => h x (mem_Rl.1 hx) (h1 _ x hx hf)⟩
  · obtain ⟨d, hd, h1⟩ := key σ hσ
    exact .inr ⟨d, hd, fun x hx hf => (mem_sdiff.1 (h x (mem_Rl.1 hx) (h1 _ x hx hf))).2⟩

end Codes

/-! ### Sets defined over a level -/

/-- One formula defines the relation `r ∈ odc ⟨∅, x⟩ α β n`. -/
theorem UP.mem_odc_real :
    UP.{u} fun _ (c : Fin 5 → _) => c 4 ∈ odc (opair ∅ (c 0)) (c 1) (c 2) (c 3) := by prove_up

/-- A formula for the relation `r ∈ odc ⟨∅, x⟩ α β n`. -/
noncomputable def odcF : L.BoundedFormula Empty 5 := UP.mem_odc_real.{u}.choose

section Levels

variable {V : Type u} [L.Structure V] [IsZF V] {R x a α β n r S : V}

/-- The set of the `r ∈ R` for which `L_a(R)` satisfies that `r` belongs to the set that is defined
from the real `x` by the triple `(α, β, n)`. -/
noncomputable def lvSet (R x a α β n : V) : V :=
  sep R fun r => RIn (Lv R a) odcF.{u} ![x, α, β, n, r]

theorem UP.rIn_odcF {m : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) :
    UP fun A c => RIn (Lv (f₁ A c) (f₂ A c)) odcF.{u}
      ![f₃ A c, f₄ A c, f₅ A c, f₆ A c, f₇ A c] := by
  refine (UP.rIn odcF.{u} (f := fun A c => Lv (f₁ A c) (f₂ A c)) (v := ![f₃, f₄, f₅, f₆, f₇])
    (by prove_up) fun i => ?_).congr fun A c => iff_of_eq (congrArg _ ?_)
  · fin_cases i <;> assumption
  · ext i; fin_cases i <;> rfl

@[defnu] protected theorem UT.lvSet {m : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ :
    ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => lvSet (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) :=
  .sep h₁ (UP.rIn_odcF h₁.comp_init h₃.comp_init h₂.comp_init h₄.comp_init h₅.comp_init h₆.comp_init
    (.var _))

theorem dp_rIn_odcF : DP fun c : Fin 1 → V => RIn (Lv R a) odcF.{u} ![x, α, β, n, c 0] := by
  refine (DP.rIn odcF.{u} (f := fun _ => Lv R a) (v := ![fun _ => x, fun _ => α, fun _ => β,
    fun _ => n, fun c => c 0]) (.const _) fun i => ?_).congr fun c => iff_of_eq (congrArg _ ?_)
  · fin_cases i <;> [exact .const _; exact .const _; exact .const _; exact .const _; exact .var 0]
  · ext i; fin_cases i <;> rfl

theorem mem_lvSet : r ∈ lvSet R x a α β n ↔ r ∈ R ∧ RIn (Lv R a) odcF.{u} ![x, α, β, n, r] :=
  mem_sep dp_rIn_odcF

/-- The set that is defined over the level `a` by the triple `(α, β, n)` is not determined relative
to `R`. -/
def Bad (R x a α β n : V) : Prop :=
  α ∈ a ∧ β ∈ a ∧ n ∈ (omega : V) ∧ ¬ RDet R (lvSet R x a α β n)

@[defnu] protected theorem UP.bad {m : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ :
    ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => Bad (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold Bad; prove_up

/-- `(a, α, β, n)` is the first bad tuple for the real `x`, in the lexicographic order. -/
def LeastBad (R x a α β n : V) : Prop :=
  IsOrd a ∧ Bad R x a α β n ∧ (∀ a', a' ∈ a → ∀ α' β' n', ¬ Bad R x a' α' β' n') ∧
    (∀ α', α' ∈ α → ∀ β' n', ¬ Bad R x a α' β' n') ∧ (∀ β', β' ∈ β → ∀ n', ¬ Bad R x a α β' n') ∧
      ∀ n', n' ∈ n → ¬ Bad R x a α β n'

@[defnu] protected theorem UP.leastBad {m : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ :
    ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => LeastBad (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold LeastBad; prove_up

theorem dp_bad {m : ℕ} {f₁ f₂ f₃ f₄ : (Fin m → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => Bad R x (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  refine (((UP.bad (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).dp ⟨V⟩).subst
    (t := ![fun _ => R, fun _ => x, f₁, f₂, f₃, f₄]) fun i => ?_).congr fun c => Iff.rfl
  fin_cases i <;> [exact .const _; exact .const _; exact h₁; exact h₂; exact h₃; exact h₄]

/-- If there is a bad tuple for `x`, then there is a first one. -/
theorem Bad.exists_leastBad (ha : IsOrd a) (h : Bad R x a α β n) :
    ∃ a α β n, LeastBad R x a α β n := by
  have hd : ∀ {m : ℕ} {f₁ f₂ f₃ f₄ : (Fin m → V) → V}, DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DP fun c => Bad R x (f₁ c) (f₂ c) (f₃ c) (f₄ c) := fun h₁ h₂ h₃ h₄ => dp_bad h₁ h₂ h₃ h₄
  obtain ⟨a, ha, ⟨α, β, n, h⟩, h1⟩ :=
    ha.exists_least (P := fun a => ∃ α β n, Bad R x a α β n) ⟨α, β, n, h⟩
  obtain ⟨α, hα, ⟨β, n, h⟩, h2⟩ :=
    (ha.mem h.1).exists_least (P := fun α => ∃ β n, Bad R x a α β n) ⟨β, n, h⟩
  obtain ⟨β, hβ, ⟨n, h⟩, h3⟩ :=
    (ha.mem h.2.1).exists_least (P := fun β => ∃ n, Bad R x a α β n) ⟨n, h⟩
  obtain ⟨n, -, h, h4⟩ :=
    (isOrd_of_mem_omega h.2.2.1).exists_least (P := fun n => Bad R x a α β n) h
  exact ⟨a, α, β, n, ha, h, fun a' ha' α' β' n' hb => h1 a' ha' ⟨α', β', n', hb⟩,
    fun α' hα' β' n' hb => h2 α' hα' ⟨β', n', hb⟩, fun β' hβ' n' hb => h3 β' hβ' ⟨n', hb⟩, h4⟩

theorem LeastBad.unique {a' α' β' n' : V} (h : LeastBad R x a α β n)
    (h' : LeastBad R x a' α' β' n') : a = a' ∧ α = α' ∧ β = β' ∧ n = n' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h0', h1', h2', h3', h4', h5'⟩ := h'
  have tri : ∀ {γ δ : V}, IsOrd γ → IsOrd δ → γ ∉ δ → δ ∉ γ → γ = δ := fun hγ hδ h h' =>
    ((hγ.trichotomy hδ).resolve_left h).resolve_right h'
  obtain rfl := tri h0 h0' (fun h => h2' _ h _ _ _ h1) fun h => h2 _ h _ _ _ h1'
  obtain rfl := tri (h0.mem h1.1) (h0.mem h1'.1) (fun h => h3' _ h _ _ h1) fun h => h3 _ h _ _ h1'
  obtain rfl := tri (h0.mem h1.2.1) (h0.mem h1'.2.1) (fun h => h4' _ h _ h1) fun h => h4 _ h _ h1'
  obtain rfl := tri (isOrd_of_mem_omega h1.2.2.1) (isOrd_of_mem_omega h1'.2.2.1)
    (fun h => h5' _ h h1) fun h => h5 _ h h1'
  exact ⟨rfl, rfl, rfl, rfl⟩

end Levels

/-! ### Absoluteness -/

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
  {R x a α β n : W}

theorem _root_.SetModel.EndEmb.map_lvSet :
    e (lvSet R x a α β n) = lvSet (e R) (e x) (e a) (e α) (e β) (e n) := by
  refine e.map_sep (fun r _ => ?_) dp_rIn_odcF dp_rIn_odcF
  rw [← e.map_Lv, ← e.rIn_iff]
  refine iff_of_eq (congrArg _ ?_)
  ext i; fin_cases i <;> rfl

/-- Bad tuples are absolute. -/
theorem _root_.SetModel.EndEmb.bad_iff :
    Bad (e R) (e x) (e a) (e α) (e β) (e n) ↔ Bad R x a α β n := by
  unfold Bad
  rw [← e.map_lvSet, e.rDet_iff, e.mem_iff, e.mem_iff, e.mem_omega_iff]

/-- The first bad tuple is absolute. -/
theorem _root_.SetModel.EndEmb.leastBad_iff :
    LeastBad (e R) (e x) (e a) (e α) (e β) (e n) ↔ LeastBad R x a α β n := by
  have hr : ∀ {a : W} {α' β' n' : U}, Bad (e R) (e x) (e a) α' β' n' →
      ∃ α β n, α' = e α ∧ β' = e β ∧ n' = e n ∧ Bad R x a α β n := fun {a α' β' n'} h => by
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.2.1
    exact ⟨α, β, n, rfl, rfl, rfl, e.bad_iff.1 h⟩
  unfold LeastBad
  simp only [e.isOrd_iff, e.bad_iff, e.forall_mem]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))
  · refine forall_congr' fun a' => forall_congr' fun _ => ⟨fun h α' β' n' hb =>
      h _ _ _ (e.bad_iff.2 hb), fun h α' β' n' hb => ?_⟩
    obtain ⟨α, β, n, -, -, -, h1⟩ := hr hb
    exact h _ _ _ h1
  · refine forall_congr' fun α' => forall_congr' fun _ => ⟨fun h β' n' hb =>
      h _ _ (e.bad_iff.2 hb), fun h β' n' hb => ?_⟩
    obtain ⟨α, β, n, h1, -, -, h2⟩ := hr hb
    exact h _ _ (e.inj h1 ▸ h2)
  · refine forall_congr' fun β' => forall_congr' fun _ => ⟨fun h n' hb =>
      h _ (e.bad_iff.2 hb), fun h n' hb => ?_⟩
    obtain ⟨α, β, n, h1, h2, -, h3⟩ := hr hb
    exact h _ (e.inj h1 ▸ e.inj h2 ▸ h3)

end Absolute

/-! ### Determinacy in `L(R)` -/

section Model

variable {V : Type u} [L.Structure V] [IsZF V] {R : V}

/-- **Determinacy in `L(R)`.** Let `R` be the set of the reals of `L(R)`. If no tuple is bad for `R`
and a real of `R`, then `L(R)` satisfies the Axiom of Determinacy: every set of reals of `L(R)` is
definable from a real and ordinals in `L(R)`, and the definition is reflected by a level. -/
theorem ad_inL_of_not_bad (hR : R ⊆ Rl V) (h : ∀ z, InL R z → z ∈ Rl V → z ∈ R)
    (h' : ∀ x a α β n, x ∈ R → IsOrd a → ¬ Bad R x a α β n) : AD (classSub (InL R)) := by
  let e := InL.emb R
  have hRl : InL.base R = Rl (classSub (InL R)) := SetModel.ext fun z => by
    rw [← e.mem_Rl_iff, ← e.mem_iff]
    exact ⟨fun hz => hR _ hz, fun hz => h _ z.property hz⟩
  intro S hS
  by_contra hdet
  obtain ⟨r, α, β, n, hr, hα, hβ, hn, hSo⟩ := (isODR_of_inL (A := ∅) (z := S)
    (fun z hz => (notMem_empty z hz).elim)
    (InL.trans (inL_right _ _) (hRl ▸ InL.forall_base R S))).exists_odc
  -- a level that reflects the definition of `S`
  obtain ⟨Θ, hΘ, hΘ', hc, h1⟩ := InL.exists_stage (X := R) odcF.{u}
    (fun i => ((![r, α, β, n] : Fin 4 → classSub (InL R)) i : V)) fun i => Subtype.property _
  have hord : ∀ {γ : classSub (InL R)}, IsOrd γ → (γ : V) ∈ Lv R Θ → (γ : V) ∈ Θ :=
      fun {γ} hγ h2 => by
    have h3 := (mem_Vs hΘ.1).1 ((mem_sep).1 (hΘ' ▸ h2)).1
    rwa [show rk (γ : V) = γ from rk_ord (e.isOrd_iff.2 hγ)] at h3
  have hS' : lvSet R (r : V) Θ α β n = S := SetModel.ext fun z => by
    rw [mem_lvSet]
    have key : ∀ y : classSub (InL R), (y : V) ∈ R →
        (RIn (Lv R Θ) odcF.{u} ![(r : V), α, β, n, y] ↔ y ∈ S) := fun y hy => by
      rw [h1 _ fun i => by
        fin_cases i <;> [exact hc 0; exact hc 1; exact hc 2; exact hc 3;
          exact isTrans_Lv _ _ _ (self_mem_Lv R Θ) _ hy], hSo]
      refine Iff.trans ?_ (UP.mem_odc_real.{u}.choose_spec ⟨classSub (InL R)⟩ ![r, α, β, n, y]).symm
      rw [← rC_iff]
      refine iff_of_eq (congrArg _ ?_)
      ext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨hz, h2⟩
      exact e.mem_iff.2 ((key ⟨z, (inL_self R).mem hz⟩ hz).1 h2)
    · intro hz
      have hzL : InL R z := S.property.mem hz
      have h2 : (⟨z, hzL⟩ : classSub (InL R)) ∈ S := e.mem_iff.1 hz
      have h3 : z ∈ R := h _ hzL (e.mem_Rl_iff.2 (hS _ h2))
      exact ⟨h3, (key ⟨z, hzL⟩ h3).2 h2⟩
  refine h' r Θ α β n (h _ r.property (e.mem_Rl_iff.2 hr)) hΘ.1
    ⟨hord hα (hc 1), hord hβ (hc 2), e.mem_omega_iff.2 hn, fun h2 => hdet (isDet_of_rDet ?_)⟩
  rw [hS'] at h2
  rw [← hRl]; exact e.rDet_iff.1 h2

end Model

end Larson2012
