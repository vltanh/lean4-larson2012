module

public import Larson2012.Wellfoundedness.SemiProper
public import SetModel.StationaryTower.HullPair

/-!
# Semi-proper sets in the levels of the cumulative hierarchy

The proof of Theorem 3.10 uses that a set which is not semi-proper in `V` is not semi-proper in a
transitive class `M` that contains enough of `V`, and that conditions which are compatible in `M`
are compatible in `V`. Here these statements are evaluated in a level `V_η ⊆ M`, for an inaccessible
cardinal `η`.

* `badSet o κ D`: the elementary submodels of `V_{κ+1}` that are not in `sp(D)`.
* `BadAt o κ D`: the set `D` is not semi-proper at the limit ordinal `κ`.
* `BelowBad o κ D b d`: the condition `d` lies below `badSet o κ D` and below `b`.
* `exists_rIn_badAt`, `exists_rIn_belowBad`: formulas whose truth values in `V_η` are those of the
  last two predicates in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set `X` has the trace on `γ` that Definition 3.1 asks for in the size-`γ` tower:
`|X ∩ γ| = γ`, or no condition for the full tower. -/
def FullTrace : Option V → V → Prop
  | none, _ => True
  | some γ, X => γ ≼ᶜ X ∩ γ

@[defn] protected theorem DP.fullTrace (o : Option V) {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => FullTrace o (f c) := by
  cases o with
  | none => exact (by prove_def : DP fun c : Fin n → V => f c = f c).congr fun _ =>
      iff_of_true trivial rfl
  | some γ => change DP fun c => γ ≼ᶜ f c ∩ γ; prove_def

/-- The set of the elementary submodels `X` of `V_{κ+1}` of size less than `κ` with `D ∈ X` that do
not belong to `sp(D)`. For the size-`γ` tower, only the `X` with `|X| = |X ∩ γ| = γ` are taken. -/
noncomputable def badSet (o : Option V) (κ D : V) : V :=
  sep (subs o (Vs (succ κ))) fun X => SizeLt X κ ∧ IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧
    FullTrace o X ∧ X ∉ sp κ D

theorem mem_badSet {o : Option V} {κ D X : V} : X ∈ badSet o κ D ↔ X ∈ subs o (Vs (succ κ)) ∧
    SizeLt X κ ∧ IsElemSub X (Vs (succ κ)) ∧ D ∈ X ∧ FullTrace o X ∧ X ∉ sp κ D := by
  rw [badSet, mem_sep (by prove_def)]

/-- The set `D` is not semi-proper at the limit ordinal `κ`, which is greater than the size `γ` in
the case of a size-`γ` tower. -/
def BadAt (o : Option V) (κ D : V) : Prop :=
  IsLim κ ∧ (∀ γ, o = some γ → γ ∈ κ) ∧ ¬ IsSemiProperFor o κ D

@[defn] protected theorem DP.badAt (o : Option V) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => BadAt o (f c) (g c) := by
  cases o with
  | none =>
    exact (by prove_def : DP fun c => IsLim (f c) ∧ ¬ IsSemiProperFor none (f c) (g c)).congr
      fun c => by simp [BadAt]
  | some γ =>
    exact (by prove_def : DP fun c => IsLim (f c) ∧ γ ∈ f c ∧
      ¬ IsSemiProperFor (some γ) (f c) (g c)).congr fun c => by simp [BadAt]

/-- The set `d` is a condition of the tower below `badSet o κ D` and below `b`. -/
def BelowBad (o : Option V) (κ D b d : V) : Prop :=
  Stat d ∧ d ⊆ subs o (sUnion d) ∧ Pr d (badSet o κ D) ∧ Pr d b

@[defn] protected theorem DT.badSet (o : Option V) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => badSet o (f c) (g c) := by unfold Larson2012.badSet; prove_def

@[defn] protected theorem DP.belowBad (o : Option V) {f g h k : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => BelowBad o (f c) (g c) (h c) (k c) := by
  unfold BelowBad; prove_def

/-- Definition 3.1 in terms of functions, for the full tower. -/
theorem isSemiProper_iff {κ D : V} : IsSemiProper κ D ↔
    ∃ f, IsFunc f (FinSeq (Vs (succ κ))) (Vs (succ κ)) ∧
      ∀ X, X ∈ Pk κ (Vs (succ κ)) → ClosedSeq f X → X ∈ sp κ D := by
  constructor
  · rintro ⟨c, ⟨f, hf, h1⟩, h2⟩
    exact ⟨f, hf, fun X hX hc => h2 X ((h1 X).2 ⟨hX, hc⟩)⟩
  · rintro ⟨f, hf, h1⟩
    exact ⟨_, isClubIn_clubOf hf, fun X hX => h1 X (mem_clubOf.1 hX).1 (mem_clubOf.1 hX).2⟩

/-- Definition 3.1 in terms of functions, for the size-`γ` tower. -/
theorem isSemiProperFor_some_iff {γ κ D : V} : IsSemiProperFor (some γ) κ D ↔
    ∃ f, IsFunc f (FinSeq (Vs (succ κ))) (Vs (succ κ)) ∧
      ∀ X, X ∈ pkEq (Vs (succ κ)) γ → ClosedSeq f X → γ ≼ᶜ X ∩ γ → X ∈ sp κ D := by
  constructor
  · rintro ⟨c, ⟨f, hf, h1⟩, h2⟩
    exact ⟨f, hf, fun X hX hc => h2 X ((h1 X).2 ⟨hX, hc⟩)⟩
  · rintro ⟨f, hf, h1⟩
    exact ⟨_, isClubIn_clubOf hf, fun X hX => h1 X (mem_clubOf.1 hX).1 (mem_clubOf.1 hX).2⟩

end Defs

/-! ### Full end embeddings -/

section Embedding

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}

theorem closedSeq_map_iff (e : EndEmb W U) {f A : W} :
    ClosedSeq (e f) (e A) ↔ ClosedSeq f A := by
  unfold ClosedSeq
  rw [← e.map_FinSeq, e.forall_mem]
  simp only [← e.map_app, e.mem_iff]

theorem isElemSub_map_iff (e : EndEmb W U) {X M : W} :
    IsElemSub (e X) (e M) ↔ IsElemSub X M := by
  unfold IsElemSub
  rw [← e.map_Vs_omega, ← e.map_FinSeq, e.subset_iff, e.forall_mem, Ne, Ne, ← e.map_empty (W := W),
    e.eq_iff]
  simp only [e.forall_mem, ← e.map_Sat, e.mem_iff]

variable (he : e.Full)
include he

theorem map_pkEq_of_full (X κ : W) : e (pkEq X κ) = pkEq (e X) (e κ) := by
  rw [pkEq, e.map_sep (P' := fun A => A ≼ᶜ e κ ∧ e κ ≼ᶜ A) (fun w _ => by simp only [he.leC_iff])
    (by prove_def) (by prove_def), he.map_power, pkEq]

theorem map_subs_of_full (o : Option W) (X : W) : e (subs o X) = subs (o.map e) (e X) := by
  cases o with
  | none => exact he.map_power X
  | some κ => exact map_pkEq_of_full he X κ

theorem stat_map_iff {a : W} : Stat (e a) ↔ Stat a := by
  rw [stat_iff, stat_iff, ← e.map_sUnion, ← e.map_FinSeq, Ne, Ne, ← e.map_empty (W := W), e.eq_iff]
  refine and_congr_right fun _ => ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · obtain ⟨A, hA, h1⟩ := h (e f) (e.isFunc_iff.2 hf)
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    exact ⟨A, hA', (closedSeq_map_iff e).1 h1⟩
  · obtain ⟨f, hf', rfl⟩ := he.exists_func hf
    obtain ⟨A, hA, h1⟩ := h f hf'
    exact ⟨e A, e.mem_iff.2 hA, (closedSeq_map_iff e).2 h1⟩

theorem capturesBy_map_iff {κ M D X Y : W} (hκ : IsOrd κ) :
    CapturesBy (e κ) (e M) (e D) (e X) (e Y) ↔ CapturesBy κ M D X Y := by
  unfold CapturesBy EndExtends
  rw [← he.map_Vs hκ, isElemSub_map_iff]
  simp only [← e.map_inter, ← e.map_rk, ← he.map_Vs (isOrd_rk _), e.subset_iff, e.eq_iff,
    e.exists_mem, e.mem_iff, ← e.map_sUnion]

theorem map_sp {κ D : W} (hκ : IsOrd κ) : e (sp κ D) = sp (e κ) (e D) := by
  refine e.eq_of fun u => ?_
  have h1 : Vs (succ (e κ)) = e (Vs (succ κ)) := by rw [he.map_Vs hκ.succ, e.map_succ]
  have key : ∀ X : W, e X ∈ sp (e κ) (e D) ↔ X ∈ sp κ D := fun X => by
    rw [mem_sp, mem_sp, h1, e.subset_iff, he.sizeLt_iff, isElemSub_map_iff, e.mem_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨Y, hY⟩
      obtain ⟨Y, rfl⟩ := he _ Y hY.1.1
      exact ⟨Y, (capturesBy_map_iff he hκ).1 hY⟩
    · rintro ⟨Y, hY⟩; exact ⟨e Y, (capturesBy_map_iff he hκ).2 hY⟩
  constructor
  · intro hu
    have h2 := (mem_sp.1 hu).1.1
    rw [h1] at h2
    obtain ⟨X, rfl⟩ := he _ u h2
    exact ⟨X, (key X).1 hu, rfl⟩
  · rintro ⟨X, hX, rfl⟩; exact (key X).2 hX

theorem fullTrace_map_iff {o : Option W} {X : W} :
    FullTrace (o.map e) (e X) ↔ FullTrace o X := by
  cases o with
  | none => exact Iff.rfl
  | some γ =>
    change e γ ≼ᶜ e X ∩ e γ ↔ γ ≼ᶜ X ∩ γ
    rw [← e.map_inter, he.leC_iff]

theorem map_badSet {o : Option W} {κ D : W} (hκ : IsOrd κ) :
    e (badSet o κ D) = badSet (o.map e) (e κ) (e D) := by
  rw [badSet, e.map_sep (P' := fun X => SizeLt X (e κ) ∧ IsElemSub X (Vs (succ (e κ))) ∧ e D ∈ X ∧
    FullTrace (o.map e) X ∧ X ∉ sp (e κ) (e D)) (fun X _ => ?_) (by prove_def) (by prove_def),
    map_subs_of_full he, he.map_Vs hκ.succ, e.map_succ, badSet]
  rw [← e.map_succ, ← he.map_Vs hκ.succ, he.sizeLt_iff, isElemSub_map_iff, e.mem_iff,
    fullTrace_map_iff he, ← map_sp he hκ, e.mem_iff]

theorem isSemiProperFor_map_iff {o : Option W} {κ D : W} (hκ : IsOrd κ) :
    IsSemiProperFor (o.map e) (e κ) (e D) ↔ IsSemiProperFor o κ D := by
  have h1 : Vs (succ (e κ)) = e (Vs (succ κ)) := by rw [he.map_Vs hκ.succ, e.map_succ]
  cases o with
  | none =>
    change IsSemiProper (e κ) (e D) ↔ IsSemiProper κ D
    rw [isSemiProper_iff, isSemiProper_iff, h1, ← e.map_FinSeq, ← he.map_Pk, ← map_sp he hκ]
    constructor
    · rintro ⟨f, hf, h2⟩
      obtain ⟨f, hf', rfl⟩ := he.exists_func hf
      exact ⟨f, hf', fun X hX hc =>
        e.mem_iff.1 (h2 (e X) (e.mem_iff.2 hX) ((closedSeq_map_iff e).2 hc))⟩
    · rintro ⟨f, hf, h2⟩
      exact ⟨e f, e.isFunc_iff.2 hf, e.forall_mem.2 fun X hX hc =>
        e.mem_iff.2 (h2 X hX ((closedSeq_map_iff e).1 hc))⟩
  | some γ =>
    change IsSemiProperFor (some (e γ)) (e κ) (e D) ↔ _
    rw [isSemiProperFor_some_iff, isSemiProperFor_some_iff, h1, ← e.map_FinSeq,
      ← map_pkEq_of_full he, ← map_sp he hκ]
    constructor
    · rintro ⟨f, hf, h2⟩
      obtain ⟨f, hf', rfl⟩ := he.exists_func hf
      exact ⟨f, hf', fun X hX hc ht => e.mem_iff.1 (h2 (e X) (e.mem_iff.2 hX)
        ((closedSeq_map_iff e).2 hc) (by rwa [← e.map_inter, he.leC_iff]))⟩
    · rintro ⟨f, hf, h2⟩
      exact ⟨e f, e.isFunc_iff.2 hf, e.forall_mem.2 fun X hX hc ht =>
        e.mem_iff.2 (h2 X hX ((closedSeq_map_iff e).1 hc) (by
          rwa [← e.map_inter, he.leC_iff] at ht))⟩

theorem badAt_map_iff {o : Option W} {κ D : W} :
    BadAt (o.map e) (e κ) (e D) ↔ BadAt o κ D := by
  unfold BadAt
  rw [e.isLim_iff]
  refine and_congr_right fun hκ => and_congr ?_ (not_congr (isSemiProperFor_map_iff he hκ.1))
  cases o with
  | none => simp
  | some γ => simp

theorem belowBad_map_iff {o : Option W} {κ D b d : W} (hκ : IsOrd κ) :
    BelowBad (o.map e) (e κ) (e D) (e b) (e d) ↔ BelowBad o κ D b d := by
  unfold BelowBad
  rw [stat_map_iff he, ← e.map_sUnion, ← map_subs_of_full he, e.subset_iff, ← map_badSet he hκ,
    e.pr_iff, e.pr_iff]

end Embedding

/-! ### Truth in the levels `V_η` -/

section Levels

variable {V : Type u}

/-- One formula defines `BadAt` in all models of ZF. The last variable stands for `γ` in the case of
the size-`γ` tower. -/
theorem up_badAt (o : Option V) : UP.{u} fun _ (c : Fin 3 → _) =>
    BadAt (o.map fun _ => c 2) (c 0) (c 1) := by
  cases o with
  | none =>
    refine UP.congr (P := fun _ (c : Fin 3 → _) => IsLim (c 0) ∧ ¬ IsSemiProper (c 0) (c 1)) ?_ ?_
    · unfold IsSemiProper IsClubIn sp CapturesBy EndExtends IsElemSub ClosedSeq; prove_up
    · intro A c; simp [BadAt, IsSemiProperFor]
  | some γ =>
    refine UP.congr (P := fun _ (c : Fin 3 → _) => IsLim (c 0) ∧ c 2 ∈ c 0 ∧
      ¬ ∃ d, IsClubIn (pkEq (Vs (succ (c 0))) (c 2)) (Vs (succ (c 0))) d ∧
        ∀ X, X ∈ d → c 2 ≼ᶜ X ∩ c 2 → X ∈ sp (c 0) (c 1)) ?_ ?_
    · unfold IsClubIn pkEq sp CapturesBy EndExtends IsElemSub ClosedSeq; prove_up
    · intro A c; simp [BadAt, IsSemiProperFor]

/-- One formula defines `BelowBad` in all models of ZF. -/
theorem up_belowBad (o : Option V) : UP.{u} fun _ (c : Fin 5 → _) =>
    BelowBad (o.map fun _ => c 2) (c 0) (c 1) (c 3) (c 4) := by
  cases o with
  | none =>
    refine UP.congr (P := fun _ (c : Fin 5 → _) => Stat (c 4) ∧ c 4 ⊆ power (sUnion (c 4)) ∧
      Pr (c 4) (sep (power (Vs (succ (c 0)))) fun X => SizeLt X (c 0) ∧
        IsElemSub X (Vs (succ (c 0))) ∧ c 1 ∈ X ∧ X ∉ sp (c 0) (c 1)) ∧ Pr (c 4) (c 3)) ?_ ?_
    · unfold Stat IsStatIn IsClubIn sp CapturesBy EndExtends IsElemSub ClosedSeq Pr; prove_up
    · intro A c; simp [BelowBad, badSet, subs, FullTrace]
  | some γ =>
    refine UP.congr (P := fun _ (c : Fin 5 → _) => Stat (c 4) ∧ c 4 ⊆ pkEq (sUnion (c 4)) (c 2) ∧
      Pr (c 4) (sep (pkEq (Vs (succ (c 0))) (c 2)) fun X => SizeLt X (c 0) ∧
        IsElemSub X (Vs (succ (c 0))) ∧ c 1 ∈ X ∧ c 2 ≼ᶜ X ∩ c 2 ∧ X ∉ sp (c 0) (c 1)) ∧
          Pr (c 4) (c 3)) ?_ ?_
    · unfold Stat IsStatIn IsClubIn pkEq sp CapturesBy EndExtends IsElemSub ClosedSeq Pr; prove_up
    · intro A c; simp [BelowBad, badSet, subs, FullTrace]

variable [L.Structure V] [IsZFC V]

/-- A formula whose truth value in `V_η`, for an inaccessible cardinal `η`, says whether `D` is not
semi-proper at `κ`. -/
theorem exists_rIn_badAt (o : Option V) : ∃ φ : L.BoundedFormula Empty 3, ∀ η : V, IsInacc η →
    (∀ γ, o = some γ → γ ∈ Vs η) → ∀ κ D, κ ∈ Vs η → D ∈ Vs η →
      (RIn (Vs η) φ ![κ, D, o.getD ∅] ↔ BadAt o κ D) := by
  obtain ⟨φ, hφ⟩ := up_badAt o
  refine ⟨φ, fun η hη ho κ D hκ hD => ?_⟩
  have := hη.isZFC_Vs
  have he := full_setEmb_Vs hη.isLim
  have h0 : o.getD ∅ ∈ Vs η := by
    cases o with
    | none => exact ord_mem_Vs hη.isLim (empty_mem_lim hη.isLim)
    | some γ => exact ho γ rfl
  let c : Fin 3 → setSub (Vs η) := ![⟨κ, hκ⟩, ⟨D, hD⟩, ⟨_, h0⟩]
  rw [show (![κ, D, o.getD ∅] : Fin 3 → V) = fun i => (c i : V) from
    funext (by simp [Fin.forall_fin_succ, c]), rIn_iff, ← hφ ⟨setSub (Vs η)⟩ c]
  refine (badAt_map_iff he (o := o.map fun _ => c 2) (κ := c 0) (D := c 1)).symm.trans ?_
  cases o <;> exact Iff.rfl

/-- A formula whose truth value in `V_η`, for an inaccessible cardinal `η`, says whether `d` is a
condition below `b` and below the set of the counterexamples at `κ`. -/
theorem exists_rIn_belowBad (o : Option V) : ∃ φ : L.BoundedFormula Empty 5, ∀ η : V, IsInacc η →
    (∀ γ, o = some γ → γ ∈ Vs η) → ∀ κ D b d, IsOrd κ → κ ∈ Vs η → D ∈ Vs η → b ∈ Vs η →
      d ∈ Vs η → (RIn (Vs η) φ ![κ, D, o.getD ∅, b, d] ↔ BelowBad o κ D b d) := by
  obtain ⟨φ, hφ⟩ := up_belowBad o
  refine ⟨φ, fun η hη ho κ D b d hκO hκ hD hb hd => ?_⟩
  have := hη.isZFC_Vs
  have he := full_setEmb_Vs hη.isLim
  have h0 : o.getD ∅ ∈ Vs η := by
    cases o with
    | none => exact ord_mem_Vs hη.isLim (empty_mem_lim hη.isLim)
    | some γ => exact ho γ rfl
  let c : Fin 5 → setSub (Vs η) := ![⟨κ, hκ⟩, ⟨D, hD⟩, ⟨_, h0⟩, ⟨b, hb⟩, ⟨d, hd⟩]
  rw [show (![κ, D, o.getD ∅, b, d] : Fin 5 → V) = fun i => (c i : V) from
    funext (by simp [Fin.forall_fin_succ, c]), rIn_iff, ← hφ ⟨setSub (Vs η)⟩ c]
  refine (belowBad_map_iff he (o := o.map fun _ => c 2) (κ := c 0) (D := c 1) (b := c 3)
    (d := c 4) ((setEmb (isTrans_Vs hη.isLim.1)).isOrd_iff.1 hκO)).symm.trans ?_
  cases o <;> exact Iff.rfl

end Levels

end Larson2012
