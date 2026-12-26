module

public import Larson2012.Wellfoundedness.SemiProperLevels
public import SetModel.SetTheory.DerivedMeasures
public import SetModel.SetTheory.LevyLevels

/-!
# The embedding argument of Theorem 3.10

Let `j : V_μ → N` be an elementary embedding with critical point `κ`, let `D ⊆ V_κ`, and let `g` be
a function on the finite sequences of elements of `V_{κ+1}` whose closed sets are elementary
submodels.

* `SeqClosedIn Q g Y`: the set `Y` is closed under `g` at the finite sequences in `Q`.
* `StrongEmb.exists_hull`: a subset `S ∈ N` of `j(V_{κ+1})` has a hull `Y ∈ N` for the function
  `j(g)`. It is contained in every set that contains `S` and is closed under `j(g)`, also outside
  `N`.
* `StrongEmb.mem_sp`: an elementary submodel `X` of `V_{κ+1}` of size less than `κ` belongs to
  `sp(D)`, if some `Y ∈ N` that is closed under `j(g)` shows that `j(X)` has the same property for
  `j(D)`.
* `stat_badSet`: the set `badSet o κ D` of the elementary submodels of `V_{κ+1}` that are not in
  `sp(D)` is stationary, if `D` is not semi-proper.
* `StrongEmb.exists_mem_sp`: if `badSet o κ D` is compatible with an element of `j(D)`, then one of
  its elements belongs to `sp(D)`.
* `IsWoodin.exists_strongEmb_of_isFunc`: for a Woodin cardinal `δ` and `f : δ → δ`, an embedding `j`
  with critical point `κ`, `j(f)(κ) = f(κ)`, and a strength above `f(κ)`.
* `IsCaptureFun o δ D f`: the function `f` in the proof of Theorem 3.10, whose value `f(α)` bounds
  an element of `D_ξ` that is compatible with the counterexamples at `α`.
* `exists_isMeasurable_semiProper`: Theorem 3.10 for both kinds of towers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The set `Y` is closed under `g` at the finite sequences of elements of `Y` that belong to `Q`.
-/
def SeqClosedIn (Q g Y : V) : Prop :=
  ∀ t, t ∈ Q → (∃ k, k ∈ (omega : V) ∧ IsFunc t k Y) → app g t ∈ Y

@[defn] protected theorem DP.seqClosedIn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => SeqClosedIn (f c) (g c) (h c) := by unfold SeqClosedIn; prove_def

theorem seqClosedIn_iff {Q g Y : V} (h : FinSeq Y ⊆ Q) : SeqClosedIn Q g Y ↔ ClosedSeq g Y :=
  ⟨fun h1 t ht => h1 t (h t ht) (mem_FinSeq.1 ht), fun h1 t _ ht => h1 t (mem_FinSeq.2 ht)⟩

/-- The stages of the closure of the set `S` under the function `g` on finite sequences. -/
noncomputable def seqStage (g S k : V) : V :=
  recV (fun k G => S ∪ bigU k fun m => repl (FinSeq (app G m)) (app g)) k

@[defn] protected theorem DT.seqStage {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => seqStage (f c) (g c) (h c) := by
  unfold Larson2012.seqStage; prove_def

theorem mem_seqStage {g S k z : V} : z ∈ seqStage g S k ↔
    z ∈ S ∨ ∃ m, m ∈ k ∧ ∃ t, t ∈ FinSeq (seqStage g S m) ∧ z = app g t := by
  have h : seqStage g S k = S ∪ bigU k fun m => repl (FinSeq (seqStage g S m)) (app g) := by
    refine (recV_eq (H := fun k G => S ∪ bigU k fun m => repl (FinSeq (app G m)) (app g)) k).trans
      (congrArg _ (bigU_congr fun m hm => ?_))
    rw [app_lam hm (by prove_def)]; rfl
  rw [h, mem_union, mem_bigU (by prove_def)]
  simp only [mem_repl (F := app g) (by prove_def)]

theorem seqStage_mono {g S k m : V} (h : m ⊆ k) : seqStage g S m ⊆ seqStage g S k := fun _ hz =>
  mem_seqStage.2 ((mem_seqStage.1 hz).imp_right fun ⟨i, hi, ht⟩ => ⟨i, h i hi, ht⟩)

theorem seqStage_subset {g S k W : V} (hg : IsFunc g (FinSeq W) W) (hS : S ⊆ W) :
    seqStage g S k ⊆ W :=
  mem_induction (P := fun k => seqStage g S k ⊆ W) (by prove_def) (fun _ ih z hz => by
    rcases mem_seqStage.1 hz with hz | ⟨m, hm, t, ht, rfl⟩
    · exact hS z hz
    · exact hg.app_mem (FinSeq_subset (ih m hm) t ht)) k

/-- The set `Y` contains `S` and is closed under `g` at the elements of `Q`, and the sequence `s`
shows that it is contained in every set with these properties: the elements of `s(k)` are elements
of `S` and values of `g` at finite sequences of elements of the earlier sets `s(m)`. -/
def IsHullBy (W Q g B w S Y s : V) : Prop :=
  (∀ x, x ∈ S → x ∈ Y) ∧ (∀ t, t ∈ Q → (∃ k, k ∈ w ∧ IsFunc t k Y) → ∃ y, y ∈ Y ∧ y = app g t) ∧
    (∀ y, y ∈ Y → ∃ k, k ∈ w ∧ y ∈ app s k) ∧
    ∀ k, k ∈ w → ∀ z, z ∈ W → z ∈ app s k → z ∈ S ∨ ∃ m, m ∈ k ∧ ∃ t, t ∈ Q ∧
      (∃ i, i ∈ w ∧ ∃ u, u ∈ B ∧ u = app s m ∧ IsFunc t i u) ∧ z = app g t

local macro_rules
  | `(tactic| d0_step) => `(tactic| with_reducible refine D0.isFunc ?_ ?_ ?_)

/-- Every element of `B` has a hull in `B`, which is shown by a sequence in `F`. -/
def HasHulls (W Q g B w F : V) : Prop :=
  ∀ S, S ∈ B → ∃ Y, Y ∈ B ∧ ∃ s, s ∈ F ∧ IsHullBy W Q g B w S Y s

theorem d0_hasHulls : D0.{u} (n := 6) fun _ c => HasHulls (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold HasHulls IsHullBy; prove_d0

/-- Some `Y ∈ B` contains `X`, is closed under `g` at the finite sequences in `Q`, has no other
elements in `U` than those of `X`, and captures an element of `D`. -/
def HasCapturing (Q g B w D X U : V) : Prop :=
  ∃ Y, Y ∈ B ∧ (∀ t, t ∈ Q → (∃ k, k ∈ w ∧ IsFunc t k Y) → ∃ y, y ∈ Y ∧ y = app g t) ∧
    (∀ x, x ∈ X → x ∈ Y) ∧ (∀ y, y ∈ Y → y ∈ U → y ∈ X) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧
      ∃ u, u ∈ d ∧ (∀ z, z ∈ u → z ∈ Y) ∧ ∀ z, z ∈ Y → (∃ v, v ∈ d ∧ z ∈ v) → z ∈ u

theorem d0_hasCapturing :
    D0.{u} (n := 7) fun _ c => HasCapturing (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold HasCapturing; prove_d0

theorem d0_isFunc : D0.{u} (n := 3) fun _ c => IsFunc (c 0) (c 1) (c 2) :=
  .isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩

theorem exists_eq_inter_sUnion {Y d : V} : (∃ u, u ∈ d ∧ (∀ z, z ∈ u → z ∈ Y) ∧
    ∀ z, z ∈ Y → (∃ v, v ∈ d ∧ z ∈ v) → z ∈ u) ↔ Y ∩ sUnion d ∈ d := by
  refine ⟨fun ⟨u, hu, h1, h2⟩ => ?_, fun h => ⟨_, h, fun z hz => (mem_inter.1 hz).1, fun z hz h' =>
    mem_inter.2 ⟨hz, mem_sUnion.2 h'⟩⟩⟩
  rwa [show Y ∩ sUnion d = u from ext fun z => ⟨fun hz => ?_, fun hz => mem_inter.2 ⟨h1 z hz, ?_⟩⟩]
  · obtain ⟨hz, h3⟩ := mem_inter.1 hz
    exact h2 z hz (mem_sUnion.1 h3)
  · exact mem_sUnion.2 ⟨u, hu, hz⟩

theorem IsHullBy.subset {W Q g B S Y s X : V} (h : IsHullBy W Q g B omega S Y s)
    (hB : ∀ u, u ∈ B → u ⊆ W) (hY : Y ⊆ W) (hS : S ⊆ X) (hX : SeqClosedIn Q g (X ∩ W)) : Y ⊆ X := by
  have h1 : ∀ k, k ∈ (omega : V) → ∀ z, z ∈ W → z ∈ app s k → z ∈ X := fun k hk =>
    mem_induction (P := fun k => k ∈ (omega : V) → ∀ z, z ∈ W → z ∈ app s k → z ∈ X) (by prove_def)
      (fun k ih hk z hz hzk => by
        rcases h.2.2.2 k hk z hz hzk with h2 | ⟨m, hm, t, ht, ⟨i, hi, u, hu, rfl, h3⟩, rfl⟩
        · exact hS z h2
        · refine (mem_inter.1 (hX t ht ⟨i, hi, h3.isFn.isFunc fun a ha => ?_⟩)).1
          have h4 := hB _ hu _ (h3.app_mem ha)
          exact mem_inter.2 ⟨ih m hm (isOrd_omega.trans hm hk) _ h4 (h3.app_mem ha), h4⟩) k hk
  intro y hy
  obtain ⟨k, hk, h2⟩ := h.2.2.1 y hy
  exact h1 k hk y (hY y hy) h2

theorem FinSeq_mem_Vs_of {l X : V} (hl : IsLim l) (hω : omega ∈ l) (hX : X ∈ Vs l) :
    FinSeq X ∈ Vs l :=
  isTrans_mem_Vs hl (y := power (prod omega X)) (fun s hs => by
    obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
    refine mem_power.2 fun p hp => ?_
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hs.1 p hp)
    exact mem_prod.2 ⟨a, b, isOrd_omega.trans ha hn, hb, rfl⟩)
    (power_mem_Vs hl (prod_mem_Vs hl (ord_mem_Vs hl hω) hX))

end ZF

section ZFC

variable [IsZFC V]

/-- Every subset of `W` has a hull for a function on the finite sequences of elements of `W`. -/
theorem hasHulls {W g : V} (hg : IsFunc g (FinSeq W) W) :
    HasHulls W (FinSeq W) g (power W) omega (power (prod omega (power W))) := by
  intro S hS
  rw [mem_power] at hS
  have h1 : ∀ k, seqStage g S k ⊆ W := fun k => seqStage_subset hg hS
  have h2 : ∀ k, k ∈ (omega : V) → app (lam omega (seqStage g S)) k = seqStage g S k :=
    fun k hk => app_lam hk
  refine ⟨bigU omega (seqStage g S), mem_power.2 fun z hz => ?_, lam omega (seqStage g S),
    mem_power.2 (((isFn_lam _).isFunc fun k hk => ?_).1), fun x hx => ?_, fun t _ ht => ?_,
    fun y hy => ?_, fun k hk z _ hz => ?_⟩
  · obtain ⟨k, -, hz⟩ := (mem_bigU (by prove_def)).1 hz
    exact h1 k z hz
  · rw [h2 k hk]; exact mem_power.2 (h1 k)
  · exact (mem_bigU (by prove_def)).2 ⟨∅, empty_mem_omega, mem_seqStage.2 (.inl hx)⟩
  · obtain ⟨i, hi, ht⟩ := exists_stage_of_FinSeq (C := seqStage g S) (by prove_def)
      (fun i j hj hi => seqStage_mono ((isOrd_of_mem_omega hj).1 i hi)) (mem_FinSeq.2 ht)
    exact ⟨_, (mem_bigU (by prove_def)).2 ⟨succ i, succ_mem_omega hi,
      mem_seqStage.2 (.inr ⟨i, by simp, t, ht, rfl⟩)⟩, rfl⟩
  · obtain ⟨k, hk, hy⟩ := (mem_bigU (by prove_def)).1 hy
    exact ⟨k, hk, by rwa [h2 k hk]⟩
  · rw [h2 k hk] at hz
    refine (mem_seqStage.1 hz).imp_right fun ⟨m, hm, t, ht, hz⟩ => ?_
    have hmω := isOrd_omega.trans hm hk
    obtain ⟨i, hi, h3⟩ := mem_FinSeq.1 ht
    exact ⟨m, hm, t, FinSeq_subset (h1 m) t ht, ⟨i, hi, _, mem_power.2 (h1 m), (h2 m hmω).symm, h3⟩,
      hz⟩

/-- The elementary submodels of `V_{κ+1}` that do not belong to `sp(D)` form a stationary set, if
`D` is not semi-proper. -/
theorem stat_badSet {o : Option V} {κ D : V} (hD : D ⊆ Vs κ)
    (ho : ∀ γ, o = some γ → γ ∈ κ) (h : ¬ IsSemiProperFor o κ D) :
    Stat (badSet o κ D) ∧ sUnion (badSet o κ D) = Vs (succ κ) := by
  have hDW : D ∈ Vs (succ κ) := mem_Vs'.2 ⟨κ, by simp, hD⟩
  have hW : Vs (succ κ) ≠ ∅ := nonempty_iff.2 ⟨D, hDW⟩
  obtain ⟨g, hg, hgE⟩ := remark1_2_mem hW
  have h1 : ∀ f, IsFunc f (FinSeq (Vs (succ κ))) (Vs (succ κ)) →
      ∃ X, X ∈ badSet o κ D ∧ ClosedSeq f X := fun f hf => by
    obtain ⟨f₁, hf₁, h2⟩ := exists_closedSeq_and hf hg
    obtain ⟨f₂, hf₂, h3⟩ := exists_closedSeq_and hf₁
      (show IsFunc (lam (FinSeq (Vs (succ κ))) fun _ => D) (FinSeq (Vs (succ κ))) (Vs (succ κ)) from
        (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hDW)
    have h4 : ∀ X, X ⊆ Vs (succ κ) → ClosedSeq f₂ X →
        ClosedSeq f X ∧ IsElemSub X (Vs (succ κ)) ∧ D ∈ X := fun X hX hcl => by
      obtain ⟨h5, h6⟩ := h3 X hX hcl
      obtain ⟨h7, h8⟩ := h2 X hX h5
      have h9 := app_empty_mem h6
      rw [app_lam (empty_mem_FinSeq _)] at h9
      exact ⟨h7, hgE X hX h8, h9⟩
    cases o with
    | none =>
      by_contra hcon
      refine h ⟨_, isClubIn_clubOf hf₂, fun X hX => ?_⟩
      obtain ⟨h5, h6⟩ := mem_clubOf.1 hX
      obtain ⟨h7, h8⟩ := mem_Pk.1 h5
      obtain ⟨h9, h10, h11⟩ := h4 X h7 h6
      by_contra h12
      exact hcon ⟨X, mem_badSet.2 ⟨mem_power.2 h7, h8, h10, h11, trivial, h12⟩, h9⟩
    | some γ =>
      by_contra hcon
      refine h ⟨_, isClubIn_clubOf hf₂, fun X hX hXγ => ?_⟩
      obtain ⟨h5, h6⟩ := mem_clubOf.1 hX
      obtain ⟨h7, h8, -⟩ := mem_pkEq.1 h5
      obtain ⟨h9, h10, h11⟩ := h4 X h7 h6
      by_contra h12
      exact hcon ⟨X, mem_badSet.2 ⟨h5, ⟨γ, ho γ rfl, h8⟩, h10, h11, hXγ, h12⟩, h9⟩
  have h2 : badSet o κ D ⊆ power (Vs (succ κ)) := fun X hX =>
    subs_subset o _ X (mem_badSet.1 hX).1
  have h3 : IsStatIn (power (Vs (succ κ))) (Vs (succ κ)) (badSet o κ D) :=
    isStatIn_iff.2 ⟨hW, h2, fun f hf => by
      obtain ⟨X, hX, hcl⟩ := h1 f hf
      exact ⟨X, hX, h2 X hX, hcl⟩⟩
  have h4 := stat_sUnion h3
  exact ⟨by rw [Stat, h4]; exact h3, h4⟩

theorem sUnion_pkEq_self (γ : V) : sUnion (pkEq γ γ) = γ :=
  Subset.antisymm (fun _ hz => by
    obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact (mem_pkEq.1 hA).1 _ hz) fun _ hz =>
    mem_sUnion.2 ⟨γ, mem_pkEq.2 ⟨Subset.refl _, .refl _, .refl _⟩, hz⟩

/-- For the size-`γ` tower, the stationary set of the elementary submodels that are not in `sp(D)`
lies below `[γ]^γ`. -/
theorem badSet_pr {κ D γ : V} (hκ : IsLim κ) (hγ : γ ∈ κ)
    (h : sUnion (badSet (some γ) κ D) = Vs (succ κ)) : Pr (badSet (some γ) κ D) (pkEq γ γ) := by
  rw [Pr, h, sUnion_pkEq_self]
  refine ⟨fun ξ hξ => ?_, fun X hX => mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2,
    leC_of_subset fun z hz => (mem_inter.1 hz).2, (mem_badSet.1 hX).2.2.2.2.1⟩⟩
  exact Vs_mono hκ.1 hκ.1.succ (fun z hz => mem_succ.2 (.inl hz)) ξ
    (ord_mem_Vs hκ (hκ.1.trans hξ hγ))

/-- A stationary set `d` has an element that is the trace on `⋃ d` of a subset of `U ⊇ ⋃ d` that is
closed under a given function. -/
theorem Stat.exists_closed_trace {d U f : V} (hd : Stat d) (hU : sUnion d ⊆ U)
    (hf : IsFunc f (FinSeq U) U) : ∃ B, B ⊆ U ∧ B ∩ sUnion d ∈ d ∧ ClosedSeq f B := by
  obtain ⟨-, -, h1⟩ := isStatIn_iff.1 (lemma1_3_2 hU hd)
  obtain ⟨B, hB, -, h2⟩ := h1 f hf
  obtain ⟨h3, h4⟩ := (mem_sep (by prove_def)).1 hB
  exact ⟨B, mem_power.1 h3, h4, h2⟩

section Embedding

variable {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)
include h

/-- The embedding maps a set of size less than its critical point to its pointwise image. -/
theorem _root_.SetModel.StrongEmb.mem_app_of_sizeLt {X y : V} (hX : X ∈ Vs μ) (hs : SizeLt X κ) :
    y ∈ app j X ↔ ∃ x, x ∈ X ∧ y = app j x := by
  have := h.isZT
  have hκμ : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem
  by_cases h0 : X = ∅
  · subst h0
    rw [h.emb.map_empty h.isTrans_Vs h.trans]
    simp
  · obtain ⟨α, hα, f, hf, hinj⟩ := hs
    obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 h0
    obtain ⟨r, hr, h1⟩ := exists_fn (R := fun ξ x => x ∈ X ∧ ∀ z, z ∈ X → app f z = ξ → z = x) α
      fun ξ _ => by
        by_cases h2 : ∃ z, z ∈ X ∧ app f z = ξ
        · obtain ⟨z, hz, rfl⟩ := h2
          exact ⟨z, hz, fun z' hz' h3 => hinj z' z hz' hz h3⟩
        · exact ⟨x₀, hx₀, fun z hz h3 => (h2 ⟨z, hz, h3⟩).elim⟩
    have hαμ : α ∈ Vs μ := h.isTrans_Vs κ hκμ α hα
    have hrf : IsFunc r α X := hr.isFunc fun ξ hξ => (h1 ξ hξ).1
    refine h.emb.mem_app_iff h.isTrans_Vs h.trans (isTrans_mem_Vs h.card.1.1 hrf.1
      (prod_mem_Vs h.card.1.1 hαμ hX)) hrf (fun x hx => ?_) hX hαμ
      (fun ξ hξ => h.crit.1 ξ (h.lim.1.trans hξ hα)) (h.crit.1 α hα)
    exact ⟨_, hf.app_mem hx, (h1 _ (hf.app_mem hx)).2 x hx rfl⟩

theorem _root_.SetModel.StrongEmb.subset_of_mem_power {T Y : V} (hT : T ∈ Vs μ)
    (hY : Y ∈ app j (power T)) : Y ⊆ app j T :=
  (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ Y, Y ∈ c 0 → ∀ y, y ∈ Y → y ∈ c 1)
    (by prove_d0) ![power T, T] (by simp [Fin.forall_fin_succ, hT, power_mem_Vs h.card.1.1 hT])).2
    (fun _ hY => mem_power.1 hY) Y hY

/-- The subsets in `N` of `j(T)` are the elements of `j(P(T))`. -/
theorem _root_.SetModel.StrongEmb.mem_app_power {T Y : V} (hT : T ∈ Vs μ) (hY : Y ∈ N)
    (hYT : Y ⊆ app j T) : Y ∈ app j (power T) := by
  have := h.isZT
  have := h.isZT'
  let t : setSub (Vs μ) := ⟨T, hT⟩
  let p : setSub (Vs μ) := ⟨power T, power_mem_Vs h.card.1.1 hT⟩
  have h0 : ∀ y : setSub (Vs μ), y ⊆ t → y ∈ p := fun y hy =>
    SetModel.coe_mem_coe.1 (mem_power.2 ((setEmb h.isTrans_Vs).subset_iff.2 hy))
  have h1 : ∀ y : setSub N, y ⊆ h.emb.emb t → y ∈ h.emb.emb p :=
    ((show DP2 (V := setSub (Vs μ)) (W := setSub N) (fun c : Fin 2 → _ => ∀ y, y ⊆ c 1 → y ∈ c 0)
      (fun c => ∀ y, y ⊆ c 1 → y ∈ c 0) by prove_same).map h.emb.emb ![p, t]).2 h0
  exact SetModel.coe_mem_coe.2 (h1 ⟨Y, hY⟩ ((setEmb h.trans).subset_iff.1 hYT))

theorem _root_.SetModel.StrongEmb.union_mem {x y : V} (hx : x ∈ N) (hy : y ∈ N) : x ∪ y ∈ N := by
  have := h.isZT'
  have h1 : (((⟨x, hx⟩ : setSub N) ∪ ⟨y, hy⟩ : setSub N) : V) = x ∪ y :=
    (setEmb h.trans).map_union _ _
  exact h1 ▸ Subtype.property _

theorem _root_.SetModel.StrongEmb.app_mem {x : V} (hx : x ∈ Vs μ) : app j x ∈ N :=
  h.emb.func.app_mem hx

/-- **Hulls in `N`.** A subset `S ∈ N` of `j(W)` is contained in a set `Y ∈ N` that is closed under
the function `j(g)` at the finite sequences of `N`, and `Y` is contained in every set with these
properties. -/
theorem _root_.SetModel.StrongEmb.exists_hull {W g S : V} (hW : W ∈ Vs μ)
    (hg : IsFunc g (FinSeq W) W) (hS : S ∈ N) (hSW : S ⊆ app j W) :
    ∃ Y, Y ∈ N ∧ Y ⊆ app j W ∧ S ⊆ Y ∧ SeqClosedIn (app j (FinSeq W)) (app j g) Y ∧
      ∀ X, S ⊆ X → SeqClosedIn (app j (FinSeq W)) (app j g) (X ∩ app j W) → Y ⊆ X := by
  have := h.isZT
  have hl := h.card.1.1
  have hω := ord_mem_Vs hl h.card.2.1
  have hQ := FinSeq_mem_Vs_of hl h.card.2.1 hW
  have hB := power_mem_Vs hl hW
  have hgμ : g ∈ Vs μ := isTrans_mem_Vs hl hg.1 (prod_mem_Vs hl hQ hW)
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans d0_hasHulls
    ![W, FinSeq W, g, power W, omega, power (prod omega (power W))]
    (by simp [Fin.forall_fin_succ, hW, hQ, hgμ, hB, hω,
      power_mem_Vs hl (prod_mem_Vs hl hω hB)])).2 (hasHulls hg)
  obtain ⟨Y, hY, s, -, h3⟩ := h1 S (h.mem_app_power hW hS hSW)
  change IsHullBy (app j W) (app j (FinSeq W)) (app j g) (app j (power W)) (app j omega) S Y s at h3
  rw [(h.emb.map_omega h.isTrans_Vs h.trans).2] at h3
  have hYW := h.subset_of_mem_power hW hY
  exact ⟨Y, h.trans _ (h.app_mem hB) Y hY, hYW, h3.1, fun t ht htY => by
    obtain ⟨y, hy, rfl⟩ := h3.2.1 t ht htY; exact hy, fun X hSX hX =>
    h3.subset (fun u hu => h.subset_of_mem_power hW hu) hYW hSX hX⟩

/-- **Reflection of an extension.** Let `X` be an elementary submodel of `V_{κ+1}` of size less than
`κ`, and let `Y ∈ N` be closed under `j(g)`, where the closed sets of `g` are elementary submodels
of `V_{κ+1}`. If `Y` contains `j(X)`, has the same elements in `V_κ` as `X`, and captures an element
of `j(D)`, then `X` belongs to `sp(D)`, by elementarity. -/
theorem _root_.SetModel.StrongEmb.mem_sp {D g X Y : V} (hD : D ⊆ Vs κ)
    (hg : IsFunc g (FinSeq (Vs (succ κ))) (Vs (succ κ)))
    (hgE : ∀ A, A ⊆ Vs (succ κ) → ClosedSeq g A → IsElemSub A (Vs (succ κ)))
    (hXκ : SizeLt X κ) (hXe : IsElemSub X (Vs (succ κ))) (hDX : D ∈ X) (hYN : Y ∈ N)
    (hYW : Y ⊆ app j (Vs (succ κ)))
    (hYc : SeqClosedIn (app j (FinSeq (Vs (succ κ)))) (app j g) Y)
    (hjX : ∀ x, x ∈ X → app j x ∈ Y) (hend : ∀ y, y ∈ Y → y ∈ Vs κ → y ∈ X)
    (hcap : ∃ d, d ∈ app j D ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d) : X ∈ sp κ D := by
  have := h.isZT
  have hl := h.card.1.1
  have hω := ord_mem_Vs hl h.card.2.1
  have hW : Vs (succ κ) ∈ Vs μ := Vs_mem_Vs hl (hl.2.2 _ h.κ_mem)
  have hQ := FinSeq_mem_Vs_of hl h.card.2.1 hW
  have hB := power_mem_Vs hl hW
  have hgμ : g ∈ Vs μ := isTrans_mem_Vs hl hg.1 (prod_mem_Vs hl hQ hW)
  have hXμ : X ∈ Vs μ := isTrans_mem_Vs hl hXe.1 hW
  have hU : Vs (rk (X ∩ Vs κ)) ∈ Vs κ := by
    refine Vs_mem_Vs h.lim ((mem_Vs h.lim.1).1 (h.isInacc.smallCard.mem_Vs ?_ fun z hz =>
      (mem_inter.1 hz).2))
    obtain ⟨α, hα, h1⟩ := hXκ
    exact ⟨α, hα, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h1⟩
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans d0_hasCapturing
    ![FinSeq (Vs (succ κ)), g, power (Vs (succ κ)), omega, D, X, Vs (rk (X ∩ Vs κ))]
    (by simp [Fin.forall_fin_succ, hQ, hgμ, hB, hω, h.mem_of_subset hD, hXμ,
      h.mem_of_mem hU])).1 (by
      change HasCapturing (app j (FinSeq (Vs (succ κ)))) (app j g) (app j (power (Vs (succ κ))))
        (app j omega) (app j D) (app j X) (app j (Vs (rk (X ∩ Vs κ))))
      rw [(h.emb.map_omega h.isTrans_Vs h.trans).2, h.app_eq_self hU]
      obtain ⟨d, hd, hdY, hYd⟩ := hcap
      refine ⟨Y, h.mem_app_power hW hYN hYW, fun t ht htY => ⟨_, hYc t ht htY, rfl⟩, fun x hx => ?_,
        fun y hy hyU => ?_, d, hd, hdY, exists_eq_inter_sUnion.2 hYd⟩
      · obtain ⟨x', hx', rfl⟩ := (h.mem_app_of_sizeLt hXμ hXκ).1 hx
        exact hjX x' hx'
      · have hyκ := SetModel.isTrans_Vs h.lim.1 _ hU y hyU
        exact (h.mem_app_of_sizeLt hXμ hXκ).2 ⟨y, hend y hy hyκ, (h.app_eq_self hyκ).symm⟩)
  obtain ⟨Y', hY', h2, h3, h4, d, hd, hdY, h5⟩ := h1
  change Y' ∈ power (Vs (succ κ)) at hY'
  change ∀ t, t ∈ FinSeq (Vs (succ κ)) → (∃ k, k ∈ (omega : V) ∧ IsFunc t k Y') →
    ∃ y, y ∈ Y' ∧ y = app g t at h2
  change ∀ x, x ∈ X → x ∈ Y' at h3
  change ∀ y, y ∈ Y' → y ∈ Vs (rk (X ∩ Vs κ)) → y ∈ X at h4
  change d ∈ D at hd
  rw [mem_power] at hY'
  refine Larson2012.mem_sp.2 ⟨⟨hXe.1, hXκ⟩, hXe, hDX, Y', hgE Y' hY' fun t ht => ?_, h3,
    ⟨fun z hz => ?_, ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, d, hd, hdY,
    exists_eq_inter_sUnion.1 h5⟩
  · obtain ⟨y, hy, rfl⟩ := h2 t (FinSeq_subset hY' t ht) (mem_FinSeq.1 ht)
    exact hy
  · exact mem_inter.2 ⟨h3 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  · exact mem_inter.2 ⟨mem_inter.2 ⟨h3 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩,
      (mem_Vs (isOrd_rk _)).2 (rk_mem hz)⟩
  · obtain ⟨hz, hzρ⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨h4 z (mem_inter.1 hz).1 hzρ, (mem_inter.1 hz).2⟩

/-- **Agreement below the strength.** Let `j` be strong for `S` below `V_l`, and let `T` be the set
of the `x` with `(t, x) ∈ S`, for some `t ∈ V_κ`. Then `j` is strong for `T`, that is,
`j(T ∩ V_κ) ∩ V_l = T ∩ V_l`. -/
theorem _root_.SetModel.StrongEmb.agree_section {S T t : V} (hl : IsLim l) (hκl : κ ∈ l)
    (hS : app j (S ∩ Vs κ) ∩ Vs l = S ∩ Vs l) (ht : t ∈ Vs κ)
    (hT : ∀ x, x ∈ T ↔ opair t x ∈ S) : app j (T ∩ Vs κ) ∩ Vs l = T ∩ Vs l := by
  have hsub : ∀ {X : V}, X ∩ Vs κ ∈ Vs μ := fun {X} =>
    h.mem_of_subset fun z hz => (mem_inter.1 hz).2
  have htl : t ∈ Vs l := Vs_mono h.lim.1 hl.1 (hl.1.1 _ hκl) t ht
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 →
    (x ∈ c 1 ↔ opair (c 2) x ∈ c 3)) (by prove_d0) ![Vs κ, T ∩ Vs κ, t, S ∩ Vs κ]
    (by simp [Fin.forall_fin_succ, h.Vsκ_mem, hsub, h.mem_of_mem ht])).2 fun x hx => by
      change x ∈ T ∩ Vs κ ↔ opair t x ∈ S ∩ Vs κ
      change x ∈ Vs κ at hx
      rw [mem_inter, mem_inter, hT, and_iff_left hx, and_iff_left (opair_mem_Vs h.lim ht hx)]
  change ∀ x, x ∈ app j (Vs κ) → (x ∈ app j (T ∩ Vs κ) ↔ opair (app j t) x ∈ app j (S ∩ Vs κ))
    at h1
  rw [h.app_eq_self ht] at h1
  refine ext fun x => ?_
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hx => ?_
  have h2 := opair_mem_Vs hl htl hx
  rw [h1 x (h.Vs_sub x hx), hT]
  exact ⟨fun h3 => (mem_inter.1 (hS ▸ mem_inter.2 ⟨h3, h2⟩)).1, fun h3 =>
    (mem_inter.1 (hS.symm ▸ mem_inter.2 ⟨h3, h2⟩)).1⟩

/-- The image of the sequence `⟨V_β : β < κ⟩` is a sequence of length `j(κ)` that has the value
`V_β` at each `β < l`, because `V_l` is contained in `N`. -/
theorem _root_.SetModel.StrongEmb.app_app_Vs (hl : IsOrd l) {β : V} (hβ : β ∈ l) :
    β ∈ app j κ ∧ app (app j (lam κ Vs)) β = Vs β := by
  have := h.isZT
  have hκμ : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem
  have hw : ∀ {η}, η ∈ κ → app (lam κ Vs) η = Vs η := fun hη => app_lam hη
  have htr : IsTrans (app j κ) := h.emb.isTrans_app h.isTrans_Vs h.trans hκμ h.lim.1.1
  have htV : IsTrans (app j (Vs κ)) :=
    h.emb.isTrans_app h.isTrans_Vs h.trans h.Vsκ_mem (SetModel.isTrans_Vs h.lim.1)
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ η, η ∈ c 0 →
    (∃ u, u ∈ c 2 ∧ u = app (c 1) η) ∧ ∀ x, x ∈ c 2 →
      (x ∈ app (c 1) η ↔ ∃ γ, γ ∈ η ∧ ∀ y, y ∈ x → y ∈ app (c 1) γ)) (by prove_d0)
    ![κ, lam κ Vs, Vs κ] (by simp [Fin.forall_fin_succ, hκμ, h.lam_Vs_mem, h.Vsκ_mem])).2
    fun η (hη : η ∈ κ) => by
      change (∃ u, u ∈ Vs κ ∧ u = app (lam κ Vs) η) ∧ ∀ x, x ∈ Vs κ →
        (x ∈ app (lam κ Vs) η ↔ ∃ γ, γ ∈ η ∧ ∀ y, y ∈ x → y ∈ app (lam κ Vs) γ)
      rw [hw hη]
      refine ⟨⟨_, Vs_mem_Vs h.lim hη, rfl⟩, fun x _ => mem_Vs'.trans ?_⟩
      exact exists_congr fun γ => and_congr_right fun hγ => by
        rw [hw (h.lim.1.trans hγ hη)]; exact Iff.rfl
  change ∀ η, η ∈ app j κ → (∃ u, u ∈ app j (Vs κ) ∧ u = app (app j (lam κ Vs)) η) ∧
    ∀ x, x ∈ app j (Vs κ) → (x ∈ app (app j (lam κ Vs)) η ↔
      ∃ γ, γ ∈ η ∧ ∀ y, y ∈ x → y ∈ app (app j (lam κ Vs)) γ) at h1
  refine ⟨htr _ h.l_mem β hβ, ?_⟩
  refine mem_induction (P := fun β => β ∈ l → app (app j (lam κ Vs)) β = Vs β) (by prove_def)
    (fun β ih hβ => ?_) β hβ
  obtain ⟨⟨u, hu, h2⟩, h3⟩ := h1 β (htr _ h.l_mem β hβ)
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨γ, hγ, h4⟩ := (h3 x (htV u hu x (h2 ▸ hx))).1 hx
    exact mem_Vs'.2 ⟨γ, hγ, fun y hy => ih γ hγ (hl.trans hγ hβ) ▸ h4 y hy⟩
  · obtain ⟨γ, hγ, h4⟩ := mem_Vs'.1 hx
    exact (h3 x (h.Vs_sub x (Vs_mono (hl.mem hβ) hl (hl.1 _ hβ) x hx))).2
      ⟨γ, hγ, fun y hy => (ih γ hγ (hl.trans hγ hβ)).symm ▸ h4 y hy⟩

theorem _root_.SetModel.StrongEmb.isFunc_app {g x y : V} (hx : x ∈ Vs μ) (hy : y ∈ Vs μ)
    (hg : IsFunc g x y) : IsFunc (app j g) (app j x) (app j y) :=
  (h.emb.d0_iff h.isTrans_Vs h.trans d0_isFunc ![g, x, y] (by simp [Fin.forall_fin_succ, hx, hy,
      isTrans_mem_Vs h.card.1.1 hg.1 (prod_mem_Vs h.card.1.1 hx hy)])).2 hg

/-- **The hull argument in the proof of Theorem 3.10.** Let `a` be a set of elementary submodels of
`V_{κ+1}` of size less than `κ` that contain `D ⊆ V_κ`, and let the stationary set `a` be compatible
with an element `b` of `j(D)`. If the strength of `j` is above the ranks of `V_{κ+1}` and `b`, then
some element of `a` belongs to `sp(D)`.

The set `B` stands for the elementary submodel `X` of the paper: its traces on `⋃ a` and `⋃ b`
belong to `a` and `b`, it contains `b`, and it is closed under `j` and `j(g)`, for a function `g`
whose closed sets are elementary submodels of `V_{κ+1}`. The set `Y ⊆ B` is the hull in `N` of `b`,
`j(B ∩ V_{κ+1})` and `B ∩ (⋃ a ∪ ⋃ b)` for the function `j(g)`, which takes the place of the Skolem
functions of a wellordering of `j(V_{κ+1})`. It shows in `N` that `j(B ∩ V_{κ+1})` belongs to
`j(sp(D))`, and `StrongEmb.mem_sp` gives `B ∩ V_{κ+1} ∈ sp(D)`. -/
theorem _root_.SetModel.StrongEmb.exists_mem_sp {D a b d : V} (hD : D ⊆ Vs κ) (hl : IsLim l)
    (hκl : κ ∈ l) (haU : sUnion a = Vs (succ κ)) (hbl : b ∈ Vs l) (hb : b ∈ app j D)
    (ha : ∀ X, X ∈ a → SizeLt X κ ∧ IsElemSub X (Vs (succ κ)) ∧ D ∈ X) (hd : Stat d)
    (hda : Pr d a) (hdb : Pr d b) : ∃ X, X ∈ a ∧ X ∈ sp κ D := by
  have := h.isZT
  have hμ := h.card.1.1
  have hκO := h.lim.1
  have hκW : Vs κ ⊆ Vs (succ κ) := Vs_mono hκO hκO.succ fun z hz => mem_succ.2 (.inl hz)
  have hWμ : Vs (succ κ) ∈ Vs μ := Vs_mem_Vs hμ (hμ.2.2 _ h.κ_mem)
  have hκWj : app j (Vs κ) ⊆ app j (Vs (succ κ)) :=
    (h.emb.subset_iff h.isTrans_Vs h.trans h.Vsκ_mem hWμ).2 hκW
  have hVW : Vs l ⊆ app j (Vs (succ κ)) := Subset.trans h.Vs_sub hκWj
  have hVN : Vs l ⊆ N := fun z hz => h.trans _ (h.app_mem h.Vsκ_mem) z (h.Vs_sub z hz)
  obtain ⟨g, hg, hgE⟩ := remark1_2_mem (M := Vs (succ κ)) (nonempty_iff.2 ⟨_, hκW ∅
    (ord_mem_Vs h.lim (empty_mem_lim h.lim))⟩)
  have hQ := FinSeq_mem_Vs_of hμ h.card.2.1 hWμ
  have hjg := h.isFunc_app hQ hWμ hg
  -- a set `B` closed under `j` and `j(g)`, which contains `b`
  let U := sUnion d ∪ app j (Vs (succ κ))
  have hWU : app j (Vs (succ κ)) ⊆ U := fun z hz => mem_union.2 (.inr hz)
  have hbU : b ∈ U := hWU b (hVW b hbl)
  obtain ⟨f₁, hf₁, h1⟩ := exists_seq_of_app (X := U) (Z := Vs (succ κ)) (g := j)
    (nonempty_iff.2 ⟨b, hbU⟩) fun x hx _ =>
      hWU _ ((h.emb.mem_iff (h.isTrans_Vs _ hWμ x hx) hWμ).2 hx)
  obtain ⟨f₂, hf₂, h2⟩ := exists_fn (R := fun s y => y ∈ U ∧ (s ∈ app j (FinSeq (Vs (succ κ))) →
    y = app (app j g) s)) (FinSeq U) fun s _ => by
      by_cases hs : s ∈ app j (FinSeq (Vs (succ κ)))
      · exact ⟨_, hWU _ (hjg.app_mem hs), fun _ => rfl⟩
      · exact ⟨b, hbU, fun h' => (hs h').elim⟩
  obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_and hf₁ (hf₂.isFunc fun s hs => (h2 s hs).1)
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf₃
    (show IsFunc (lam (FinSeq U) fun _ => b) (FinSeq U) U from
      (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hbU)
  obtain ⟨B, hBU, hBd, hBcl⟩ := hd.exists_closed_trace (fun z hz => mem_union.2 (.inl hz)) hf₄
  obtain ⟨hB3, hB4⟩ := h4 B hBU hBcl
  obtain ⟨hB1, hB2⟩ := h3 B hBU hB3
  have hbB : b ∈ B := by have h5 := app_empty_mem hB4; rwa [app_lam (empty_mem_FinSeq _)] at h5
  have hBj := h1 B hBU hB1
  have hBg : SeqClosedIn (app j (FinSeq (Vs (succ κ)))) (app j g) (B ∩ app j (Vs (succ κ))) :=
    fun t ht htB => by
      have htB' := FinSeq_subset (fun z hz => (mem_inter.1 hz).1) t (mem_FinSeq.2 htB)
      refine mem_inter.2 ⟨?_, hjg.app_mem ht⟩
      rw [← (h2 t (FinSeq_subset hBU t htB')).2 ht]
      exact hB2 t htB'
  -- the trace of `B` on `V_{κ+1}` is an element of `a`
  have hX : B ∩ Vs (succ κ) ∈ a := by
    have h5 := hda.2 _ hBd
    rwa [haU, inter_inter_of (haU ▸ hda.1)] at h5
  obtain ⟨hXκ, hXe, hDX⟩ := ha _ hX
  have hXμ : B ∩ Vs (succ κ) ∈ Vs μ := isTrans_mem_Vs hμ hXe.1 hWμ
  -- the hull of `j(X)`, `b` and the part of `B` in `⋃ a ∪ ⋃ b`
  let S₁ : V := upair b b ∪ B ∩ (sUnion a ∪ sUnion b)
  have hS₁ : S₁ ∈ Vs l := by
    refine union_mem_Vs hl (upair_mem_Vs hl hbl hbl) (isTrans_mem_Vs hl
      (fun z hz => (mem_inter.1 hz).2) (union_mem_Vs hl ?_ (sUnion_mem_Vs hl hbl)))
    rw [haU]; exact Vs_mem_Vs hl (hl.2.2 _ hκl)
  have hmem : ∀ z, z ∈ B → z ∈ sUnion a ∪ sUnion b → z ∈ S₁ := fun z hz h' =>
    mem_union.2 (.inr (mem_inter.2 ⟨hz, h'⟩))
  obtain ⟨Y, hYN, hYW, hSY, hYc, hYB⟩ := h.exists_hull hWμ hg
    (S := app j (B ∩ Vs (succ κ)) ∪ S₁) (h.union_mem (h.app_mem hXμ) (hVN _ hS₁)) fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact (h.emb.subset_iff h.isTrans_Vs h.trans hXμ hWμ).2 hXe.1 z hz
      · exact hVW z (SetModel.isTrans_Vs hl.1 _ hS₁ z hz)
  have hYB' : Y ⊆ B := hYB B (fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := (h.mem_app_of_sizeLt hXμ hXκ).1 hz
      exact hBj x (mem_inter.1 hx).1 (mem_inter.1 hx).2
    · rcases mem_union.1 hz with hz | hz
      · rw [mem_upair, or_self] at hz; exact hz ▸ hbB
      · exact (mem_inter.1 hz).1) hBg
  have hSY' : S₁ ⊆ Y := fun z hz => hSY z (mem_union.2 (.inr hz))
  refine ⟨_, hX, h.mem_sp hD hg hgE hXκ hXe hDX hYN hYW hYc (fun x hx => ?_) (fun y hy hyκ => ?_)
    ⟨b, hb, hSY' b (mem_union.2 (.inl (by simp))), ?_⟩⟩
  · exact hSY _ (mem_union.2 (.inl ((h.mem_app_of_sizeLt hXμ hXκ).2 ⟨x, hx, rfl⟩)))
  · exact mem_inter.2 ⟨hYB' y hy, hκW y hyκ⟩
  · have h5 := hdb.2 _ hBd
    rw [inter_inter_of hdb.1] at h5
    rwa [show Y ∩ sUnion b = B ∩ sUnion b from ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
    · exact mem_inter.2 ⟨hYB' z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
    · obtain ⟨hz, hz'⟩ := mem_inter.1 hz
      exact mem_inter.2 ⟨hSY' z (hmem z hz (mem_union.2 (.inr hz'))), hz'⟩

/-- If `j` is strong for the function `f : δ → δ` and the strength is above `α < κ` and `f(α)`, then
`f(α) < κ`: the pair `(α, f(α))` belongs to `j(f ∩ V_κ)`, and `j(α) = α`. -/
theorem _root_.SetModel.StrongEmb.app_mem_of_agree {δ f α : V} (hf : IsFunc f δ δ) (hκδ : κ ∈ δ)
    (hδ : IsOrd δ) (hl : IsLim l) (hS : app j (f ∩ Vs κ) ∩ Vs l = f ∩ Vs l) (hα : α ∈ κ)
    (hκl : κ ∈ l) (hfl : app f α ∈ l) : app f α ∈ κ := by
  have hακ : α ∈ Vs κ := ord_mem_Vs h.lim hα
  have hαδ := hδ.trans hα hκδ
  by_contra hcon
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ p, p ∈ c 0 → ∀ t, t ∈ p →
    ∀ y, y ∈ t → ¬ p = opair (c 1) y) (by prove_d0) ![f ∩ Vs κ, α]
    (by simp [Fin.forall_fin_succ, h.mem_of_mem hακ,
      h.mem_of_subset fun z (hz : z ∈ f ∩ Vs κ) => (mem_inter.1 hz).2])).2
      fun p hp t _ y _ hpy => by
        change p ∈ f ∩ Vs κ at hp
        change p = opair α y at hpy
        subst hpy
        obtain ⟨h2, h3⟩ := mem_inter.1 hp
        obtain rfl := (hf.opair_mem_iff hαδ).1 h2
        have h4 := ((SetModel.isTrans_Vs h.lim.1).of_opair_mem h3).2
        rw [mem_Vs h.lim.1, rk_ord (hδ.mem (hf.app_mem hαδ))] at h4
        exact hcon h4
  have h2 : opair α (app f α) ∈ app j (f ∩ Vs κ) :=
    (mem_inter.1 (hS.symm ▸ mem_inter.2 ⟨hf.opair_app_mem hαδ, opair_mem_Vs hl
      (ord_mem_Vs hl (hl.1.trans hα hκl)) (ord_mem_Vs hl hfl)⟩)).1
  refine h1 _ h2 (upair α (app f α)) (by simp [opair]) (app f α) (by simp) ?_
  change _ = opair (app j α) _
  rw [h.app_eq_self hακ]

end Embedding

/-- The critical point of a strong embedding is measurable: the sets `Z ⊆ κ` with `κ ∈ j(Z)` form a
`κ`-complete nonprincipal ultrafilter. -/
theorem _root_.SetModel.StrongEmb.isMeasurable {A κ l μ N j : V} (h : StrongEmb A κ l μ N j) :
    IsMeasurable κ := by
  have := h.isZT
  have hμ := h.card.1.1
  have hκμ : κ ∈ Vs μ := ord_mem_Vs hμ h.κ_mem
  have hs : ∀ {Z}, Z ⊆ κ → Z ∈ Vs μ := fun hZ => isTrans_mem_Vs hμ hZ hκμ
  have hd : ∀ {Z}, Z ∈ der j κ κ ↔ Z ⊆ κ ∧ κ ∈ app j Z := mem_der
  have hi : ∀ {ξ}, ξ ∈ κ → ξ ∈ Vs κ := fun hξ => ord_mem_Vs h.lim hξ
  refine ⟨h.isReg.isCard, h.omega_mem, der j κ κ, ⟨fun Z hZ => (hd.1 hZ).1, fun h0 => ?_,
    fun Z Z' hZ h1 h2 => ?_, fun Z hZ => ?_, fun γ f hγ hf => ?_⟩, fun ξ hξ h1 => ?_⟩
  · have h1 := (hd.1 h0).2
    rw [h.emb.map_empty h.isTrans_Vs h.trans] at h1
    exact notMem_empty _ h1
  · obtain ⟨h3, h4⟩ := hd.1 hZ
    exact hd.2 ⟨h2, (h.emb.subset_iff h.isTrans_Vs h.trans (hs h3) (hs h2)).2 h1 _ h4⟩
  · have h1 : κ \ Z ⊆ κ := fun z hz => (mem_sdiff.1 hz).1
    refine ((h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ y, y ∈ c 0 → y ∈ c 1 ∨ y ∈ c 2)
      (by prove_d0) ![κ, Z, κ \ Z] (by simp [Fin.forall_fin_succ, hκμ, hs hZ, hs h1])).2
      (fun y hy => ?_) κ h.crit.2).imp (fun h2 => hd.2 ⟨hZ, h2⟩) fun h2 => hd.2 ⟨h1, h2⟩
    by_cases h2 : y ∈ Z
    · exact .inl h2
    · exact .inr (mem_sdiff.2 ⟨hy, h2⟩)
  · let X : V := sep κ fun s => ∀ ξ, ξ ∈ γ → s ∈ app f ξ
    have hX : X ⊆ κ := fun y hy => ((mem_sep).1 hy).1
    have hfμ : f ∈ Vs μ := isTrans_mem_Vs hμ (y := prod γ (power κ)) (fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 p hp)
      exact mem_prod.2 ⟨a, b, ha, mem_power.2 (hd.1 hb).1, rfl⟩)
      (prod_mem_Vs hμ (h.mem_of_mem (hi hγ)) (power_mem_Vs hμ hκμ))
    refine hd.2 ⟨hX, (h.emb.d0_iff h.isTrans_Vs h.trans
      (P := fun _ c => ∀ y, y ∈ c 0 → (∀ i, i ∈ c 1 → y ∈ app (c 2) i) → y ∈ c 3) (by prove_d0)
      ![κ, γ, f, X] (by simp [Fin.forall_fin_succ, hκμ, h.mem_of_mem (hi hγ), hfμ, hs hX])).2
      (fun y hy h2 => show y ∈ X from (mem_sep).2 ⟨hy, h2⟩) κ h.crit.2 fun i hi' => ?_⟩
    change i ∈ app j γ at hi'
    rw [h.crit.1 γ hγ] at hi'
    change κ ∈ app (app j f) i
    have h1 := (h.emb.map_app h.isTrans_Vs h.trans hfμ
      (h.mem_of_mem (hi (h.lim.1.trans hi' hγ)))).2
    rw [h.crit.1 i (h.lim.1.trans hi' hγ)] at h1
    rw [← h1]
    exact (hd.1 (hf.app_mem hi')).2
  · have hξμ := h.mem_of_mem (hi hξ)
    have h2 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ y, y ∈ c 0 → y = c 1)
      (by prove_d0) ![upair ξ ξ, ξ] (by simp [Fin.forall_fin_succ, hξμ, upair_mem_Vs hμ hξμ hξμ])).2
      (fun y (hy : y ∈ upair ξ ξ) => by rw [mem_upair, or_self] at hy; exact hy) κ (hd.1 h1).2
    change κ = app j ξ at h2
    rw [h.crit.1 ξ hξ] at h2
    exact mem_irrefl κ (h2 ▸ hξ)

/-- **The embedding in the proof of Theorem 3.10**, which the paper takes from Theorem 5.19 of its
companion notes. Let `δ` be a Woodin cardinal, `f : δ → δ`, `S ⊆ V_δ` and `α < δ`. There are a
cardinal `κ` with `α < κ < δ` that is closed under `f` and an embedding `j` with critical point `κ`,
such that `j(f)(κ) = f(κ)`, `j` is strong for `S`, and the strength `l` is a limit ordinal greater
than `κ` and `f(κ)`. Since `j` is defined on a set `V_μ` with `κ < μ`, the image of `f` stands for
the image of the restriction `f ∩ V_κ` of `f` to `κ`. -/
theorem _root_.SetModel.IsWoodin.exists_strongEmb_of_isFunc {δ f S α : V} (hδ : IsWoodin δ)
    (hf : IsFunc f δ δ) (hα : α ∈ δ) : ∃ A κ l μ N j, κ ∈ δ ∧ α ∈ κ ∧ StrongEmb A κ l μ N j ∧
      IsLim l ∧ κ ∈ l ∧ app f κ ∈ l ∧ IsFunc (f ∩ Vs κ) κ κ ∧
        (∀ ξ, ξ ∈ κ → app (f ∩ Vs κ) ξ = app f ξ) ∧ app (app j (f ∩ Vs κ)) κ = app f κ ∧
          app j (S ∩ Vs κ) ∩ Vs l = S ∩ Vs l := by
  have hδl : IsLim δ := hδ.1.1.1
  have hδO := hδl.1
  -- the set `A` codes `f` and `S`
  let o : V := succ ∅
  have ho : o ≠ ∅ := succ_ne_empty _
  let A : V := repl f (fun p => opair ∅ p) ∪ repl S fun p => opair o p
  have hA0 : ∀ x, x ∈ f ↔ opair ∅ x ∈ A := fun x => by
    rw [mem_union, mem_repl (by prove_def), mem_repl (by prove_def)]
    constructor
    · exact fun hx => .inl ⟨x, hx, rfl⟩
    · rintro (⟨y, hy, h1⟩ | ⟨y, -, h1⟩)
      · exact (opair_inj.1 h1).2 ▸ hy
      · exact (ho (opair_inj.1 h1).1.symm).elim
  have hA1 : ∀ x, x ∈ S ↔ opair o x ∈ A := fun x => by
    rw [mem_union, mem_repl (by prove_def), mem_repl (by prove_def)]
    constructor
    · exact fun hx => .inr ⟨x, hx, rfl⟩
    · rintro (⟨y, -, h1⟩ | ⟨y, hy, h1⟩)
      · exact (ho (opair_inj.1 h1).1).elim
      · exact (opair_inj.1 h1).2 ▸ hy
  obtain ⟨κ, hκδ, hακ, hκ⟩ := hδ.hasStrongEmb.2 A α hα
  have hκO := hδO.mem hκδ
  -- embeddings with a strength above a given ordinal
  have key : ∀ β, β ∈ δ → ∃ l μ N j, StrongEmb A κ l μ N j ∧ IsLim l ∧ κ ∈ l ∧ β ∈ l := by
    intro β hβ
    obtain ⟨l, hl, hll, hrl, -⟩ := hδ.1.smallCard.exists_isLim (hδO.union_mem hκδ hβ)
    obtain ⟨μ, N, j, h⟩ := hκ l hl
    exact ⟨l, μ, N, j, h, hll, hκO.mem_of_subset_of_mem hll.1
      (fun z hz => mem_union.2 (.inl hz)) hrl, (hδO.mem hβ).mem_of_subset_of_mem hll.1
        (fun z hz => mem_union.2 (.inr hz)) hrl⟩
  obtain ⟨l, μ, N, j, h, hl, hκl, hfl⟩ := key _ (hf.app_mem hκδ)
  have h0 : ∅ ∈ Vs κ := ord_mem_Vs h.lim (empty_mem_lim h.lim)
  have hcl : ∀ ξ, ξ ∈ κ → app f ξ ∈ κ := fun ξ hξ => by
    obtain ⟨l', μ', N', j', h', hl', hκl', hfl'⟩ := key _ (hf.app_mem (hδO.trans hξ hκδ))
    exact h'.app_mem_of_agree hf hκδ hδO hl' (h'.agree_section hl' hκl' h'.agree h0 hA0) hξ hκl'
      hfl'
  have h1 : ∀ ξ y, opair ξ y ∈ f ∩ Vs κ ↔ ξ ∈ κ ∧ y = app f ξ := fun ξ y => by
    rw [mem_inter]
    constructor
    · rintro ⟨h2, h3⟩
      have h4 := ((SetModel.isTrans_Vs hκO).of_opair_mem h3).1
      have hξδ := (opair_mem_prod.1 (hf.1 _ h2)).1
      rw [mem_Vs hκO, rk_ord (hδO.mem hξδ)] at h4
      exact ⟨h4, (hf.opair_mem_iff hξδ).1 h2⟩
    · rintro ⟨h2, rfl⟩
      exact ⟨hf.opair_app_mem (hδO.trans h2 hκδ), opair_mem_Vs h.lim (ord_mem_Vs h.lim h2)
        (ord_mem_Vs h.lim (hcl ξ h2))⟩
  have hf' : IsFunc (f ∩ Vs κ) κ κ := by
    refine ⟨fun p hp => ?_, fun ξ hξ => ⟨_, (h1 ξ _).2 ⟨hξ, rfl⟩, fun y hy => ((h1 ξ y).1 hy).2⟩⟩
    obtain ⟨ξ, y, -, -, rfl⟩ := mem_prod.1 (hf.1 p (mem_inter.1 hp).1)
    obtain ⟨h2, rfl⟩ := (h1 ξ y).1 hp
    exact opair_mem_prod.2 ⟨h2, hcl ξ h2⟩
  have hκμ : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem
  refine ⟨A, κ, l, μ, N, j, hκδ, hακ, h, hl, hκl, hfl, hf', fun ξ hξ =>
    (((h1 ξ _).1 (hf'.opair_app_mem hξ)).2), ?_, h.agree_section hl hκl h.agree
      (ord_mem_Vs h.lim (h.lim.2.2 _ (empty_mem_lim h.lim))) hA1⟩
  have h2 := h.agree_section hl hκl h.agree h0 hA0
  exact ((h.isFunc_app hκμ hκμ hf').opair_mem_iff h.crit.2).1 (mem_inter.1 (h2.symm ▸
    mem_inter.2 ⟨hf.opair_app_mem hκδ, opair_mem_Vs hl (ord_mem_Vs hl hκl)
      (ord_mem_Vs hl hfl)⟩)).1 |>.symm

/-! ### The function `f` in the proof of Theorem 3.10 -/

/-- The function `f : δ → δ` in the proof of Theorem 3.10, for a sequence `D` of predense sets
`D_ξ` (`ξ < δ`). The value `f(α) > α` is an inaccessible cardinal, hence a `ℶ`-fixed point. If
`D_ξ ∩ V_α` is not semi-proper, where `ξ < α` and `α` is a limit ordinal, then an element `b` of
`D_ξ ∩ V_{f(α)}` is compatible with the set of the counterexamples at `α`, and `V_{f(α)}` contains a
condition `d` that shows it. The paper has the further clause that `D_ξ ∩ V_{f(α)}` is predense in
`ℙ_{<f(α)}` for `ξ < f(α)`, which its proof does not use. -/
structure IsCaptureFun (o : Option V) (δ D f : V) : Prop where
  func : IsFunc f δ δ
  inacc : ∀ α, α ∈ δ → IsInacc (app f α)
  lt : ∀ α, α ∈ δ → α ∈ app f α
  size : ∀ α, α ∈ δ → ∀ γ, o = some γ → γ ∈ app f α
  capture : ∀ α, α ∈ δ → ∀ ξ, ξ ∈ α → BadAt o α (app D ξ ∩ Vs α) → ∃ b, b ∈ Vs (app f α) ∧
    b ∈ app D ξ ∧ ∃ d, d ∈ Vs (app f α) ∧ BelowBad o α (app D ξ ∩ Vs α) b d

/-- For a Woodin cardinal `δ` and predense sets `D_ξ` (`ξ < δ`) there is a function `f` as in the
proof of Theorem 3.10: the set of the counterexamples at `α` is stationary (`stat_badSet`), hence a
condition, and `δ` is a regular limit of inaccessible cardinals. -/
theorem exists_isCaptureFun {δ D : V} {o : Option V} (hδ : IsWoodin δ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ δ)
    (hD : ∀ ξ, ξ ∈ δ → PredenseIn o δ (app D ξ)) : ∃ f, IsCaptureFun o δ D f := by
  have hδl : IsLim δ := hδ.1.1.1
  have hδO := hδl.1
  obtain ⟨γ₀, hγ₀, hγ⟩ : ∃ γ₀, γ₀ ∈ δ ∧ ∀ γ, o = some γ → γ = γ₀ := by
    cases o with
    | none => exact ⟨∅, empty_mem_lim hδl, fun γ h => by cases h⟩
    | some γ => exact ⟨γ, (ho γ rfl).2.2, fun γ' h => (Option.some.inj h).symm⟩
  -- the elements `b` and `d` for one `α` and one `ξ < α`
  have h1 : ∀ α, α ∈ δ → ∀ ξ, ξ ∈ α → BadAt o α (app D ξ ∩ Vs α) → ∃ b, b ∈ Vs δ ∧
      b ∈ app D ξ ∧ ∃ d, d ∈ Vs δ ∧ BelowBad o α (app D ξ ∩ Vs α) b d := by
    rintro α hα ξ hξ ⟨hαl, hγα, hcon⟩
    obtain ⟨ha, haU⟩ := stat_badSet (fun z hz => (mem_inter.1 hz).2) hγα hcon
    have haδ : badSet o α (app D ξ ∩ Vs α) ∈ tow o δ := by
      refine mem_tow.2 ⟨isTrans_mem_Vs hδl (y := power (Vs (succ α))) (fun X hX =>
        subs_subset o _ X (mem_badSet.1 hX).1)
        (power_mem_Vs hδl (Vs_mem_Vs hδl (hδl.2.2 _ hα))), ha, fun X hX => ?_⟩
      rw [haU]; exact (mem_badSet.1 hX).1
    obtain ⟨hDt, hDp⟩ := hD ξ (hδO.trans hξ hα)
    obtain ⟨b, hb, d, hd, hda, hdb⟩ := hDp _ haδ fun γ hγ => by
      subst hγ; exact badSet_pr hαl (hγα _ rfl) haU
    obtain ⟨hdδ, hdS, hds⟩ := mem_tow.1 hd
    exact ⟨b, (mem_tow.1 (hDt b hb)).1, hb, d, hdδ, hdS, hds, hda, hdb⟩
  -- an inaccessible cardinal above their ranks for all `ξ < α`
  have h2 : ∀ α, α ∈ δ → ∃ η, η ∈ δ ∧ IsInacc η ∧ α ∈ η ∧ γ₀ ∈ η ∧ ∀ ξ, ξ ∈ α →
      BadAt o α (app D ξ ∩ Vs α) → ∃ b, b ∈ Vs η ∧ b ∈ app D ξ ∧
        ∃ d, d ∈ Vs η ∧ BelowBad o α (app D ξ ∩ Vs α) b d := by
    intro α hα
    obtain ⟨r, -, hr⟩ := exists_fn (R := fun ξ ρ => ρ ∈ δ ∧ (BadAt o α (app D ξ ∩ Vs α) →
      ∃ b, b ∈ Vs ρ ∧ b ∈ app D ξ ∧ ∃ d, d ∈ Vs ρ ∧ BelowBad o α (app D ξ ∩ Vs α) b d)) α
      fun ξ hξ => by
        by_cases hbad : BadAt o α (app D ξ ∩ Vs α)
        · obtain ⟨b, hb, hbD, d, hd, h3⟩ := h1 α hα ξ hξ hbad
          rw [mem_Vs hδO] at hb hd
          have hρ := hδl.2.2 _ (hδO.union_mem hb hd)
          have hρO := (hδO.mem hρ)
          refine ⟨_, hρ, fun _ => ⟨b, ?_, hbD, d, ?_, h3⟩⟩
          · exact (mem_Vs hρO).2 ((isOrd_rk b).mem_of_subset_of_mem hρO
              (fun z hz => mem_union.2 (.inl hz)) (mem_succ.2 (.inr rfl)))
          · exact (mem_Vs hρO).2 ((isOrd_rk d).mem_of_subset_of_mem hρO
              (fun z hz => mem_union.2 (.inr hz)) (mem_succ.2 (.inr rfl)))
        · exact ⟨∅, empty_mem_lim hδl, fun h => (hbad h).elim⟩
    obtain ⟨β, hβ, h3⟩ := hδ.1.smallCard.bounded ⟨α, hα, .refl _⟩ (F := app r) (by prove_def)
      fun ξ hξ => (hr ξ hξ).1
    obtain ⟨η, hη, hβη, h4⟩ := hδ.hasStrongEmb.2 ∅ _
      (hδO.union_mem hβ (hδO.union_mem hα hγ₀))
    obtain ⟨μ, N, j, h5⟩ := h4 ∅ (empty_mem_lim hδl)
    have hηO := hδO.mem hη
    have h6 : ∀ x, x ∈ δ → x ⊆ β ∪ (α ∪ γ₀) → x ∈ η := fun x hx h =>
      (hδO.mem hx).mem_of_subset_of_mem hηO h hβη
    have hβη' := h6 β hβ fun z hz => mem_union.2 (.inl hz)
    refine ⟨η, hη, h5.isMeasurable.isInacc, h6 α hα fun z hz =>
      mem_union.2 (.inr (mem_union.2 (.inl hz))), h6 γ₀ hγ₀ fun z hz =>
        mem_union.2 (.inr (mem_union.2 (.inr hz))), fun ξ hξ hbad => ?_⟩
    obtain ⟨b, hb, hbD, d, hd, h7⟩ := (hr ξ hξ).2 hbad
    have hsub := Vs_mono (hδO.mem (hr ξ hξ).1) hηO
      (hηO.1 _ (hηO.trans (h3 ξ hξ) hβη'))
    exact ⟨b, hsub b hb, hbD, d, hsub d hd, h7⟩
  obtain ⟨f, hf, h3⟩ := exists_fn (R := fun α η => η ∈ δ ∧ IsInacc η ∧ α ∈ η ∧ γ₀ ∈ η ∧
    ∀ ξ, ξ ∈ α → BadAt o α (app D ξ ∩ Vs α) → ∃ b, b ∈ Vs η ∧ b ∈ app D ξ ∧
      ∃ d, d ∈ Vs η ∧ BelowBad o α (app D ξ ∩ Vs α) b d) δ h2
  exact ⟨f, hf.isFunc fun α hα => (h3 α hα).1, fun α hα => (h3 α hα).2.1,
    fun α hα => (h3 α hα).2.2.1, fun α hα γ h => hγ γ h ▸ (h3 α hα).2.2.2.1,
    fun α hα => (h3 α hα).2.2.2.2⟩

/-- The clause of `IsCaptureFun` about the sets that are not semi-proper, for `α < κ`, as a
statement with bounded quantifiers. Here `S` is the set of the pairs `(ξ, d)` with `d ∈ D_ξ`, the
sequence `w` has the values `V_β`, and the bound `W` is `V_κ`. The formulas `φ` and `ψ` for `BadAt`
and `BelowBad` are evaluated in `V_{f(α)}`. -/
def CaptureBdd (φ : L.BoundedFormula Empty 3) (ψ : L.BoundedFormula Empty 5) {A : Type u}
    [L.Structure A] [IsZF A] (κ f S w W p : A) : Prop :=
  ∀ α, α ∈ κ → ∀ ξ, ξ ∈ α → ∀ η, η ∈ κ → η = app f α → ∀ U, U ∈ W → U = app w η → ∀ E, E ∈ U →
    (∀ x, x ∈ U → (x ∈ E ↔ x ∈ app w α ∧ opair ξ x ∈ S)) → RIn U φ ![α, E, p] →
      ∃ b, b ∈ U ∧ opair ξ b ∈ S ∧ ∃ d, d ∈ U ∧ RIn U ψ ![α, E, p, b, d]

theorem d0_captureBdd (φ : L.BoundedFormula Empty 3) (ψ : L.BoundedFormula Empty 5) :
    D0.{u} (n := 6) fun _ c => CaptureBdd φ ψ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have h3 : ∀ {n : ℕ} {f a b c : ∀ A : ZModel.{u}, (Fin n → A) → A}, Vr f → Vr a → Vr b → Vr c →
      D0 fun A v => RIn (f A v) φ ![a A v, b A v, c A v] := fun {n f a b c} hf ha hb hc =>
    (D0.rIn φ (t := ![a, b, c]) hf (by simp [Fin.forall_fin_succ, ha, hb, hc])).congr fun A v =>
      iff_of_eq (congrArg _ (funext (by simp [Fin.forall_fin_succ])))
  have h5 : ∀ {n : ℕ} {f a b c d e : ∀ A : ZModel.{u}, (Fin n → A) → A}, Vr f → Vr a → Vr b →
      Vr c → Vr d → Vr e → D0 fun A v => RIn (f A v) ψ ![a A v, b A v, c A v, d A v, e A v] :=
    fun {n f a b c d e} hf ha hb hc hd he =>
      (D0.rIn ψ (t := ![a, b, c, d, e]) hf
        (by simp [Fin.forall_fin_succ, ha, hb, hc, hd, he])).congr fun A v =>
          iff_of_eq (congrArg _ (funext (by simp [Fin.forall_fin_succ])))
  unfold CaptureBdd
  repeat' first
    | refine h3 ?_ ?_ ?_ ?_
    | refine h5 ?_ ?_ ?_ ?_ ?_ ?_
    | d0_step

/-- **The proof of Theorem 3.10** for predense sets `D_ξ` (`ξ < δ`), with `λ` above a given `α < δ`.

Let `f` be the function of `IsCaptureFun`, and let `j` be the embedding of
`IsWoodin.exists_strongEmb_of_isFunc` for `f` and the sequence `D`. So `j(f)(λ) = f(λ)`, the sets
`j(D_ξ ∩ V_λ)` and `D_ξ` have the same elements below the strength of `j`, and `V_{f(λ)} ∈ N`.
Suppose that `D_ξ ∩ V_λ` is not semi-proper. This is true in `V_{f(λ)}` (`exists_rIn_badAt`). The
clause about such sets in the definition of `f` is a statement with bounded quantifiers about the
restriction of `f` to `λ` (`CaptureBdd`), and `j` preserves it. Its instance at `λ` in `N` gives an
element `b ∈ V_{f(λ)}` of `j(D_ξ ∩ V_λ)` that is compatible in `V_{f(λ)}` with the set `a` of the
counterexamples at `λ`. By the agreement `b ∈ D_ξ`, and `a` and `b` are compatible in `V`. The
contradiction is `StrongEmb.exists_mem_sp`. -/
theorem exists_isMeasurable_semiProper_of_predense {δ α D : V} {o : Option V} (hδ : IsWoodin δ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ δ) (hα : α ∈ δ)
    (hD : ∀ ξ, ξ ∈ δ → PredenseIn o δ (app D ξ)) :
    ∃ l, l ∈ δ ∧ α ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ l → IsSemiProperFor o l (app D ξ ∩ Vs l) := by
  have hδl : IsLim δ := hδ.1.1.1
  have hδO := hδl.1
  obtain ⟨α', hα', hαα', hγα'⟩ : ∃ α', α' ∈ δ ∧ α ⊆ α' ∧ ∀ γ, o = some γ → γ ⊆ α' := by
    cases o with
    | none => exact ⟨α, hα, Subset.refl _, fun γ h => by cases h⟩
    | some γ => exact ⟨α ∪ γ, hδO.union_mem hα (ho γ rfl).2.2, fun z hz => mem_union.2 (.inl hz),
        fun γ' h z hz => mem_union.2 (.inr (Option.some.inj h ▸ hz))⟩
  obtain ⟨f, hf⟩ := exists_isCaptureFun hδ ho hD
  -- the code of the sequence `D`
  let S : V := sep (prod δ (Vs δ)) fun p => psnd p ∈ app D (pfst p)
  have hS : ∀ ξ, ξ ∈ δ → ∀ x, x ∈ app D ξ ↔ opair ξ x ∈ S := fun ξ hξ x => by
    rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
    exact ⟨fun hx => ⟨⟨hξ, (mem_tow.1 ((hD ξ hξ).1 x hx)).1⟩, hx⟩, fun hx => hx.2⟩
  obtain ⟨A, κ, l, μ, N, j, hκδ, hακ', h, hl, hκl, hfl, hf', hfκ, hjf, hjS⟩ :=
    hδ.exists_strongEmb_of_isFunc (S := S) hf.func hα'
  have := h.isZT
  have hκL := h.lim
  have hκO := hκL.1
  have hlO := hl.1
  have hsub : ∀ {β}, IsOrd β → β ⊆ α' → β ∈ κ := fun hβ h => hβ.mem_of_subset_of_mem hκO h hακ'
  have hγκ : ∀ γ, o = some γ → γ ∈ κ := fun γ h => hsub (ho γ h).1.1 (hγα' γ h)
  refine ⟨κ, hκδ, hsub (hδO.mem hα) hαα', h.isMeasurable, fun ξ hξ => ?_⟩
  by_contra hcon
  have hξδ := hδO.trans hξ hκδ
  -- the agreement of `j(D_ξ)` with `D_ξ`
  have hjD : app j (app D ξ ∩ Vs κ) ∩ Vs l = app D ξ ∩ Vs l :=
    h.agree_section hl hκl hjS (ord_mem_Vs hκL hξ) (hS ξ hξδ)
  obtain ⟨φ, hφ⟩ := exists_rIn_badAt o
  obtain ⟨ψ, hψ⟩ := exists_rIn_belowBad o
  have hp : o.getD ∅ ∈ Vs κ := by
    cases o with
    | none => exact ord_mem_Vs hκL (empty_mem_lim hκL)
    | some γ => exact ord_mem_Vs hκL (hγκ γ rfl)
  -- the property of `f` below `κ`
  have h1 : CaptureBdd φ ψ κ (f ∩ Vs κ) (S ∩ Vs κ) (lam κ Vs) (Vs κ) (o.getD ∅) := by
    rintro β hβ ζ hζ _ hηκ rfl _ - rfl E hE hEx hbad
    have hβδ := hδO.trans hβ hκδ
    rw [hfκ β hβ] at hηκ hE hEx hbad ⊢
    have hη := hf.inacc β hβδ
    have hβη := hf.lt β hβδ
    have hηO := hη.isLim.1
    have hoη : ∀ γ, o = some γ → γ ∈ Vs (app f β) := fun γ h =>
      ord_mem_Vs hη.isLim (hf.size β hβδ γ h)
    rw [app_lam hηκ] at hE hEx hbad ⊢
    rw [app_lam hβ] at hEx
    have hζδ := hδO.trans hζ hβδ
    have hsubκ := Vs_mono hηO hκO (hκO.1 _ hηκ)
    have hsubβ := Vs_mono (hκO.mem hβ) hηO (hηO.1 _ hβη)
    have hSκ : ∀ x, x ∈ Vs (app f β) → (opair ζ x ∈ S ∩ Vs κ ↔ x ∈ app D ζ) := fun x hx => by
      rw [mem_inter, ← hS ζ hζδ, and_iff_left (opair_mem_Vs hκL
        (ord_mem_Vs hκL (hκO.trans hζ hβ)) (hsubκ x hx))]
    obtain rfl : E = app D ζ ∩ Vs β := ext fun x => by
      rw [mem_inter, and_comm]
      constructor
      · intro hx
        have hx' := isTrans_Vs hηO _ hE x hx
        rwa [hEx x hx', hSκ x hx'] at hx
      · rintro ⟨h2, h3⟩
        exact (hEx x (hsubβ x h2)).2 ⟨h2, (hSκ x (hsubβ x h2)).2 h3⟩
    have hβV := ord_mem_Vs hη.isLim hβη
    rw [hφ _ hη hoη _ _ hβV hE] at hbad
    obtain ⟨b, hb, hbD, d, hd, h2⟩ := hf.capture β hβδ ζ hζ hbad
    exact ⟨b, hb, (hSκ b hb).2 hbD, d, hd,
      (hψ _ hη hoη _ _ _ _ (hκO.mem hβ) hβV hE hb hd).2 h2⟩
  -- the same property of `j(f)` in `N`
  have h2 : CaptureBdd φ ψ (app j κ) (app j (f ∩ Vs κ)) (app j (S ∩ Vs κ)) (app j (lam κ Vs))
      (app j (Vs κ)) (app j (o.getD ∅)) :=
    (h.emb.d0_iff h.isTrans_Vs h.trans (d0_captureBdd φ ψ)
      ![κ, f ∩ Vs κ, S ∩ Vs κ, lam κ Vs, Vs κ, o.getD ∅] (by
        have h3 : ∀ {X : V}, X ∩ Vs κ ∈ Vs μ := fun {X} =>
          h.mem_of_subset fun z hz => (mem_inter.1 hz).2
        simp [Fin.forall_fin_succ, ord_mem_Vs h.card.1.1 h.κ_mem, h3, h.lam_Vs_mem, h.Vsκ_mem,
          h.mem_of_mem hp])).2 h1
  rw [h.app_eq_self hp] at h2
  -- its instance at `κ < j(κ)`, where `j(f)(κ) = f(κ)`
  have hη := hf.inacc κ hκδ
  have hκη := hf.lt κ hκδ
  have hηl := hη.isLim
  have hoη : ∀ γ, o = some γ → γ ∈ Vs (app f κ) := fun γ h =>
    ord_mem_Vs hηl (hf.size κ hκδ γ h)
  have hsubl := Vs_mono hηl.1 hlO (hlO.1 _ hfl)
  have hsubκ := Vs_mono hκO hηl.1 (hηl.1.1 _ hκη)
  have hSl : ∀ x, x ∈ Vs (app f κ) → (opair ξ x ∈ app j (S ∩ Vs κ) ↔ x ∈ app D ξ) := fun x hx => by
    have h3 := opair_mem_Vs hl (ord_mem_Vs hl (hlO.trans hξ hκl)) (hsubl x hx)
    rw [hS ξ hξδ]
    exact ⟨fun h4 => (mem_inter.1 (hjS ▸ mem_inter.2 ⟨h4, h3⟩)).1, fun h4 =>
      (mem_inter.1 (hjS.symm ▸ mem_inter.2 ⟨h4, h3⟩)).1⟩
  have hκV := ord_mem_Vs hηl hκη
  have hEV : app D ξ ∩ Vs κ ∈ Vs (app f κ) :=
    isTrans_mem_Vs hηl (fun z hz => (mem_inter.1 hz).2) (Vs_mem_Vs hηl hκη)
  have hbad : BadAt o κ (app D ξ ∩ Vs κ) := ⟨hκL, hγκ, hcon⟩
  obtain ⟨hηj, hwη⟩ := h.app_app_Vs hlO hfl
  obtain ⟨b, hb, hbS, d, hd, h3⟩ := h2 κ h.crit.2 ξ hξ (app f κ) hηj hjf.symm (Vs (app f κ))
    (h.Vs_sub _ (Vs_mem_Vs hl hfl)) hwη.symm (app D ξ ∩ Vs κ) hEV (fun x hx => by
      rw [(h.app_app_Vs hlO hκl).2, hSl x hx, mem_inter, and_comm])
    ((hφ _ hη hoη _ _ hκV hEV).2 hbad)
  -- the element `b` belongs to `D_ξ`, and it is compatible with `a` in `V`
  have hbD := (hSl b hb).1 hbS
  obtain ⟨hdS, -, hda, hdb⟩ := (hψ _ hη hoη _ _ _ _ hκO hκV hEV hb hd).1 h3
  have hbl := hsubl b hb
  obtain ⟨-, haU⟩ := stat_badSet (fun z hz => (mem_inter.1 hz).2) hγκ hcon
  obtain ⟨X, hX, hX'⟩ := h.exists_mem_sp (fun z hz => (mem_inter.1 hz).2) hl hκl haU hbl
    (mem_inter.1 (hjD.symm ▸ mem_inter.2 ⟨hbD, hbl⟩)).1 (fun X hX => by
      obtain ⟨-, h1, h2, h3, -⟩ := mem_badSet.1 hX
      exact ⟨h1, h2, h3⟩) hdS hda hdb
  exact (mem_badSet.1 hX).2.2.2.2.2 hX'

/-- **The embedding argument of Theorem 3.10** (`thm:3.10`), for both kinds of towers. For a Woodin
cardinal `δ` and `α < δ` there is a measurable cardinal `λ` with `α < λ < δ`, such that `D_ξ ∩ V_λ`
is semi-proper for every `ξ < λ` for which `D_ξ` is predense. The bound `α < λ` is needed for Lemma
3.8, whose hypothesis asks for one `λ` such that `D_ξ ∩ V_λ` is semi-proper for all `ξ` less than a
given `γ`. The terms `D_ξ` that are not predense are replaced by the whole tower. -/
theorem exists_isMeasurable_semiProper {δ α D : V} {o : Option V} (hδ : IsWoodin δ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ δ) (hα : α ∈ δ) :
    ∃ l, l ∈ δ ∧ α ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ l → PredenseIn o δ (app D ξ) → IsSemiProperFor o l (app D ξ ∩ Vs l) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ ξ, ξ ∈ K ↔ ξ ∈ δ ∧ PredenseIn o δ (app D ξ) := by
    cases o with
    | none =>
      exact ⟨sep δ fun ξ => app D ξ ⊆ tow none δ ∧ ∀ a, a ∈ tow none δ → ∃ b, b ∈ app D ξ ∧
        ∃ d, d ∈ tow none δ ∧ Pr d a ∧ Pr d b, fun ξ => by
          rw [mem_sep (by prove_def)]; simp [PredenseIn]⟩
    | some γ =>
      exact ⟨sep δ fun ξ => app D ξ ⊆ tow (some γ) δ ∧ ∀ a, a ∈ tow (some γ) δ →
        Pr a (pkEq γ γ) → ∃ b, b ∈ app D ξ ∧ ∃ d, d ∈ tow (some γ) δ ∧ Pr d a ∧ Pr d b, fun ξ => by
          rw [mem_sep (by prove_def)]; simp [PredenseIn]⟩
  obtain ⟨D', -, h1⟩ := exists_fn (R := fun ξ y => (ξ ∈ K → y = app D ξ) ∧
    (ξ ∉ K → y = tow o δ)) δ fun ξ _ => by
      by_cases h : ξ ∈ K
      · exact ⟨_, fun _ => rfl, fun h' => (h' h).elim⟩
      · exact ⟨_, fun h' => (h h').elim, fun _ => rfl⟩
  obtain ⟨l, h2, h3, h4, h5⟩ := exists_isMeasurable_semiProper_of_predense hδ ho hα (D := D')
    fun ξ hξ => by
      by_cases h : ξ ∈ K
      · rw [(h1 ξ hξ).1 h]; exact ((hK ξ).1 h).2
      · rw [(h1 ξ hξ).2 h]
        exact ⟨Subset.refl _, fun a ha _ => ⟨a, ha, a, ha, .refl a, .refl a⟩⟩
  refine ⟨l, h2, h3, h4, fun ξ hξ h => ?_⟩
  have hξδ := hδ.1.1.1.1.trans hξ h2
  exact (h1 ξ hξδ).1 ((hK ξ).2 ⟨hξδ, h⟩) ▸ h5 ξ hξ

end ZFC

end Larson2012
