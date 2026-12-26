module

public import Larson2012.Wellfoundedness.SemiProper
public import SetModel.SetTheory.DerivedMeasures

/-!
# Embeddings that show that a set is semi-proper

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
* `badSet o κ D`: the elementary submodels of `V_{κ+1}` that are not in `sp(D)`. It is stationary if
  `D` is not semi-proper.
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

/-- Let the set `A` code a sequence of sets `D_ξ`, and let `j` be strong for `A`. For `ξ < κ`, an
element of `D_ξ` belongs to `j(D_ξ ∩ V_κ)`, if its code belongs to `V_l`. -/
theorem _root_.SetModel.StrongEmb.mem_app_of_code {D ξ b : V}
    (hA : ∀ ξ d, opair ξ d ∈ A → d ∈ app D ξ) (hξ : ξ ∈ κ) (hb : opair ξ b ∈ A)
    (hbl : opair ξ b ∈ Vs l) : b ∈ app j (app D ξ ∩ Vs κ) := by
  have hξκ : ξ ∈ Vs κ := ord_mem_Vs h.lim hξ
  have h1 : opair ξ b ∈ app j (A ∩ Vs κ) := by
    have h3 := mem_inter.2 ⟨hb, hbl⟩
    rw [← h.agree] at h3
    exact (mem_inter.1 h3).1
  have h2 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ p, p ∈ c 0 → ∀ t, t ∈ p →
    ∀ b, b ∈ t → p = opair (c 1) b → b ∈ c 2) (by prove_d0) ![A ∩ Vs κ, ξ, app D ξ ∩ Vs κ]
    (by simp [Fin.forall_fin_succ, h.mem_of_mem hξκ,
      h.mem_of_subset fun z (hz : z ∈ A ∩ Vs κ) => (mem_inter.1 hz).2,
      h.mem_of_subset fun z (hz : z ∈ app D ξ ∩ Vs κ) => (mem_inter.1 hz).2])).2
    fun p hp t _ b _ hpb => by
      change p = opair ξ b at hpb
      subst hpb
      obtain ⟨h3, h4⟩ := mem_inter.1 hp
      exact mem_inter.2 ⟨hA ξ b h3, ((SetModel.isTrans_Vs h.lim.1).of_opair_mem h4).2⟩
  refine h2 _ h1 (upair ξ b) (by simp [opair]) b (by simp) ?_
  change _ = opair (app j ξ) b
  rw [h.app_eq_self hξκ]

theorem _root_.SetModel.StrongEmb.isFunc_app {g x y : V} (hx : x ∈ Vs μ) (hy : y ∈ Vs μ)
    (hg : IsFunc g x y) : IsFunc (app j g) (app j x) (app j y) :=
  (h.emb.d0_iff h.isTrans_Vs h.trans d0_isFunc ![g, x, y] (by simp [Fin.forall_fin_succ, hx, hy,
      isTrans_mem_Vs h.card.1.1 hg.1 (prod_mem_Vs h.card.1.1 hx hy)])).2 hg

/-- **The hull argument in the proof of Theorem 3.10.** Let `a` be a set of elementary submodels of
`V_{κ+1}` of size less than `κ` that contain `D ⊆ V_κ`, and let the stationary set `a` be compatible
with an element `b` of `j(D)`. If the strength of `j` is above the ranks of `V_{κ+1}` and `b`, then
some element of `a` belongs to `sp(D)`. -/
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

/-- **The embedding argument of Theorem 3.10**, for both kinds of towers. For a Woodin cardinal `δ`
and `α < δ` there is a measurable cardinal `λ` with `α < λ < δ`, such that `D_ξ ∩ V_λ` is
semi-proper for every `ξ < λ` for which `D_ξ` is predense.

The paper takes `λ` closed under a function `f : δ → δ`, where `f(λ)` bounds the rank of an element
of `D_ξ` that is compatible with the stationary set of the counterexamples at `λ`, and an embedding
`j` with `V_{j(f)(λ)+ω} ⊆ N`. The embeddings of `StrongEmb` have the critical point `λ` for every
strength `l < δ`, so that `l` is taken above this rank, and `f` is not needed. -/
theorem exists_isMeasurable_semiProper {δ α D : V} {o : Option V} (hδ : IsWoodin δ)
    (ho : ∀ γ, o = some γ → IsCard γ ∧ omega ⊆ γ ∧ γ ∈ δ) (hα : α ∈ δ) :
    ∃ l, l ∈ δ ∧ α ∈ l ∧ IsMeasurable l ∧
      ∀ ξ, ξ ∈ l → PredenseIn o δ (app D ξ) → IsSemiProperFor o l (app D ξ ∩ Vs l) := by
  have hδl : IsLim δ := hδ.1.1.1
  have hδO := hδl.1
  -- the code of the sequence `D`
  let A : V := sep (Vs δ) fun p => ∃ ξ d, p = opair ξ d ∧ d ∈ app D ξ
  have hA : ∀ p, p ∈ A ↔ p ∈ Vs δ ∧ ∃ ξ d, p = opair ξ d ∧ d ∈ app D ξ := fun p => mem_sep
  obtain ⟨α', hα', hαα', hγα'⟩ : ∃ α', α' ∈ δ ∧ α ⊆ α' ∧ ∀ γ, o = some γ → γ ⊆ α' := by
    cases o with
    | none => exact ⟨α, hα, Subset.refl _, fun γ h => by cases h⟩
    | some γ => exact ⟨α ∪ γ, hδO.union_mem hα (ho γ rfl).2.2, fun z hz => mem_union.2 (.inl hz),
        fun γ' h z hz => mem_union.2 (.inr (Option.some.inj h ▸ hz))⟩
  obtain ⟨κ, hκδ, hακ', hκ⟩ := hδ.hasStrongEmb.2 A α' hα'
  have hκO := hδO.mem hκδ
  have hsub : ∀ {β}, IsOrd β → β ⊆ α' → β ∈ κ := fun hβ h => hβ.mem_of_subset_of_mem hκO h hακ'
  obtain ⟨μ₀, N₀, j₀, h₀⟩ := hκ ∅ (empty_mem_lim hδl)
  refine ⟨κ, hκδ, hsub (hδO.mem hα) hαα', h₀.isMeasurable, fun ξ hξ hP => ?_⟩
  by_contra hcon
  have hγκ : ∀ γ, o = some γ → γ ∈ κ := fun γ h => hsub (ho γ h).1.1 (hγα' γ h)
  -- the condition `a` and an element `b` of `D_ξ` that is compatible with it
  let W := Vs (succ κ)
  let a := badSet o κ (app D ξ ∩ Vs κ)
  have hD : app D ξ ∩ Vs κ ⊆ Vs κ := fun z hz => (mem_inter.1 hz).2
  obtain ⟨ha, haU⟩ := stat_badSet hD hγκ hcon
  have hκW : Vs κ ⊆ W := Vs_mono hκO hκO.succ fun z hz => mem_succ.2 (.inl hz)
  have haδ : a ∈ tow o δ := by
    refine mem_tow.2 ⟨isTrans_mem_Vs hδl (y := power W) (fun X hX => ?_)
      (power_mem_Vs hδl (Vs_mem_Vs hδl (hδl.2.2 _ hκδ))), ha, fun X hX => ?_⟩
    · exact subs_subset o _ X (mem_badSet.1 hX).1
    · rw [haU]; exact (mem_badSet.1 hX).1
  obtain ⟨b, hb, d, hd, hda, hdb⟩ := hP.2 a haδ fun γ hγ => by
    subst hγ
    exact badSet_pr h₀.lim (hγκ _ rfl) haU
  -- the embedding is strong enough for `a` and `b`
  have hbδ : b ∈ Vs δ := (mem_tow.1 (hP.1 b hb)).1
  obtain ⟨l, hl, hll, hrl, -⟩ := hδ.1.smallCard.exists_isLim (hδO.union_mem hκδ
    ((mem_Vs hδO).1 hbδ))
  have hlO := hll.1
  have hκl : κ ∈ l := hκO.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) hrl
  have hbl : b ∈ Vs l := (mem_Vs hlO).2 ((isOrd_rk b).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inr hz)) hrl)
  obtain ⟨μ, N, j, h⟩ := hκ l hl
  have hbl' := opair_mem_Vs hll (ord_mem_Vs hll (hlO.trans hξ hκl)) hbl
  have hbj : b ∈ app j (app D ξ ∩ Vs κ) := h.mem_app_of_code (fun ξ d h' => by
    obtain ⟨-, ξ', d', h5, h6⟩ := (hA _).1 h'
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    exact h6) hξ ((hA _).2 ⟨Vs_mono hlO hδO (hδO.1 _ hl) _ hbl', ξ, b, rfl, hb⟩) hbl'
  obtain ⟨X, hX, hX'⟩ := h.exists_mem_sp hD hll hκl haU hbl hbj (fun X hX => by
    obtain ⟨-, h1, h2, h3, -⟩ := mem_badSet.1 hX
    exact ⟨h1, h2, h3⟩) (mem_tow.1 hd).2.1 hda hdb
  exact (mem_badSet.1 hX).2.2.2.2.2 hX'

end ZFC

end Larson2012
