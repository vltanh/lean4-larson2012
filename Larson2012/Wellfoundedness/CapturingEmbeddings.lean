module

public import Larson2012.Wellfoundedness.SemiProper
public import SetModel.SetTheory.DerivedMeasures

/-!
# Embeddings that show that a set is semi-proper

Let `j : V_μ → N` be an elementary embedding with critical point `κ`, let `D ⊆ V_κ`, and let `g` be a
function on the finite sequences of elements of `V_{κ+1}` whose closed sets are elementary submodels.

* `SeqClosedIn Q g Y`: the set `Y` is closed under `g` at the finite sequences in `Q`.
* `StrongEmb.exists_hull`: a subset `S ∈ N` of `j(V_{κ+1})` has a hull `Y ∈ N` for the function `j(g)`.
  It is contained in every set that contains `S` and is closed under `j(g)`, also outside `N`.
* `StrongEmb.mem_sp`: an elementary submodel `X` of `V_{κ+1}` of size less than `κ` belongs to `sp(D)`,
  if some `Y ∈ N` that is closed under `j(g)` shows that `j(X)` has the same property for `j(D)`.
* `badSet o κ D`: the elementary submodels of `V_{κ+1}` that are not in `sp(D)`. It is stationary if `D`
  is not semi-proper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The set `Y` is closed under `g` at the finite sequences of elements of `Y` that belong to `Q`. -/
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

/-- The set `Y` contains `S` and is closed under `g` at the elements of `Q`, and the sequence `s` shows
that it is contained in every set with these properties: the elements of `s(k)` are elements of `S` and
values of `g` at finite sequences of elements of the earlier sets `s(m)`. -/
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

/-- Some `Y ∈ B` contains `X`, is closed under `g` at the finite sequences in `Q`, has no other elements
in `U` than those of `X`, and captures an element of `D`. -/
def HasCapturing (Q g B w D X U : V) : Prop :=
  ∃ Y, Y ∈ B ∧ (∀ t, t ∈ Q → (∃ k, k ∈ w ∧ IsFunc t k Y) → ∃ y, y ∈ Y ∧ y = app g t) ∧
    (∀ x, x ∈ X → x ∈ Y) ∧ (∀ y, y ∈ Y → y ∈ U → y ∈ X) ∧ ∃ d, d ∈ D ∧ d ∈ Y ∧
      ∃ u, u ∈ d ∧ (∀ z, z ∈ u → z ∈ Y) ∧ ∀ z, z ∈ Y → (∃ v, v ∈ d ∧ z ∈ v) → z ∈ u

theorem d0_hasCapturing :
    D0.{u} (n := 7) fun _ c => HasCapturing (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold HasCapturing; prove_d0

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
  have h1 : (((⟨x, hx⟩ : setSub N) ∪ ⟨y, hy⟩ : setSub N) : V) = x ∪ y := (setEmb h.trans).map_union _ _
  exact h1 ▸ Subtype.property _

theorem _root_.SetModel.StrongEmb.app_mem {x : V} (hx : x ∈ Vs μ) : app j x ∈ N :=
  h.emb.func.app_mem hx

/-- **Hulls in `N`.** A subset `S ∈ N` of `j(W)` is contained in a set `Y ∈ N` that is closed under the
function `j(g)` at the finite sequences of `N`, and `Y` is contained in every set with these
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
`κ`, and let `Y ∈ N` be closed under `j(g)`, where the closed sets of `g` are elementary submodels of
`V_{κ+1}`. If `Y` contains `j(X)`, has the same elements in `V_κ` as `X`, and captures an element of
`j(D)`, then `X` belongs to `sp(D)`, by elementarity. -/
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
    (by simp [Fin.forall_fin_succ, hQ, hgμ, hB, hω, h.mem_of_subset hD, hXμ, h.mem_of_mem hU])).1 (by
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

end Embedding

end ZFC

end Larson2012
