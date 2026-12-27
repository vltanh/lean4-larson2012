module

public import Larson2012.Basic.SetTheory.PairedSequences
public import Larson2012.Basic.HomogeneousSets.Bridges
public import SetModel.Determinacy.HomogeneousUB

/-!
# Complements of weakly homogeneously Suslin sets

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.

The theorem is that of Martin and Steel, and the proof follows Neeman's Section 5.

* `exists_homSys_compl_of_measures`: let `σ` be a sequence of `κ`-complete ultrafilters on a set `W`
  of finite sequences, for `κ > δ` and a Woodin cardinal `δ`, and let `T` be a tree with
  `p[T] ⊆ A` such that for every `x ∈ A` a sequence of these ultrafilters is countably complete and
  contains the sections of `T` along `x`. Then the complement of `A` is the projection of a tree
  with a homogeneity system for any `κ' < δ`.
* `IsWHomSuslin.exists_measures`: a weakly homogeneously Suslin set has such ultrafilters.
* `IsWHomSuslin.isHomSuslinLt_compl`: if `A` is `δ⁺`-weakly homogeneously Suslin, then its
  complement is `<δ`-homogeneously Suslin.

The construction of the homogeneous tree is `SetModel.exists_homSys`. The first theorem is
`SetModel.exists_homSys_of_measures` for ultrafilters on an arbitrary set `W` that is closed under
restrictions, in place of `V_κ`: the set `Z` of Definition 8.6 can have any size.

An enumeration `D` of triples `(j, (m, n))` gives the node of a finite sequence `s` of length
`k + 1` its predecessor `j`, its measure `σ m` and its length `n`, for `D k = (j, (m, n))`:

* `NodeOk`: the measure `σ m` contains the section of the tree at `s ↾ n`;
* `NodeLk`: moreover the node `j` has this property, its length is the predecessor of `n`, and `σ m`
  projects to its measure.

The nodes without the first property receive a principal measure, and the predecessor of the nodes
without the second property is the root.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

section Defs

variable (W T σ D s : V)

/-- The section of the tree at the node. -/
noncomputable def nodeS : V := sep W fun t => opair (rst s (ndN D s)) t ∈ T

end Defs

@[defn] protected theorem DT.nodeS {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => nodeS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold Larson2012.nodeS; prove_def

/-- The measure of the node contains its section. -/
def NodeOk (W T σ D s : V) : Prop := dom s ≠ ∅ ∧ ndN D s ⊆ dom s ∧ ndN D s ∈ (omega : V) ∧
  ndM D s ∈ (omega : V) ∧ nodeS W T D s ∈ app σ (ndM D s)

@[defn] protected theorem DP.nodeOk {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NodeOk (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold Larson2012.NodeOk; prove_def

/-- The measure of the node projects to the measure of its predecessor. -/
def NodeLk (W T σ D s : V) : Prop := NodeOk W T σ D s ∧ ndJ D s ∈ dom s ∧ ndJ D s ≠ ∅ ∧
  NodeOk W T σ D (rst s (ndJ D s)) ∧ ndN D s = succ (ndN D (rst s (ndJ D s))) ∧
    ∀ X, X ∈ app σ (ndM D (rst s (ndJ D s))) →
      sep W (fun t => rst t (ndN D (rst s (ndJ D s))) ∈ X) ∈ app σ (ndM D s)

@[defn] protected theorem DP.nodeLk {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NodeLk (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold Larson2012.NodeLk; prove_def

section Defs

variable (W T σ D : V)

open Classical in
/-- The measure of the node, or the principal measure at `∅`. -/
noncomputable def nodeU (s : V) : V :=
  if NodeOk W T σ D s then app σ (ndM D s) else sep (power W) fun X => ∅ ∈ X

open Classical in
/-- The predecessor of the node, or the root. -/
noncomputable def nodeL (s : V) : V := if NodeLk W T σ D s then ndJ D s else ∅

@[defn] protected theorem DT.nodeU {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nodeU (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold Larson2012.nodeU
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

@[defn] protected theorem DT.nodeL {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nodeL (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold Larson2012.nodeL
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

/-- The projections between the nodes. -/
noncomputable def nodeG : V :=
  sep (prod (FinSeq omega) (prod W W)) fun p =>
    NodeLk W T σ D (pfst p) →
      pfst (psnd p) ∈ nodeS W T D (pfst p) ∧
        psnd (psnd p) = rst (pfst (psnd p)) (ndN D (rst (pfst p) (ndJ D (pfst p))))

theorem mem_nodeG {s f g : V} :
    opair s (opair f g) ∈ nodeG W T σ D ↔ (s ∈ FinSeq (omega : V) ∧ f ∈ W ∧ g ∈ W) ∧
    (NodeLk W T σ D s → f ∈ nodeS W T D s ∧ g = rst f (ndN D (rst s (ndJ D s)))) := by
  rw [nodeG, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair,
    psnd_opair]

end Defs

variable {κ W T σ D s x A Y₀ : V}

theorem nodeL_of (h : NodeLk W T σ D s) : nodeL W T σ D s = ndJ D s := by
  classical exact ite_eq_left h

theorem nodeL_of_not (h : ¬ NodeLk W T σ D s) : nodeL W T σ D s = ∅ := by
  classical exact ite_eq_right h

theorem nodeU_of (h : NodeOk W T σ D s) : nodeU W T σ D s = app σ (ndM D s) := by
  classical exact ite_eq_left h

theorem nodeU_of_not (h : ¬ NodeOk W T σ D s) : nodeU W T σ D s = sep (power W) fun X => ∅ ∈ X := by
  classical exact ite_eq_right h

theorem isCM_nodeU (h0W : ∅ ∈ W) (hσ : IsFunc σ omega (cms κ W)) (s : V) :
    IsCM κ W (nodeU W T σ D s) := by
  by_cases h : NodeOk W T σ D s
  · rw [nodeU_of h]; exact mem_cms.1 (hσ.app_mem h.2.2.2.1)
  · rw [nodeU_of_not h]; exact isCM_pr h0W

theorem nodeL_mem (hs : s ∈ FinSeq (omega : V)) (hs0 : dom s ≠ ∅) : nodeL W T σ D s ∈ dom s := by
  by_cases h : NodeLk W T σ D s
  · rw [nodeL_of h]; exact h.2.1
  · rw [nodeL_of_not h]
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    rw [hs.dom_eq] at hs0 ⊢
    exact (isOrd_empty.mem_or_subset (isOrd_of_mem_omega hk)).resolve_right fun h =>
      hs0 (eq_empty_iff.2 fun z hz => notMem_empty z (h z hz))

/-- The measure of a node projects to the measure of its predecessor. -/
theorem exists_nodeG (hκ : IsLim κ) (hω : omega ∈ κ) (h0W : ∅ ∈ W)
    (hW : ∀ f k, f ∈ W → k ∈ (omega : V) → rst f k ∈ W) (hσ : IsFunc σ omega (cms κ W))
    (hs : s ∈ FinSeq (omega : V)) {X : V} (hX : X ∈ nodeU W T σ D (rst s (nodeL W T σ D s))) :
    ∃ Y, Y ∈ nodeU W T σ D s ∧ ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ nodeG W T σ D := by
  have h0 : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  have hU := isCM_nodeU (T := T) (D := D) h0W hσ s
  have hXs := (isCM_nodeU (T := T) (D := D) h0W hσ _).sub X hX
  by_cases h : NodeLk W T σ D s
  · rw [nodeL_of h, nodeU_of h.2.2.2.1] at hX
    have h1 := h.2.2.2.2.2 X hX
    rw [← nodeU_of h.1] at h1
    have h2 : nodeS W T D s ∈ nodeU W T σ D s := by rw [nodeU_of h.1]; exact h.1.2.2.2.2
    refine ⟨_, hU.inter_mem hκ hω h1 h2, fun f hf => ?_⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hf
    obtain ⟨hfκ, h3⟩ := (mem_sep).1 h3
    exact ⟨_, h3, (mem_nodeG W T σ D).2 ⟨⟨hs, hfκ, hW _ _ hfκ h.2.2.2.1.2.2.1⟩,
      fun _ => ⟨h4, rfl⟩⟩⟩
  · obtain ⟨g, hg⟩ := (isCM_nodeU (T := T) (D := D) h0W hσ _).exists_mem h0 hX
    exact ⟨W, hU.self_mem h0,
      fun f hf => ⟨g, hg, (mem_nodeG W T σ D).2 ⟨⟨hs, hf, hXs g hg⟩, fun h' => (h h').elim⟩⟩⟩

end ZF

section ZFC

variable [IsZFC V] {κ W T σ D s x A Y₀ : V}

/-- **The nodes of a real in `A` contain a branch**, and no sequence of functions decreases along it
almost everywhere. -/
theorem not_decreasing_of_measures (hκ : IsLim κ) (hω : omega ∈ κ)
    (hσ : IsFunc σ omega (cms κ W))
    (hD : ∀ v : V, v ∈ prod (omega : V) (prod omega omega) →
    ∀ N, N ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ N ⊆ k ∧ app D k = v)
    (hx : IsFunc x omega omega) {e y : V} (he : IsFunc e omega omega)
    (hcc : CC (lam omega fun n => app σ (app e n)))
    (hZ : ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T)
    (h : ∀ i, i ∈ (omega : V) → NodeLk W T σ D (rst x (succ i)) →
    ∃ X, X ∈ nodeU W T σ D (rst x (succ i)) ∧
    ∀ f, f ∈ X → ∃ g, opair (rst x (succ i)) (opair f g) ∈ nodeG W T σ D ∧
    app (app y (succ i)) f ∈ app (app y (ndJ D (rst x (succ i)))) g) : False := by
  have h0κ : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  have hcm : ∀ n, n ∈ (omega : V) → IsCM κ W (app σ (app e n)) :=
    fun n hn => mem_cms.1 (hσ.app_mem (he.app_mem hn))
  have hap : ∀ n, n ∈ (omega : V) → app (lam omega fun n => app σ (app e n)) n = app σ (app e n) :=
    fun n hn => app_lam hn
  obtain ⟨N, hN, hproj⟩ :=
    hcc.exists_projects (Y := W) hκ hω fun n hn => by rw [hap n hn]; exact hcm n hn
  -- the branch
  obtain ⟨P, hP, -, hP'⟩ :=
    exists_dc (S := omega) (s₀ := ∅)
      (R := fun n i i' => app D i' = opair (succ i) (opair (app e (succ n)) (succ n)) ∧ i ∈ i' ∧
        succ n ⊆ i') (by prove_def) empty_mem_omega fun n hn i hi => by
    have hi' := succ_mem_omega hi
    have hn' := succ_mem_omega hn
    obtain ⟨k, hk, h1, h2⟩ :=
      hD (opair (succ i) (opair (app e (succ n)) (succ n)))
        (opair_mem_prod.2 ⟨hi', opair_mem_prod.2 ⟨he.app_mem hn', hn'⟩⟩) (succ i ∪ succ n)
        (isOrd_omega.union_mem hi' hn')
    exact ⟨k, hk, h2, h1 i (mem_union.2 (.inl (mem_succ.2 (.inr rfl)))),
      fun z hz => h1 z (mem_union.2 (.inr hz))⟩
  -- the nodes of the branch
  have hsec : ∀ n, n ∈ (omega : V) → sep W (fun t => opair (rst x n) t ∈ T) ∈
      app σ (app e n) := fun n hn => by
    obtain ⟨Z, h1, h2⟩ := hZ n hn
    exact (hcm n hn).up _ _ h1 (fun t ht => (mem_sep).2 ⟨(hcm n hn).sub Z h1 t ht, h2 t ht⟩)
      fun t ht => ((mem_sep).1 ht).1
  have hnd : ∀ n, n ∈ (omega : V) → dom (rst x (succ (app P (succ n)))) = succ (app P (succ n)) ∧
      ndJ D (rst x (succ (app P (succ n)))) = succ (app P n) ∧
        ndM D (rst x (succ (app P (succ n)))) = app e (succ n) ∧
          ndN D (rst x (succ (app P (succ n)))) = succ n := fun n hn =>
    nd_rst hx (hP.app_mem (succ_mem_omega hn)) (hP' n hn).1
  have hok : ∀ n, n ∈ (omega : V) → NodeOk W T σ D (rst x (succ (app P (succ n)))) := fun n hn => by
    obtain ⟨h1, -, h2, h3⟩ := hnd n hn
    have h4 : succ n ⊆ succ (app P (succ n)) := fun z hz => mem_succ.2 (.inl ((hP' n hn).2.2 z hz))
    refine ⟨by rw [h1]; exact succ_ne_empty _, by rw [h1, h3]; exact h4, by
        rw [h3]; exact succ_mem_omega hn, by rw [h2]; exact he.app_mem (succ_mem_omega hn), ?_⟩
    rw [nodeS, h2, h3, rst_rst h4]
    exact hsec _ (succ_mem_omega hn)
  have hpre : ∀ n, n ∈ (omega : V) →
      rst (rst x (succ (app P (succ (succ n))))) (succ (app P (succ n))) =
        rst x (succ (app P (succ n))) := fun n hn => by
    refine rst_rst ?_
    have h1 := (hP' _ (succ_mem_omega hn)).2.1
    have h2 := hP.app_mem (succ_mem_omega (succ_mem_omega hn))
    intro z hz
    refine mem_succ.2 (.inl ?_)
    rcases mem_succ.1 hz with hz | rfl
    · exact (isOrd_of_mem_omega h2).trans hz h1
    · exact h1
  have hlk : ∀ n, n ∈ (omega : V) → N ⊆ succ n →
      NodeLk W T σ D (rst x (succ (app P (succ (succ n))))) := fun n hn hNn => by
    have hn' := succ_mem_omega hn
    obtain ⟨h1, h2, h3, h4⟩ := hnd _ hn'
    obtain ⟨-, -, h6, h7⟩ := hnd n hn
    have h8 := hproj _ hn' hNn
    rw [hap _ hn', hap _ (succ_mem_omega hn')] at h8
    refine ⟨hok _ hn', by
        rw [h1, h2]
        exact succ_mem_succ_of_mem (isOrd_of_mem_omega (hP.app_mem (succ_mem_omega hn')))
          (hP' _ hn').2.1, by rw [h2]; exact succ_ne_empty _, ?_, ?_, ?_⟩
    · rw [h2, hpre n hn]; exact hok n hn
    · rw [h2, hpre n hn, h4, h7]
    · rw [h2, hpre n hn, h3, h6, h7]; exact h8
  -- sets on which the functions decrease
  obtain ⟨B, -, hB⟩ :=
    exists_fn (R := fun m X =>
      X ∈ app σ (app e m) ∧
        ∀ n, n ∈ (omega : V) → m = succ (succ n) → N ⊆ succ n →
          ∀ f, f ∈ X → ∃ g,
            opair (rst x (succ (app P (succ (succ n))))) (opair f g) ∈ nodeG W T σ D ∧
              app (app y (succ (app P (succ (succ n))))) f ∈ app (app y (succ (app P (succ n)))) g)
        (omega : V) fun m hm => by
    by_cases h1 : ∃ n, n ∈ (omega : V) ∧ m = succ (succ n) ∧ N ⊆ succ n
    · obtain ⟨n, hn, rfl, h1⟩ := h1
      have hn' := succ_mem_omega hn
      obtain ⟨X, hX, h2⟩ := h _ (hP.app_mem (succ_mem_omega hn')) (hlk n hn h1)
      rw [nodeU_of (hok _ hn'), (hnd _ hn').2.2.1] at hX
      refine ⟨X, hX, fun n' _ e _ f hf => ?_⟩
      obtain rfl := succ_inj (succ_inj e)
      have h3 := h2 f hf
      rwa [(hnd _ hn').2.1] at h3
    · exact ⟨W, (hcm m hm).self_mem h0κ, fun n hn e h2 => (h1 ⟨n, hn, e, h2⟩).elim⟩
  obtain ⟨t, -, m, hm, h1⟩ := hcc B fun n hn => by rw [hap n hn]; exact (hB n hn).1
  refine not_descending_from (F := fun n => app (app y (succ (app P (succ n)))) (rst t (succ n)))
    (by prove_def) (isOrd_omega.union_mem hN hm) fun n hn hmn => ?_
  have hn' := succ_mem_omega hn
  have hNn : N ⊆ succ n := fun z hz => mem_succ.2 (.inl (hmn z (mem_union.2 (.inl hz))))
  have hmn' : m ⊆ succ (succ n) :=
    fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl (hmn z (mem_union.2 (.inr hz))))))
  obtain ⟨g, h2, h3⟩ :=
    (hB _ (succ_mem_omega hn')).2 n hn rfl hNn _ (h1 _ (succ_mem_omega hn') hmn')
  have h4 := (((mem_nodeG W T σ D).1 h2).2 (hlk n hn hNn)).2
  rw [(hnd _ hn').2.1, hpre n hn, (hnd n hn).2.2.2, rst_rst fun z hz => mem_succ.2 (.inl hz)] at h4
  rwa [h4] at h3

/-- **The complement of a set with such measures is homogeneously Suslin.** -/
theorem exists_homSys_compl_of_measures {δ' κ' : V} (hδ' : HasStrongEmb δ') (hδκ : δ' ∈ κ)
    (hκ : IsLim κ) (hω : omega ∈ κ) (h0W : ∅ ∈ W)
    (hW : ∀ f k, f ∈ W → k ∈ (omega : V) → rst f k ∈ W)
    (hκ' : IsOrd κ') (hωκ' : omega ∈ κ') (hκδ : κ' ∈ δ') (hT : IsTreeOn T Y₀)
    (hTA : proj T Y₀ ⊆ A) (hσ : IsFunc σ omega (cms κ W))
    (hA : ∀ x, x ∈ A → ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧
    ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) :
    ∃ Y T' μ, IsHomSys κ' (FinSeq Y) omega Y T' μ ∧ projM T' omega Y = Rl V \ A := by
  have h0κ : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  obtain ⟨D, -, hD⟩ :=
    exists_enum_inf ((prod_leC (.refl (omega : V)) omega_prod_leC).trans omega_prod_leC)
  obtain ⟨ν, hν⟩ : ∃ ν : V, ∀ s, s ∈ FinSeq (omega : V) → app ν s = nodeU W T σ D s :=
    ⟨lam (FinSeq omega) (nodeU W T σ D), fun s hs => app_lam hs⟩
  obtain ⟨l, hl⟩ : ∃ l : V, ∀ s, s ∈ FinSeq (omega : V) → app l s = nodeL W T σ D s :=
    ⟨lam (FinSeq omega) (nodeL W T σ D), fun s hs => app_lam hs⟩
  have hfs : ∀ {x k : V}, IsFunc x omega omega → k ∈ (omega : V) → rst x k ∈ FinSeq (omega : V) :=
    fun hx hk => mem_FinSeq_of_isFunc hk (hx.rst (mem_omega_subset hk))
  have hprj : ∀ s, s ∈ FinSeq (omega : V) → dom s ≠ ∅ →
      PrjM (app ν s) (app ν (rst s (app l s))) (nodeG W T σ D) s := fun s hs hs0 X hX => by
    rw [hl s hs, hν _ (rst_mem_FinSeq hs (mem_succ.2 (.inl (nodeL_mem hs hs0)))).1] at hX
    rw [hν s hs]
    obtain ⟨Y, hY, h1⟩ := exists_nodeG hκ hω h0W hW hσ hs hX
    exact ⟨Y, hY, fun f hf => (h1 f hf).imp fun g hg => ⟨hg.1, gmW_iff.2 hg.2⟩⟩
  -- the reals outside `A` have rank functions
  have hrk : ∀ x, IsFunc x omega omega → x ∉ A → ∃ ρ, RkO (nodeG W T σ D) W l x ρ :=
      fun x hx hxA => by
    have hBn : ∀ n, n ∈ (omega : V) →
        app (lam omega fun n => sep W fun t => opair (rst x n) t ∈ T) n =
          sep W fun t => opair (rst x n) t ∈ T :=
      fun n hn => app_lam hn
    obtain ⟨r, -, -, hr⟩ :=
        exists_ranks (Y := W) (B := lam omega fun n => sep W fun t => opair (rst x n) t ∈ T)
          fun h =>
      hxA (hTA _ (mem_proj_of_thr hT hx
        (fun n hn t ht => by rw [hBn n hn] at ht; exact ((mem_sep).1 ht).2) h))
    obtain ⟨ρ, hρ⟩ : ∃ ρ : V,
        ∀ p, p ∈ (omega : V) →
          ∀ f, f ∈ W → app (app ρ p) f = rk (app (app r (ndN D (rst x p))) f) :=
      ⟨lam omega fun p => lam W fun f => rk (app (app r (ndN D (rst x p))) f),
        fun p hp f hf => by rw [app_lam hp, app_lam hf]⟩
    refine ⟨ρ, fun k hk f hf => by rw [hρ k hk f hf]; exact isOrd_rk _, fun k hk f g hfg hlk => ?_⟩
    have hk' := succ_mem_omega hk
    have hs := hfs hx hk'
    rw [hl _ hs] at hlk ⊢
    have h1 : NodeLk W T σ D (rst x (succ k)) := by_contra fun h1 => hlk (nodeL_of_not h1)
    obtain ⟨⟨-, hfκ, hgκ⟩, h2⟩ := (mem_nodeG W T σ D).1 hfg
    obtain ⟨hf, hg⟩ := h2 h1
    have hd : dom (rst x (succ k)) = succ k := (hx.rst (mem_omega_subset hk')).dom_eq
    have hj := h1.2.1
    rw [hd] at hj
    have hjω := mem_omega_subset hk' _ hj
    have hjk : rst (rst x (succ k)) (ndJ D (rst x (succ k))) = rst x (ndJ D (rst x (succ k))) :=
      rst_rst ((isOrd_of_mem_omega hk').1 _ hj)
    have hn := h1.2.2.2.2.1
    have hnω := h1.2.2.2.1.2.2.1
    rw [hjk] at hn hg hnω
    have hN := h1.1.2.1
    rw [hd] at hN
    have hf' := ((mem_sep).1 hf).2
    rw [rst_rst hN] at hf'
    rw [nodeL_of h1, hρ _ hk' f hfκ, hρ _ hjω g hgκ]
    generalize ndN D (rst x (ndJ D (rst x (succ k)))) = q at hn hg hnω ⊢
    rw [hn] at hf' ⊢
    have hq' := succ_mem_omega hnω
    obtain ⟨q', -, h3, h4⟩ := hT.exists_of_mem hf'
    have h5 : q' = succ q := h3.dom_eq.symm.trans (hx.rst (mem_omega_subset hq')).dom_eq
    rw [h5] at h4
    have hqs : q ⊆ succ q := fun z hz => mem_succ.2 (.inl hz)
    have h6 := hT.2 _ _ q hf' hnω
    rw [rst_rst hqs, ← hg] at h6
    exact rk_mem (hr q hnω g f (by rw [hBn q hnω]; exact (mem_sep).2 ⟨hgκ, h6⟩)
      (by rw [hBn _ hq']; exact (mem_sep).2 ⟨hfκ, hf'⟩) hgκ hfκ (hg ▸ (h4.rst hqs).isFn) h4.isFn
      (hg ▸ rst_subset))
  -- the reals in `A` have no decreasing functions
  have hno : ∀ x, IsFunc x omega omega → x ∈ A →
      ∀ y, (∀ i, i ∈ (omega : V) → NodeLk W T σ D (rst x (succ i)) →
        ∃ X, X ∈ nodeU W T σ D (rst x (succ i)) ∧
          ∀ f, f ∈ X → ∃ g, opair (rst x (succ i)) (opair f g) ∈ nodeG W T σ D ∧
            app (app y (succ i)) f ∈ app (app y (ndJ D (rst x (succ i)))) g) → False :=
            fun x hx hxA y h => by
    obtain ⟨e, he, hcc, hZ⟩ := hA x hxA
    exact not_decreasing_of_measures hκ hω hσ hD hx he hcc hZ h
  obtain ⟨Y, T', μ, hμ, h1⟩ :=
    exists_homSys (S := omega) (Γ := nodeG W T σ D) (Z := W) (ν := ν) (l := l) hδ' hκ' hωκ' hκδ
      (ord_mem_Vs hδ'.1.1.1 hδ'.1.2.1) (fun s hs hs0 => by rw [hl s hs]; exact nodeL_mem hs hs0)
      (fun s hs _ X hX F hF => by
      rw [hν s hs] at hX ⊢
      exact (isCM_nodeU h0W hσ s).exists_const (Vs_mem_Vs hκ hδκ) hX hF)
    hprj (fun s f g h => ((mem_nodeG W T σ D).1 h).1.2)
    (fun s hs X hX => by
      rw [hν s hs] at hX
      exact ⟨(isCM_nodeU h0W hσ s).exists_mem h0κ hX, (isCM_nodeU h0W hσ s).sub X hX⟩)
    ⟨∅, h0W, by
      rw [hν _ (empty_mem_FinSeq _), nodeU_of_not fun h => h.1 dom_empty]
      exact (mem_sep).2 ⟨mem_power.2 fun z
        hz => by rcases mem_upair.1 hz with rfl | rfl <;> exact h0W, by simp⟩⟩
        fun x hx y c hy hstp => hrk x hx fun hxA => hno x hx hxA y fun i hi h => by
      obtain ⟨X, hX, h2⟩ := hstp _ (succ_mem_omega hi) (succ_ne_empty i)
      have hs := hfs hx (succ_mem_omega hi)
      rw [hν _ hs] at hX
      rw [hl _ hs, nodeL_of h] at h2
      exact ⟨X, hX, h2⟩
  refine ⟨Y, T', μ, hμ, SetModel.ext fun x => ?_⟩
  rw [h1, mem_sdiff, mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨ρ, hρ⟩ hxA => hno x hx hxA ρ fun i hi h => ?_, hrk x hx⟩
  have hs := hfs hx (succ_mem_omega hi)
  have hU := isCM_nodeU (T := T) (D := D) h0W hσ
    (rst (rst x (succ i)) (nodeL W T σ D (rst x (succ i))))
  obtain ⟨X, hX, h2⟩ := exists_nodeG hκ hω h0W hW hσ hs (hU.self_mem h0κ)
  refine ⟨X, hX, fun f hf => ?_⟩
  obtain ⟨g, -, hg⟩ := h2 f hf
  have h3 := hρ.2 i hi f g hg (by rw [hl _ hs, nodeL_of h]; exact h.2.2.1)
  rw [hl _ hs, nodeL_of h] at h3
  exact ⟨g, hg, h3⟩

/-- The image of a complete ultrafilter `U` on `S` under an operation `F` from `S` to `W`. -/
theorem isCM_push {κ S W U : V} {F : V → V} (hU : IsCM κ S U) (hFW : ∀ u, u ∈ S → F u ∈ W)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    IsCM κ W (sep (power W) fun X => sep S (fun u => F u ∈ X) ∈ U) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ X, X ∈ sep (power W) (fun X => sep S (fun u => F u ∈ X) ∈ U) ↔
      X ⊆ W ∧ sep S (fun u => F u ∈ X) ∈ U := fun X => by rw [mem_sep, mem_power]
  refine ⟨fun X hX => ((hm X).1 hX).1, fun X Y hX hXY hY => (hm Y).2 ⟨hY, ?_⟩,
    fun I G hI hG => (hm _).2 ⟨fun w hw => ((mem_sep).1 hw).1, ?_⟩, fun I G hI hG h => ?_⟩
  · exact hU.up _ _ ((hm X).1 hX).2 (fun u hu => (mem_sep).2 ⟨((mem_sep).1 hu).1,
      hXY _ ((mem_sep).1 hu).2⟩) fun u hu => ((mem_sep).1 hu).1
  · refine hU.up _ _ (hU.inter I (lam I fun i => sep S fun u => F u ∈ app G i) hI fun i hi => by
      rw [app_lam hi]; exact ((hm _).1 (hG i hi)).2) (fun u hu => ?_)
        fun u hu => ((mem_sep).1 hu).1
    obtain ⟨h1, h2⟩ := (mem_sep).1 hu
    refine (mem_sep).2 ⟨h1, (mem_sep).2 ⟨hFW u h1, fun i hi => ?_⟩⟩
    have h3 := h2 i hi
    rw [app_lam hi] at h3
    exact ((mem_sep).1 h3).2
  · obtain ⟨i, hi, h1⟩ := hU.union I (lam I fun i => sep S fun u => F u ∈ app G i) hI
      (fun i hi u hu => by rw [app_lam hi] at hu; exact ((mem_sep).1 hu).1)
      (hU.up _ _ ((hm _).1 h).2 (fun u hu => by
        obtain ⟨h1, h2⟩ := (mem_sep).1 hu
        obtain ⟨-, i, hi, h3⟩ := (mem_sep).1 h2
        exact (mem_sep).2 ⟨h1, i, hi, by rw [app_lam hi]; exact (mem_sep).2 ⟨h1, h3⟩⟩)
          fun u hu => ((mem_sep).1 hu).1)
    rw [app_lam hi] at h1
    exact ⟨i, hi, (hm _).2 ⟨hG i hi, h1⟩⟩

/-- **The measures of a weakly homogeneously Suslin set.** There are a tree `T` whose projection is
contained in `A`, and a sequence `σ` of complete ultrafilters on the set `W` of the finite sequences
of elements of `Y`, such that for every `x ∈ A` a sequence of these ultrafilters is countably
complete and contains the sections of `T` at the initial segments of `x`. -/
theorem IsWHomSuslin.exists_measures {κ A : V} (hκ : IsLim κ) (hω : omega ∈ κ)
    (hA : IsWHomSuslin κ A) : ∃ Y T σ, IsTreeOn T Y ∧ proj T Y ⊆ A ∧
      IsFunc σ omega (cms κ (FinSeq Y)) ∧ ∀ x, x ∈ A → ∃ e, IsFunc e omega omega ∧
        CC (lam omega fun n => app σ (app e n)) ∧ ∀ n, n ∈ (omega : V) →
          ∃ X, X ∈ app σ (app e n) ∧ ∀ t, t ∈ X → opair (rst x n) t ∈ T := by
  obtain ⟨hAR, Z, μ, hU, hA⟩ := hA
  let M : V := prod omega omega
  have hf : ∀ r, r ∈ FinSeq M → fsq r ∈ FinSeq (omega : V) ∧ snq r ∈ FinSeq (omega : V) ∧
      dom (fsq r) = dom r ∧ dom (snq r) = dom r ∧ zp (fsq r) (snq r) = r := fun r hr => by
    obtain ⟨hd, hr⟩ := mem_FinSeq_dom hr
    have h1 := isFunc_fsq hr
    have h2 := isFunc_snq hr
    exact ⟨mem_FinSeq.2 ⟨_, hd, h1⟩, mem_FinSeq.2 ⟨_, hd, h2⟩, h1.dom_eq, h2.dom_eq, zp_fsq_snq hr⟩
  let μ' : V := lam (FinSeq M) fun r => app μ (opair (fsq r) (snq r))
  have hμ' : ∀ r, r ∈ FinSeq M → app μ' r = app μ (opair (fsq r) (snq r)) := fun r hr => app_lam hr
  have hU' : ∀ r, r ∈ FinSeq M → IsComplUF (app μ' r) κ (funcs (dom r) Z) := fun r hr => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hf r hr
    have h5 := hU _ _ h1 h2 (h3.trans h4.symm)
    rwa [hμ' r hr, ← h3]
  obtain ⟨T₁, htree, hres, -, hlarge, hproj⟩ := exists_tree_of_measures hκ hω
    (prod_mem_Vs hκ (ord_mem_Vs hκ hω) (ord_mem_Vs hκ hω)) hU'
  -- the pairs of reals
  have hz : ∀ x y, IsFunc x omega omega → IsFunc y omega omega →
      (lam omega fun i => app μ' (rst (zp x y) i)) =
        lam omega fun i => app μ (opair (rst x i) (rst y i)) := fun x y hx hy =>
    lam_congr fun i hi => by
      have h1 := mem_omega_subset hi
      rw [hμ' _ ((isFunc_zp_prod hx hy).rst_mem_FinSeq hi), rst_zp_of_subset hx hy h1,
        fsq_zp (hx.rst h1) (hy.rst h1), snq_zp (hx.rst h1) (hy.rst h1)]
  -- the tree
  let Y : V := prod omega Z
  let T : V := sep (prod (FinSeq omega) (FinSeq Y)) fun p =>
    dom (pfst p) = dom (psnd p) ∧ opair (zp (pfst p) (fsq (psnd p))) (snq (psnd p)) ∈ T₁
  have hT : ∀ s w, opair s w ∈ T ↔ (s ∈ FinSeq (omega : V) ∧ w ∈ FinSeq Y) ∧ dom s = dom w ∧
      opair (zp s (fsq w)) (snq w) ∈ T₁ := fun s w => by
    rw [show opair s w ∈ T ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hTn : ∀ s t u n, n ∈ (omega : V) → IsFunc s n omega → IsFunc t n omega → IsFunc u n Z →
      (opair s (zp t u) ∈ T ↔ opair (zp s t) u ∈ T₁) := fun s t u n hn hs ht hu => by
    have h1 := isFunc_zp_prod ht hu
    rw [hT, fsq_zp ht hu, snq_zp ht hu]
    exact and_iff_right ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, h1⟩⟩ |>.trans
      (and_iff_right (hs.dom_eq.trans h1.dom_eq.symm))
  have hTt : IsTreeOn T Y := by
    refine ⟨fun z hz => ?_, fun s w n h hn => ?_⟩
    · obtain ⟨s, w, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      obtain ⟨⟨h1, h2⟩, h3, -⟩ := (hT s w).1 hz
      obtain ⟨h4, h5⟩ := mem_FinSeq_dom h1
      exact ⟨_, h4, s, w, h5, h3 ▸ (mem_FinSeq_dom h2).2, rfl⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hT s w).1 h
      obtain ⟨h5, h6⟩ := mem_FinSeq_dom h1
      obtain ⟨-, h7⟩ := mem_FinSeq_dom h2
      rw [← h3] at h7
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega h5) with h8 | h8
      · have h9 := (isOrd_of_mem_omega h5).1 n h8
        have h10 := hres _ _ n h4 hn
        rw [rst_zp_of_subset h6 (isFunc_fsq h7) h9, rst_fsq h7 h9, rst_snq h7 h9] at h10
        exact (hT _ _).2 ⟨⟨mem_FinSeq.2 ⟨n, hn, h6.rst h9⟩, mem_FinSeq.2 ⟨n, hn, h7.rst h9⟩⟩,
          (h6.rst h9).dom_eq.trans (h7.rst h9).dom_eq.symm, h10⟩
      · rwa [isFunc_rst_eq_self h6 h8, isFunc_rst_eq_self h7 h8]
  -- the ultrafilters
  let ν : V → V := fun r => sep (power (FinSeq Y)) fun X =>
    sep (funcs (dom r) Z) (fun u => zp (snq r) u ∈ X) ∈ app μ' r
  have hν : ∀ r, r ∈ FinSeq M → IsCM κ (FinSeq Y) (ν r) := fun r hr => by
    obtain ⟨-, h1, -, h2, -⟩ := hf r hr
    refine isCM_push (F := fun u => zp (snq r) u) ((hU' r hr).isCM hκ.1 (hκ.1.1 _ hω))
      fun u hu => ?_
    obtain ⟨h3, h4⟩ := mem_FinSeq_dom h1
    rw [h2] at h3 h4
    exact mem_FinSeq.2 ⟨_, h3, isFunc_zp_prod h4 (mem_funcs.1 hu)⟩
  obtain ⟨E, -, hE, hE'⟩ := exists_enum_omega ∅ (FinSeq_leC (omega_prod_leC (V := V)))
  have hEM : ∀ n, n ∈ (omega : V) → app E n ∈ FinSeq M := fun n hn => by
    rcases hE n hn with h | h
    · exact h
    · rw [h]; exact empty_mem_FinSeq _
  have hσ : ∀ n, n ∈ (omega : V) → app (lam omega fun n => ν (app E n)) n = ν (app E n) :=
    fun n hn => app_lam hn
  refine ⟨Y, T, lam omega fun n => ν (app E n), hTt, fun x hx => ?_, (isFn_lam _).isFunc
    fun n hn => by rw [hσ n hn]; exact mem_cms.2 (hν _ (hEM n hn)), fun x hx => ?_⟩
  · obtain ⟨hx, w, hw, h1⟩ := mem_proj.1 hx
    have hy := isFunc_fsq hw
    have h2 : zp x (fsq w) ∈ projM T₁ M Z :=
      mem_projM.2 ⟨isFunc_zp_prod hx hy, snq w, isFunc_snq hw, fun n hn => by
        have h3 := mem_omega_subset hn
        have h4 := ((hT _ _).1 (h1 n hn)).2.2
        rwa [rst_zp_of_subset hx hy h3, rst_fsq hw h3, rst_snq hw h3]⟩
    obtain ⟨-, h3⟩ := (hproj _).1 h2
    rw [hz x _ hx hy] at h3
    exact (hA x (mem_Rl.2 hx)).2 ⟨fsq w, mem_Rl.2 hy, h3⟩
  · obtain ⟨y, hy, h1, h2⟩ := (hA x (hAR x hx)).1 hx
    have hx := mem_Rl.1 (hAR x hx)
    have hy := mem_Rl.1 hy
    have hzf := isFunc_zp_prod hx hy
    have hzn := fun n (hn : n ∈ (omega : V)) => hzf.rst_mem_FinSeq hn
    have hd := fun n (hn : n ∈ (omega : V)) => (hzf.rst (mem_omega_subset hn)).dom_eq
    have hsn := fun n (hn : n ∈ (omega : V)) => by
      have h3 := rst_snq hzf (mem_omega_subset hn)
      rw [snq_zp hx hy] at h3
      exact h3.symm
    rw [← hz x y hx hy] at h1 h2
    have hc := (isMeasTower_iff_cohr hzf fun s hs => (hU' s hs).of_subset (hκ.1.1 _ hω)).1 h1
    obtain ⟨e, he, he'⟩ := exists_fn (R := fun n k => k ∈ (omega : V) ∧
      app E k = rst (zp x y) n) omega fun n hn => hE' _ (hzn n hn)
    have hef : IsFunc e omega omega := he.isFunc fun n hn => (he' n hn).1
    have hσe : ∀ n, n ∈ (omega : V) → app (lam omega fun n => ν (app E n)) (app e n) =
        ν (rst (zp x y) n) := fun n hn => by rw [hσ _ (he' n hn).1, (he' n hn).2]
    have hm : ∀ n, n ∈ (omega : V) → ∀ X, X ∈ ν (rst (zp x y) n) ↔ X ⊆ FinSeq Y ∧
        sep (funcs n Z) (fun u => zp (rst y n) u ∈ X) ∈ app μ' (rst (zp x y) n) := fun n hn X => by
      rw [show X ∈ ν (rst (zp x y) n) ↔ _ from mem_sep, mem_power, hd n hn, hsn n hn]
    refine ⟨e, hef, fun B hB => ?_, fun n hn => ?_⟩
    · obtain ⟨f, hf, h3⟩ := h2.exists_thread (R := fun n u => zp (rst y n) u ∈ app B n)
        fun n hn => by
          have h3 := hB n hn
          rw [app_lam hn, hσe n hn] at h3
          rw [app_lam hn]
          exact ((hm n hn _).1 h3).2
      exact ⟨zp y f, (isFunc_zp_prod hy hf).isFn, ∅, empty_mem_omega, fun n hn _ => by
        rw [rst_zp_of_subset hy hf (mem_omega_subset hn)]; exact h3 n hn⟩
    · refine ⟨sep (FinSeq Y) fun w => opair (rst x n) w ∈ T, ?_, fun t ht => ((mem_sep).1 ht).2⟩
      rw [hσe n hn, hm n hn]
      refine ⟨fun w hw => ((mem_sep).1 hw).1, ?_⟩
      have h3 := hlarge _ (hzn n hn) (hc n hn)
      rw [hd n hn] at h3
      have hnω := mem_omega_subset hn
      have h4 := hU' _ (hzn n hn)
      rw [hd n hn] at h4
      refine h4.ae_mono h3 fun u hu h5 => ?_
      rw [rst_zp_of_subset hx hy hnω] at h5
      exact (mem_sep).2 ⟨mem_FinSeq.2 ⟨n, hn, isFunc_zp_prod (hy.rst hnω) (mem_funcs.1 hu)⟩,
        (hTn _ _ _ n hn (hx.rst hnω) (hy.rst hnω) (mem_funcs.1 hu)).2 h5⟩

/-- **The theorem of Martin and Steel.** If `δ` is a Woodin cardinal and `A` is `δ⁺`-weakly
homogeneously Suslin, then the complement of `A` is `<δ`-homogeneously Suslin. -/
theorem IsWHomSuslin.isHomSuslinLt_compl {δ A : V} (hδ : IsWoodin δ)
    (hA : IsWHomSuslin (csucc δ) A) : IsHomSuslinLt δ (Rl V \ A) := by
  intro γ hγ _
  have hδl := hδ.1.1.1
  have hωδ : omega ∈ δ := hδ.1.2.1
  have hδκ : δ ∈ csucc δ := mem_csucc_self hδl.1
  have hω : omega ∈ csucc δ := (isOrd_csucc δ).trans hωδ hδκ
  have hκ : IsLim (csucc δ) := (isCard_csucc δ).isLim ((isOrd_csucc δ).1 _ hω)
  obtain ⟨κ', hκδ, hγκ, hr⟩ := hδ.hasStrongEmb.exists_isReg (hδl.1.union_mem hγ hωδ)
  have hκ' := hr.1
  have hωκ : omega ∈ κ' := (isOrd_omega (V := V)).mem_of_subset_of_mem hκ'.1
    (fun z hz => mem_union.2 (.inr hz)) hγκ
  obtain ⟨Y, T, σ, hT, hTA, hσ, h1⟩ := hA.exists_measures hκ hω
  obtain ⟨Y', T', ν, h2, h3⟩ := exists_homSys_compl_of_measures hδ.hasStrongEmb hδκ hκ hω
    (empty_mem_FinSeq Y) (fun f k hf hk => finSeq_rst_mem hf hk) hκ'.1 hωκ hκδ hT hTA hσ h1
  rw [← h3]
  exact (isHomSuslin_of_isHomSys hκ' hωκ h2).mono fun z hz =>
    hκ'.1.1 _ hγκ z (mem_union.2 (.inl hz))

end ZFC

end Larson2012
