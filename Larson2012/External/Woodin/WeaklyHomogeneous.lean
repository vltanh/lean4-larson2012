module

public import Larson2012.External.FengMagidorWoodin.PropertyOfBaire
public import Larson2012.External.MartinSteel.Complements
public import Larson2012.External.Woodin.CountableSystem
public import Larson2012.External.Woodin.CountableTower
public import Larson2012.HomogeneousSets.ComplementingTrees
public import Larson2012.HomogeneousSets.Towers
public import Larson2012.Basic.SetTheory.Levels
public import SetModel.Determinacy.RepresentedOrdinals

/-!
# Trees that project to complements after forcing with the countable tower (Woodin)

The theorem is due to W. H. Woodin. It is Theorem 3.1 of J. R. Steel, *The derived model theorem*
(version of May 29, 2008), for trees that project to complements in the extensions by all partial
orders of size at most `δ`, and the proof there uses only the extensions by the countable tower. The
argument here is not Steel's. Let `i : V → N` be the generic embedding of the countable tower, let
`κ < δ`, and let `S` be the first tree. Steel shows that the images `i(μ)` of the `κ`-complete
measures `μ` of `V` on the finite sequences of ordinals below `κ` form a countable set in `N`, which
witnesses that `i(S)` is `i(κ)`-weakly homogeneous. Here a countable set of measures for `p[S]` is
found in `V`, as in the module `BranchMeasures.lean` of SetModel. That module refers to Section 2.2
of W. H. Woodin, *The Axiom of Determinacy, Forcing Axioms, and the Nonstationary Ideal*, and the
book is cited here only through it.

Let `δ` be a Woodin cardinal, and let `S` and `T` be trees that project to complements in the
extensions by the countable tower. The preimages of `p[S]` for the names of reals have the property
of Baire (`exists_witBP_of_complProj`), so there is a countable system for `p[S]`
(`exists_countable_system_of_witBP`). The measures that a strong embedding derives from the
restrictions of a branch are countably complete and project to each other
(`StrongEmb.goodMeas_of_branch`). Hence countably many measures `σ(0), σ(1), …` on `V_κ` are enough
for `p[S]` (in the proof of `isWHomSuslinLt_of_witBP`): there is a tree `T'` with `p[T'] ⊆ p[S]`,
and for every `x ∈ p[S]` there is `e : ω → ω` such that the measures `σ(e(n))` project to each
other, are countably complete as a sequence, and contain the sections of `T'` at `x ↾ n`.

`isWHomSuslin_of_goodMeas`: this gives a system of measures `μ_{s,t}`, for `s, t ∈ ω^{<ω}` of the
same length. The measure `μ_{s,t}`, for `|s| = n + 1`, is the measure `σ(t(n))` if the measures
`σ(t(i))`, for `i ≤ n`, contain the sections of `T'` at `s ↾ (i + 1)`. Otherwise it is the principal
measure at the constant sequence with the value `|s|`. These sequences do not restrict to each
other, so a tower along `x` and `y` contains the sections of `T'`, and a thread through them is a
branch of `T'` over `x`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The measures `h(n)` on `Z` project to each other: for `m < n` and `X ∈ h(m)`, the set of the `u`
with `u ↾ m ∈ X` belongs to `h(n)`. -/
def CohMeas (Z h : V) : Prop := ∀ n, n ∈ (omega : V) → ∀ m, m ∈ n → ∀ X, X ∈ app h m →
  sep Z (fun u => rst u m ∈ X) ∈ app h n

@[defn] protected theorem DP.cohMeas {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => CohMeas (f c) (g c) := by unfold Larson2012.CohMeas; prove_def

/-- The measures `h(n)` on `Z` are countably complete as a sequence, they project to each other, and
they contain the sections of the tree `T` at the restrictions of `x`. -/
def GoodMeas (Z T x h : V) : Prop := CC h ∧ CohMeas Z h ∧ ∀ n, n ∈ (omega : V) →
  ∃ S, S ∈ app h n ∧ ∀ t, t ∈ S → opair (rst x n) t ∈ T

@[defn] protected theorem DP.goodMeas {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => GoodMeas (f c) (g c) (h c) (k c) := by
  unfold Larson2012.GoodMeas; prove_def

/-- The measures `σ(t(i))` contain the sections of `T` at `s ↾ (i + 1)`, for `i < |s|`. -/
def GoodNode (Z T σ s t : V) : Prop := ∀ i, i ∈ dom s →
  sep Z (fun u => opair (rst s (succ i)) u ∈ T) ∈ app σ (app t i)

@[defn] protected theorem DP.goodNode {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => GoodNode (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold Larson2012.GoodNode; prove_def

open Classical in
/-- The projection of `Z` to `Z^{|s|}` at a good node. At the other nodes it is constant, and the
value is the constant sequence with the value `|s|`. -/
noncomputable def nodeMap (Z T σ s t u : V) : V :=
  if GoodNode Z T σ s t ∧ rst u (dom s) ∈ funcs (dom s) Z then rst u (dom s)
  else lam (dom s) fun _ => dom s

@[defn] protected theorem DT.nodeMap {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => nodeMap (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  classical
  unfold Larson2012.nodeMap
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

/-- The measure on `Z^{|s|}` at the node `(s, t)`: the image of `σ(t(|s| - 1))`. -/
noncomputable def nodeMeas (Z T σ s t : V) : V := sep (power (funcs (dom s) Z)) fun X =>
  sep Z (fun u => nodeMap Z T σ s t u ∈ X) ∈ app σ (app t (sUnion (dom s)))

@[defn] protected theorem DT.nodeMeas {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nodeMeas (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold Larson2012.nodeMeas; prove_def

variable {κ Z T σ s t u X Y A x y e : V}

theorem nodeMap_of (h : GoodNode Z T σ s t) (hu : rst u (dom s) ∈ funcs (dom s) Z) :
    nodeMap Z T σ s t u = rst u (dom s) := by classical exact ite_eq_left ⟨h, hu⟩

theorem nodeMap_of_not (h : ¬ GoodNode Z T σ s t) :
    nodeMap Z T σ s t u = lam (dom s) fun _ => dom s := by
  classical exact ite_eq_right fun h' => h h'.1

theorem mem_nodeMeas : X ∈ nodeMeas Z T σ s t ↔ X ⊆ funcs (dom s) Z ∧
    sep Z (fun u => nodeMap Z T σ s t u ∈ X) ∈ app σ (app t (sUnion (dom s))) := by
  rw [nodeMeas, mem_sep, mem_power]

/-- The constant sequence with the value `k` on `k` belongs to `Z^k`. -/
theorem lam_const_mem_funcs {k : V} (hZ : omega ⊆ Z) (hk : k ∈ (omega : V)) :
    lam k (fun _ => k) ∈ funcs k Z :=
  mem_funcs.2 ((isFn_lam k).isFunc fun i hi => by rw [app_lam hi]; exact hZ k hk)

theorem nodeMap_mem (hZ : omega ⊆ Z) (hs : dom s ∈ (omega : V)) :
    nodeMap Z T σ s t u ∈ funcs (dom s) Z := by
  by_cases h : GoodNode Z T σ s t ∧ rst u (dom s) ∈ funcs (dom s) Z
  · rw [nodeMap_of h.1 h.2]; exact h.2
  · have : nodeMap Z T σ s t u = lam (dom s) fun _ => dom s := by
      classical exact ite_eq_right h
    rw [this]; exact lam_const_mem_funcs hZ hs

/-- The last value of `t` is a natural number, or `t` is empty. -/
theorem app_sUnion_dom_mem (ht : t ∈ FinSeq (omega : V))
    (hd : dom s = dom t) : app t (sUnion (dom s)) ∈ (omega : V) := by
  obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
  rw [hd, ht.dom_eq]
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · rw [app_eq_empty_of_notMem (by rw [ht.dom_eq]; exact notMem_empty _)]
    exact empty_mem_omega
  · rw [sUnion_succ (isOrd_of_mem_omega hj).1]
    exact ht.app_mem (mem_succ.2 (.inr rfl))

/-- At a node that is not good, the measure is the principal measure at the constant sequence. -/
theorem mem_nodeMeas_of_not (hκ : IsLim κ) (hσ : IsFunc σ omega (cms κ Z))
    (ht : app t (sUnion (dom s)) ∈ (omega : V)) (h : ¬ GoodNode Z T σ s t)
    (hX : X ⊆ funcs (dom s) Z) :
    X ∈ nodeMeas Z T σ s t ↔ lam (dom s) (fun _ => dom s) ∈ X := by
  have hU := mem_cms.1 (hσ.app_mem ht)
  have h0 := ord_mem_Vs hκ (empty_mem_lim hκ)
  rw [mem_nodeMeas, and_iff_right hX]
  constructor
  · intro h1
    obtain ⟨z, hz⟩ := hU.exists_mem h0 h1
    have h2 := ((mem_sep).1 hz).2
    rwa [nodeMap_of_not h] at h2
  · exact fun h1 => hU.up _ _ (hU.self_mem h0)
      (fun z hz => (mem_sep).2 ⟨hz, by rwa [nodeMap_of_not h]⟩) fun z hz => ((mem_sep).1 hz).1

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Z T σ s t X Y A x y e : V}

theorem isComplUF_nodeMeas (hκ : IsLim κ) (hω : omega ∈ κ) (hZ : omega ⊆ Z)
    (hσ : IsFunc σ omega (cms κ Z)) (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V))
    (hd : dom s = dom t) : IsComplUF (nodeMeas Z T σ s t) κ (funcs (dom s) Z) := by
  have hsω : dom s ∈ (omega : V) := by
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    rwa [hs.dom_eq]
  have h1 : IsCM κ (funcs (dom s) Z) (nodeMeas Z T σ s t) :=
    isCM_push (F := nodeMap Z T σ s t) (mem_cms.1 (hσ.app_mem (app_sUnion_dom_mem ht hd)))
      fun u _ => nodeMap_mem hZ hsω
  have h2 := isComplUF_restrict hκ hω h1 (h1.self_mem (ord_mem_Vs hκ (empty_mem_lim hκ)))
  rwa [show sep (nodeMeas Z T σ s t) (fun A => A ⊆ funcs (dom s) Z) = nodeMeas Z T σ s t from
    ext fun X => by rw [mem_sep]; exact and_iff_left_of_imp fun h => h1.sub X h] at h2

/-- The sections of the tree belong to the measures. -/
theorem GoodMeas.section_mem {k : V} (hσ : IsFunc σ omega (cms κ (Vs κ)))
    (he : IsFunc e omega omega)
    (hg : GoodMeas (Vs κ) T x (lam omega fun n => app σ (app e n))) (hk : k ∈ (omega : V)) :
    sep (Vs κ) (fun u => opair (rst x k) u ∈ T) ∈ app σ (app e k) := by
  have hU := mem_cms.1 (hσ.app_mem (he.app_mem hk))
  obtain ⟨S, hS, h1⟩ := hg.2.2 k hk
  rw [app_lam hk] at hS
  exact hU.up S _ hS (fun u hu => (mem_sep).2 ⟨hU.sub S hS u hu, h1 u hu⟩)
    fun u hu => ((mem_sep).1 hu).1

/-- The sequence of the values of `e` after the first one. -/
theorem isFunc_shift (he : IsFunc e omega omega) :
    IsFunc (lam omega fun i => app e (succ i)) (omega : V) omega :=
  (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact he.app_mem (succ_mem_omega hi)

/-- The restrictions of the shift of `e` are good nodes. -/
theorem GoodMeas.goodNode {k : V} (hσ : IsFunc σ omega (cms κ (Vs κ)))
    (hx : IsFunc x omega omega) (he : IsFunc e omega omega)
    (hg : GoodMeas (Vs κ) T x (lam omega fun n => app σ (app e n))) (hk : k ∈ (omega : V)) :
    GoodNode (Vs κ) T σ (rst x k) (rst (lam omega fun i => app e (succ i)) k) := by
  intro i hi
  rw [(hx.rst (mem_omega_subset hk)).dom_eq] at hi
  have hiω := mem_omega_subset hk i hi
  rw [rst_rst (succ_subset_of_mem hk hi), (isFunc_shift he).app_rst (mem_omega_subset hk) hi,
    app_lam hiω]
  exact hg.section_mem hσ he (succ_mem_omega hiω)

/-- Along a good sequence of measures, the sets of the measure at a node are the sets of the
measure of the sequence. -/
theorem GoodMeas.mem_nodeMeas_iff {k : V} (hκ : IsLim κ) (hω : omega ∈ κ) (hT : IsTreeOn T Y)
    (hσ : IsFunc σ omega (cms κ (Vs κ))) (hx : IsFunc x omega omega) (he : IsFunc e omega omega)
    (hg : GoodMeas (Vs κ) T x (lam omega fun n => app σ (app e n))) (hk : k ∈ (omega : V))
    (hX : X ⊆ funcs k (Vs κ)) :
    X ∈ nodeMeas (Vs κ) T σ (rst x k) (rst (lam omega fun i => app e (succ i)) k) ↔
      X ∈ app σ (app e k) := by
  obtain ⟨y, hy⟩ : ∃ y : V, y = lam omega fun i => app e (succ i) := ⟨_, rfl⟩
  have hyF : IsFunc y omega omega := hy ▸ isFunc_shift he
  have hgn : GoodNode (Vs κ) T σ (rst x k) (rst y k) := hy ▸ hg.goodNode hσ hx he hk
  rw [← hy]
  have hsd : dom (rst x k) = k := (hx.rst (mem_omega_subset hk)).dom_eq
  have hyd : dom (rst y k) = k := (hyF.rst (mem_omega_subset hk)).dom_eq
  have h0 := ord_mem_Vs hκ (empty_mem_lim hκ)
  have hUn : ∀ {n}, n ∈ (omega : V) → IsCM κ (Vs κ) (app σ n) := fun hn =>
    mem_cms.1 (hσ.app_mem hn)
  have hU := hUn (he.app_mem hk)
  have hsec := hg.section_mem hσ he hk
  have hXV : X ⊆ Vs κ := fun u hu =>
    FinSeq_subset_Vs hκ u (mem_FinSeq.2 ⟨k, hk, mem_funcs.1 (hX u hu)⟩)
  -- the elements of the section are finite sequences in `V_κ`
  have hs : ∀ u, u ∈ sep (Vs κ) (fun u => opair (rst x k) u ∈ T) → u ∈ Vs κ ∧
      nodeMap (Vs κ) T σ (rst x k) (rst y k) u = u := fun u hu => by
    obtain ⟨h1, h2⟩ := (mem_sep).1 hu
    obtain ⟨m, hm, h3, h4⟩ := hT.exists_of_mem h2
    obtain rfl : k = m := by rw [← hsd, h3.dom_eq]
    obtain ⟨m, -, h5⟩ := mem_FinSeq.1 (mem_FinSeq_Vs hκ (mem_FinSeq.2 ⟨_, hk, h4⟩) h1)
    obtain rfl : k = m := by rw [← h4.dom_eq, h5.dom_eq]
    have h6 : rst u (dom (rst x k)) = u := by rw [hsd, h5.rst_self]
    exact ⟨h1, by rw [nodeMap_of hgn (by rw [h6, hsd]; exact mem_funcs.2 h5), h6]⟩
  rw [mem_nodeMeas, hsd, and_iff_right hX]
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · -- both measures are trivial at the root
    have h1 : app (rst y ∅) (sUnion ∅) ∈ (omega : V) := by
      have h2 := app_sUnion_dom_mem (hyF.rst_mem_FinSeq hk) (hsd.trans hyd.symm)
      rwa [hsd] at h2
    have h2 : ∀ u, nodeMap (Vs κ) T σ (rst x ∅) (rst y ∅) u = ∅ := fun u => by
      have h3 := nodeMap_mem (T := T) (σ := σ) (s := rst x ∅) (t := rst y ∅) (u := u)
        (fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω)) (hsd.symm ▸ hk)
      rw [hsd, funcs_empty_eq, mem_upair, or_self] at h3
      exact h3
    constructor
    · intro h3
      obtain ⟨z, hz⟩ := (hUn h1).exists_mem h0 h3
      have h4 := ((mem_sep).1 hz).2
      rw [h2] at h4
      refine hU.up _ _ hsec (fun u hu => ?_) hXV
      rw [← (hs u hu).2, h2]; exact h4
    · intro h3
      obtain ⟨z, hz⟩ := hU.exists_mem h0 (hU.inter_mem hκ hω h3 hsec)
      obtain ⟨h4, h5⟩ := mem_inter.1 hz
      rw [← (hs z h5).2, h2] at h4
      exact (hUn h1).up _ _ ((hUn h1).self_mem h0)
        (fun u hu => (mem_sep).2 ⟨hu, by rwa [h2]⟩) fun u hu => ((mem_sep).1 hu).1
  · have h1 : app (rst y (succ j)) (sUnion (succ j)) = app e (succ j) := by
      rw [sUnion_succ (isOrd_of_mem_omega hj).1,
        hyF.app_rst (mem_omega_subset hk) (mem_succ.2 (.inr rfl)), hy, app_lam hj]
    rw [h1]
    constructor
    · intro h2
      refine hU.up _ _ (hU.inter_mem hκ hω h2 hsec) (fun u hu => ?_) hXV
      obtain ⟨h3, h4⟩ := mem_inter.1 hu
      have h5 := ((mem_sep).1 h3).2
      rwa [(hs u h4).2] at h5
    · intro h2
      refine hU.up _ _ (hU.inter_mem hκ hω h2 hsec) (fun u hu => ?_)
        fun u hu => ((mem_sep).1 hu).1
      obtain ⟨h3, h4⟩ := mem_inter.1 hu
      exact (mem_sep).2 ⟨(hs u h4).1, by rwa [(hs u h4).2]⟩

/-- Measures on the sets `Z^k` that agree with measures on `Z = V_κ` that project to each other and
are countably complete as a sequence form a countably complete tower. -/
theorem isMeasTower_of_cohMeas {ν h : V} (hκ : IsLim κ) (hω : omega ∈ κ)
    (hU : ∀ k, k ∈ (omega : V) → IsComplUF (app ν k) κ (funcs k (Vs κ)))
    (hh : ∀ k, k ∈ (omega : V) → IsCM κ (Vs κ) (app h k))
    (hiff : ∀ k, k ∈ (omega : V) → ∀ X, X ⊆ funcs k (Vs κ) → (X ∈ app ν k ↔ X ∈ app h k))
    (hcc : CC h) (hcoh : CohMeas (Vs κ) h) :
    IsMeasTower (Vs κ) ν ∧ CtblComplete (Vs κ) ν := by
  have hωκ : (omega : V) ⊆ κ := fun n hn => hκ.1.trans hn hω
  have hfV : ∀ {k}, k ∈ (omega : V) → funcs k (Vs κ) ⊆ Vs κ := fun hk u hu =>
    FinSeq_subset_Vs hκ u (mem_FinSeq.2 ⟨_, hk, mem_funcs.1 hu⟩)
  have hfh : ∀ {k}, k ∈ (omega : V) → funcs k (Vs κ) ∈ app h k := fun hk =>
    (hiff _ hk _ (Subset.refl _)).1 (hU _ hk).univ_mem
  have fwd : ∀ {i j X}, j ∈ (omega : V) → i ∈ j → X ⊆ funcs i (Vs κ) → X ∈ app ν i →
      sep (funcs j (Vs κ)) (fun u => rst u i ∈ X) ∈ app ν j := fun {i j X} hj hi hX hXi => by
    have h1 := hcoh j hj i hi X ((hiff i (mem_omega_subset hj i hi) X hX).1 hXi)
    refine (hiff j hj _ fun u hu => ((mem_sep).1 hu).1).2 ?_
    refine (hh j hj).up _ _ ((hh j hj).inter_mem hκ hω h1 (hfh hj)) (fun u hu => ?_)
      fun u hu => hfV hj u ((mem_sep).1 hu).1
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    exact (mem_sep).2 ⟨h3, ((mem_sep).1 h2).2⟩
  refine ⟨⟨fun i hi => (hU i hi).of_subset hωκ, fun i j hj hi X hX => ⟨fwd hj hi hX, fun h1 => ?_⟩⟩,
    fun B hB => ?_⟩
  · refine ((hU i (mem_omega_subset hj i hi)).ultra X hX).resolve_right fun h2 => ?_
    have h3 := fwd hj hi (fun u hu => (mem_sdiff.1 hu).1) h2
    obtain ⟨u, hu⟩ := (hh j hj).exists_mem (ord_mem_Vs hκ (empty_mem_lim hκ))
      ((hh j hj).inter_mem hκ hω ((hiff j hj _ fun u hu => ((mem_sep).1 hu).1).1 h1)
        ((hiff j hj _ fun u hu => ((mem_sep).1 hu).1).1 h3))
    obtain ⟨h4, h5⟩ := mem_inter.1 hu
    exact (mem_sdiff.1 ((mem_sep).1 h5).2).2 ((mem_sep).1 h4).2
  · -- the sets of the sequences all of whose restrictions belong to the given sets
    have hBf : ∀ {i}, i ∈ (omega : V) → app B i ⊆ funcs i (Vs κ) := fun hi =>
      (hU _ hi).subset _ (hB _ hi)
    have hBh : ∀ {i}, i ∈ (omega : V) → app B i ∈ app h i := fun hi =>
      (hiff _ hi _ (hBf hi)).1 (hB _ hi)
    obtain ⟨t, ht, m, hm, h1⟩ := hcc (lam omega fun n => app B n ∩ sep (Vs κ) fun u =>
        ∀ i, i ∈ n → u ∈ app (lam n fun i => sep (Vs κ) fun u => rst u i ∈ app B i) i)
      fun n hn => by
        rw [app_lam hn]
        exact (hh n hn).inter_mem hκ hω (hBh hn) ((hh n hn).inter n _
          (ord_mem_Vs hκ (hωκ n hn)) fun i hi => by
            rw [app_lam hi]; exact hcoh n hn i hi _ (hBh (mem_omega_subset hn i hi)))
    have h2 : ∀ i, i ∈ (omega : V) → rst t i ∈ app B i := fun i hi => by
      obtain ⟨p, hp, hip, hmp⟩ : ∃ p, p ∈ (omega : V) ∧ i ∈ p ∧ m ⊆ p := by
        rcases (isOrd_of_mem_omega (succ_mem_omega hi)).mem_or_subset (isOrd_of_mem_omega hm)
          with h3 | h3
        · exact ⟨m, hm, (isOrd_of_mem_omega hm).1 _ h3 _ (by simp), Subset.refl m⟩
        · exact ⟨succ i, succ_mem_omega hi, by simp, h3⟩
      have h4 := h1 p hp hmp
      rw [app_lam hp] at h4
      have h5 := ((mem_sep).1 (mem_inter.1 h4).2).2 i hip
      rw [app_lam hip] at h5
      have h6 := ((mem_sep).1 h5).2
      rwa [rst_rst ((isOrd_of_mem_omega hp).1 i hip)] at h6
    refine ⟨t, ht.isFunc fun i hi => ?_, h2⟩
    have h3 := (mem_funcs.1 (hBf (succ_mem_omega hi) _ (h2 _ (succ_mem_omega hi)))).app_mem
      (mem_succ.2 (.inr rfl))
    rwa [ht.app_rst (mem_omega_subset (succ_mem_omega hi)) (mem_succ.2 (.inr rfl))] at h3

/-- The nodes along a tower of the measures `μ_{s,t}` are good. If the node of length `k` is not
good, then the node of length `k + 1` is not good. The two principal measures do not project to each
other, since the constant sequences do not restrict to each other. -/
theorem goodNode_of_isMeasTower {ν k : V} (hκ : IsLim κ) (hω : omega ∈ κ)
    (hσ : IsFunc σ omega (cms κ (Vs κ))) (hx : IsFunc x omega omega) (hy : IsFunc y omega omega)
    (hν : ∀ k, k ∈ (omega : V) → app ν k = nodeMeas (Vs κ) T σ (rst x k) (rst y k))
    (h : IsMeasTower (Vs κ) ν) (hk : k ∈ (omega : V)) :
    GoodNode (Vs κ) T σ (rst x k) (rst y k) := by
  by_contra hcon
  have hZ : (omega : V) ⊆ Vs κ := fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω)
  have hd : ∀ {z n}, IsFunc z omega omega → n ∈ (omega : V) → dom (rst z n) = n := fun hz hn =>
    (hz.rst (mem_omega_subset hn)).dom_eq
  have hsk := succ_mem_omega hk
  have hsub := mem_omega_subset hsk
  have hkk : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  have hmem : ∀ {n}, n ∈ (omega : V) → ¬ GoodNode (Vs κ) T σ (rst x n) (rst y n) → ∀ X,
      X ⊆ funcs n (Vs κ) → (X ∈ app ν n ↔ lam n (fun _ => n) ∈ X) := fun {n} hn h1 X hX => by
    have h2 := app_sUnion_dom_mem (hy.rst_mem_FinSeq hn) ((hd hx hn).trans (hd hy hn).symm)
    have h3 := mem_nodeMeas_of_not (X := X) hκ hσ h2 h1 (by rwa [hd hx hn])
    rwa [hd hx hn, ← hν n hn] at h3
  have h1 : ¬ GoodNode (Vs κ) T σ (rst x (succ k)) (rst y (succ k)) := fun h1 =>
    hcon fun i hi => by
      rw [hd hx hk] at hi
      have h2 := h1 i (by rw [hd hx hsk]; exact hkk i hi)
      rw [rst_rst (succ_subset_of_mem hsk (hkk i hi)), hy.app_rst hsub (hkk i hi)] at h2
      rwa [rst_rst (succ_subset_of_mem hk hi), hy.app_rst (mem_omega_subset hk) hi]
  have h0 : ∅ ∈ k := (isOrd_empty.mem_or_subset (isOrd_of_mem_omega hk)).resolve_right fun h2 =>
    hcon fun i hi => by rw [hd hx hk] at hi; exact (notMem_empty i (h2 i hi)).elim
  have h2 := (h.2 k (succ k) hsk (by simp) (upair (lam k fun _ => k) (lam k fun _ => k))
    (fun u hu => by
      rw [mem_upair, or_self] at hu; exact hu ▸ lam_const_mem_funcs hZ hk)).1
    ((hmem hk hcon _ fun u hu => by
      rw [mem_upair, or_self] at hu; exact hu ▸ lam_const_mem_funcs hZ hk).2 (by simp))
  have h3 := ((mem_sep).1 ((hmem hsk h1 _ fun u hu => ((mem_sep).1 hu).1).1 h2)).2
  rw [mem_upair, or_self] at h3
  have h4 := congrArg (app · ∅) h3
  rw [(isFn_lam _).app_rst hkk h0, app_lam (hkk _ h0), app_lam h0] at h4
  have h5 : k ∈ succ k := mem_succ.2 (.inr rfl)
  rw [h4] at h5
  exact mem_irrefl k h5

/-- **A weakly homogeneous system from countably many measures.** -/
theorem isWHomSuslin_of_goodMeas (hκ : IsLim κ) (hω : omega ∈ κ) (hT : IsTreeOn T Y)
    (hAR : A ⊆ Rl V) (hTA : proj T Y ⊆ A) (hσ : IsFunc σ omega (cms κ (Vs κ)))
    (hA : ∀ x, x ∈ A → ∃ e, IsFunc e omega omega ∧
      GoodMeas (Vs κ) T x (lam omega fun n => app σ (app e n))) : IsWHomSuslin κ A := by
  have hZ : (omega : V) ⊆ Vs κ := fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω)
  have h0 := ord_mem_Vs hκ (empty_mem_lim hκ)
  obtain ⟨μ, hμ⟩ : ∃ μ : V, ∀ s t, s ∈ FinSeq (omega : V) → t ∈ FinSeq (omega : V) →
      app μ (opair s t) = nodeMeas (Vs κ) T σ s t :=
    ⟨lam (prod (FinSeq omega) (FinSeq omega)) fun p => nodeMeas (Vs κ) T σ (pfst p) (psnd p),
      fun s t hs ht => by
        rw [app_lam (mem_prod.2 ⟨s, t, hs, ht, rfl⟩), pfst_opair, psnd_opair]⟩
  have hν : ∀ {x y : V}, IsFunc x omega omega → IsFunc y omega omega → ∀ k, k ∈ (omega : V) →
      app (lam omega fun i => app μ (opair (rst x i) (rst y i))) k =
        nodeMeas (Vs κ) T σ (rst x k) (rst y k) := fun hx hy k hk => by
    rw [app_lam hk, hμ _ _ (hx.rst_mem_FinSeq hk) (hy.rst_mem_FinSeq hk)]
  have hd : ∀ {z n : V}, IsFunc z omega omega → n ∈ (omega : V) → dom (rst z n) = n :=
    fun hz hn => (hz.rst (mem_omega_subset hn)).dom_eq
  refine ⟨hAR, Vs κ, μ, fun s t hs ht hd => ?_, fun x hx => ⟨fun hxA => ?_, ?_⟩⟩
  · rw [hμ s t hs ht]
    exact isComplUF_nodeMeas hκ hω hZ hσ hs ht hd
  · obtain ⟨e, he, hg⟩ := hA x hxA
    have hx := mem_Rl.1 hx
    have hy := isFunc_shift he
    refine ⟨_, mem_Rl.2 hy, isMeasTower_of_cohMeas hκ hω (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk X hX => ?_) hg.1 hg.2.1⟩
    · have h1 := isComplUF_nodeMeas (T := T) hκ hω hZ hσ (hx.rst_mem_FinSeq hk)
        (hy.rst_mem_FinSeq hk) ((hd hx hk).trans (hd hy hk).symm)
      rwa [hd hx hk, ← hν hx hy k hk] at h1
    · rw [app_lam hk]; exact mem_cms.1 (hσ.app_mem (he.app_mem hk))
    · rw [hν hx hy k hk, app_lam hk]
      exact hg.mem_nodeMeas_iff hκ hω hT hσ hx he hk hX
  · rintro ⟨y, hy, ht, hc⟩
    have hx := mem_Rl.1 hx
    have hy := mem_Rl.1 hy
    have hgn := fun {k} => goodNode_of_isMeasTower (k := k) hκ hω hσ hx hy (hν hx hy) ht
    obtain ⟨f, hf, h1⟩ := hc.exists_thread (R := fun k u => k = ∅ ∨ opair (rst x k) u ∈ T)
      fun k hk => by
        rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
        · exact (ht.1 _ hk).ae_of_forall fun _ _ => .inl rfl
        · have hjj : j ∈ succ j := mem_succ.2 (.inr rfl)
          have h1 := hgn hk j (by rw [hd hx hk]; exact hjj)
          rw [rst_rst (Subset.refl _)] at h1
          have hU := mem_cms.1 (hσ.app_mem (((hy.rst_mem_FinSeq hk) |> mem_FinSeq_dom).2.app_mem
            (by rw [hd hy hk]; exact hjj)))
          rw [hν hx hy _ hk, mem_nodeMeas, hd hx hk, sUnion_succ (isOrd_of_mem_omega hj).1]
          refine ⟨fun u hu => ((mem_sep).1 hu).1, hU.up _ _ h1 (fun u hu => ?_)
            fun u hu => ((mem_sep).1 hu).1⟩
          obtain ⟨h2, h3⟩ := (mem_sep).1 hu
          obtain ⟨m, hm, h4, h5⟩ := hT.exists_of_mem h3
          obtain rfl : succ j = m := by rw [← hd hx hk, h4.dom_eq]
          obtain ⟨m, -, h6⟩ := mem_FinSeq.1 (mem_FinSeq_Vs hκ (mem_FinSeq.2 ⟨_, hk, h5⟩) h2)
          obtain rfl : succ j = m := by rw [← h5.dom_eq, h6.dom_eq]
          have h7 : rst u (dom (rst x (succ j))) = u := by rw [hd hx hk, h6.rst_self]
          have h8 : nodeMap (Vs κ) T σ (rst x (succ j)) (rst y (succ j)) u = u := by
            rw [nodeMap_of (hgn hk) (by rw [h7, hd hx hk]; exact mem_funcs.2 h6), h7]
          exact (mem_sep).2 ⟨h2, by rw [h8]; exact (mem_sep).2 ⟨mem_funcs.2 h6, .inr h3⟩⟩
    have h2 : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst f k) ∈ T := fun k hk => by
      have h3 := (h1 _ (succ_mem_omega hk)).resolve_left (nonempty_iff.2 ⟨k, by simp⟩)
      have h4 := hT.2 _ _ k h3 hk
      have hkk : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
      rwa [rst_rst hkk, rst_rst hkk] at h4
    refine hTA x (mem_proj.2 ⟨hx, f, hf.isFn.isFunc fun i hi => ?_, h2⟩)
    obtain ⟨m, hm, h3, h4⟩ := hT.exists_of_mem (h2 _ (succ_mem_omega hi))
    obtain rfl : succ i = m := by rw [← hd hx (succ_mem_omega hi), h3.dom_eq]
    have h5 := h4.app_mem (mem_succ.2 (.inr rfl))
    rwa [hf.app_rst (mem_omega_subset (succ_mem_omega hi)) (mem_succ.2 (.inr rfl))] at h5

/-- **The measures of a branch.** The ultrafilters that the restrictions of a branch `g` of `T` over
`x` generate are a good sequence of measures. -/
theorem _root_.SetModel.StrongEmb.goodMeas_of_branch {g l₀ l μ N j : V} (h : StrongEmb T κ l μ N j)
    (hl : IsLim l) (hωl : omega ∈ l) (hl₀ : l₀ ∈ l) (hx : IsFunc x omega omega)
    (hg : IsFunc g omega l₀)
    (hT : ∀ n, n ∈ (omega : V) → opair (rst x n) (rst g n) ∈ T) :
    (∀ n, n ∈ (omega : V) → app (lam (Vs l) (der j (Vs κ))) (rst g n) ∈ cms κ (Vs κ)) ∧
      GoodMeas (Vs κ) T x (lam omega fun n => app (lam (Vs l) (der j (Vs κ))) (rst g n)) := by
  obtain ⟨h1, h2, h3⟩ := h.good_of_branch hl hωl hl₀ hx hg hT
  refine ⟨h1, h2, fun n hn m hm X hX => ?_, fun n hn => by rw [app_lam hn]; exact h3 n hn⟩
  have hmω := mem_omega_subset hn m hm
  have := h.isZT
  have hgl : ∀ {n}, n ∈ (omega : V) → rst g n ∈ Vs l := fun {n} hn =>
    isTrans_mem_Vs hl (hg.rst (mem_omega_subset hn)).1
      (prod_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hn hωl)) (ord_mem_Vs hl hl₀))
  have hnκ : ∀ {n}, n ∈ (omega : V) → n ∈ Vs κ := fun hn => ord_mem_Vs h.lim (h.omega_sub _ hn)
  rw [app_lam hmω, app_lam (hgl hmω), mem_der] at hX
  rw [app_lam hn, app_lam (hgl hn), mem_der]
  have hsub : sep (Vs κ) (fun u => rst u m ∈ X) ⊆ Vs κ := fun u hu => ((mem_sep).1 hu).1
  refine ⟨hsub, ?_⟩
  have h4 := (h.emb.d0_iff h.isTrans_Vs h.trans
    (P := fun _ c => ∀ u, u ∈ c 0 → ∀ w, w ∈ c 1 → IsFn u (c 2) → IsFn w (c 3) →
      (∀ p, p ∈ w → p ∈ u) → u ∈ c 4) (by prove_d0)
    ![Vs κ, X, n, m, sep (Vs κ) fun u => rst u m ∈ X]
    (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
        exact ⟨h.Vsκ_mem, h.mem_of_subset hX.1, h.mem_of_mem (hnκ hn), h.mem_of_mem (hnκ hmω),
          h.mem_of_subset hsub, trivial⟩)).2 (fun u hu w hw hun hwm hwu =>
            (mem_sep (P := fun u => rst u m ∈ X)).2 ⟨hu, by
              have h5 := hwm.eq_rst hun ((isOrd_of_mem_omega hn).1 m hm) hwu
              subst h5; exact hw⟩)
    (rst g n) (h.Vs_sub _ (hgl hn)) (rst g m) hX.2
  exact h4 (by change IsFn (rst g n) (app j n)
               rw [h.app_eq_self (hnκ hn)]; exact (hg.rst (mem_omega_subset hn)).isFn)
    (by change IsFn (rst g m) (app j m)
        rw [h.app_eq_self (hnκ hmω)]; exact (hg.rst (mem_omega_subset hmω)).isFn)
    (rst_mono ((isOrd_of_mem_omega hn).1 m hm))

/-- **A set with a countable system is weakly homogeneously Suslin**: for the set `S` of the
`κ`-complete ultrafilters on `V_κ`, the measures of the branches of `T` belong to a countable subset
of `S`. -/
theorem isWHomSuslinLt_of_witBP {δ : V} (hδ : HasStrongEmb δ) (hAR : A ⊆ Rl V)
    (hA : ∀ τ, τ ∈ NameSpace.nms (condQ δ) (towerRel (condQ δ)) →
      ∃ U N, NameSpace.WitBP (condQ δ) (towerRel (condQ δ)) τ A U N) : IsWHomSuslinLt δ A := by
  intro α hα _
  have hlδ : IsLim δ := hδ.1.1.1
  have hδO := hlδ.1
  obtain ⟨T, hT, hTA, hsys⟩ := exists_countable_system_of_witBP hδ hAR hA
  obtain ⟨κ, hκ, hακ, hemb⟩ := hδ.2 T α hα
  obtain ⟨μ₀, N₀, j₀, h₀⟩ := hemb ∅ (empty_mem_lim hlδ)
  have h0 := ord_mem_Vs h₀.lim (empty_mem_lim h₀.lim)
  refine IsWHomSuslin.mono (κ' := κ) ?_ (h₀.lim.1.1 α hακ)
  by_cases hAe : ∀ x, x ∉ A
  · -- every sequence of measures represents the empty set
    exact isWHomSuslin_of_goodMeas h₀.lim h₀.omega_mem hT hAR hTA
      (σ := lam omega fun _ => sep (power (Vs κ)) fun X => ∅ ∈ X)
      ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact mem_cms.2 (isCM_pr h0))
      fun x hx => (hAe x hx).elim
  push Not at hAe
  obtain ⟨x₀, hx₀⟩ := hAe
  obtain ⟨S, hS⟩ : ∃ S : V, S = cms κ (Vs κ) := ⟨_, rfl⟩
  have hSV : S ∈ Vs δ :=
    hS ▸ isTrans_mem_Vs hlδ (fun U hU => ((mem_sep).1 hU).1)
      (power_mem_Vs hlδ (power_mem_Vs hlδ (Vs_mem_Vs hlδ hκ)))
  obtain ⟨s, hsS, hsω, hs⟩ := hsys S (GoodMeas (Vs κ) T) (by prove_def) hSV fun l₀ hl₀ => by
    obtain ⟨l, hl, hl₁, hlr⟩ := hδ.exists_isReg (hδO.union_mem hl₀ hκ)
    have hlO := hδO.mem hl
    have h1 : l₀ ∈ l := (hδO.mem hl₀).mem_of_subset_of_mem hlO
      (fun z hz => mem_union.2 (.inl hz)) hl₁
    have h2 : κ ∈ l := h₀.lim.1.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr hz)) hl₁
    obtain ⟨μ, N, j, h⟩ := hemb l hl
    refine ⟨lam (Vs l) (der j (Vs κ)), fun x g hx hg hbr => ?_⟩
    exact hS ▸ h.goodMeas_of_branch hlr.1 (hlO.trans h₀.omega_mem h2) h1 hx hg hbr
  obtain ⟨h₁, hh₁, -⟩ := hs x₀ hx₀
  obtain ⟨σ, hσ, hσs, hσ'⟩ := exists_enum_omega (app h₁ ∅) hsω
  refine isWHomSuslin_of_goodMeas h₀.lim h₀.omega_mem hT hAR hTA (hσ.isFunc fun k hk =>
    hS ▸ hsS _ ((hσs k hk).elim id fun h => h ▸ hh₁.app_mem empty_mem_omega)) fun x hx => ?_
  obtain ⟨h, hh, hg⟩ := hs x hx
  obtain ⟨e, he, he'⟩ :=
    exists_fn (R := fun n k => k ∈ (omega : V) ∧ app σ k = app h n) omega fun n hn =>
      hσ' _ (hh.app_mem hn)
  refine ⟨e, he.isFunc fun n hn => (he' n hn).1, ?_⟩
  rwa [show lam omega (fun n => app σ (app e n)) = h from (isFn_lam _).ext hh.isFn fun n hn => by
    rw [app_lam hn]; exact (he' n hn).2]

/-- **Theorem of Woodin.** Trees that project to complements after forcing with the countable tower
of a Woodin cardinal `δ` have `<δ`-weakly homogeneously Suslin projections. -/
theorem isWHomSuslinLt_of_complProj [Countable V] {δ : V} (hδ : IsWoodin δ)
    {h : Suits (some omega) δ} {S T γ : V} (hγ : IsOrd γ) (hS : IsTreeOn S γ) (hT : IsTreeOn T γ)
    (hc : ComplProj (towF (some omega) δ h) S T γ) : IsWHomSuslinLt δ (proj S γ) := by
  refine isWHomSuslinLt_of_witBP hδ.hasStrongEmb (fun x hx => ((mem_sep).1 hx).1) fun τ hτ => ?_
  exact exists_witBP_of_complProj (ℙ := towerQ δ h.lim) hS hT
    (hc.of_extIn hγ hS hT (isDenseEmb_towF_towerQ h).forcEquiv.symm.extIn) (NameSpace.mem_nms.1 hτ)

end ZFC

end Larson2012
