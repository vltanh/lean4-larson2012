module

public import Larson2012.External.Martin.IteratedMeasures
public import Larson2012.Basic.HomogeneousSets.Bridges

/-!
# Coanalytic sets are homogeneously Suslin

* D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970), 287–291.
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 4.

Martin proves the determinacy of analytic games. The use of the Brouwer–Kleene order and of the
ordinals below `κ` is his. The division of the proof into this theorem and the determinacy of the
homogeneously Suslin sets (`Larson2012.External.Martin.HomogeneousGames`) is that of Neeman's
Section 4. The definition of homogeneous trees is due independently to Kechris and Martin.

* `isHomSuslin_of_isCoanalytic`: if `κ` is a measurable cardinal, then every coanalytic set is
  `κ`-homogeneously Suslin.

Let `A = ω^ω ∖ p[T]` for a tree `T` on `ω × ω`. For a real `x` the tree `T_x` of the `t` with
`(x ↾ |t|, t) ∈ T` has no branch if and only if the Brouwer–Kleene order of `T_x` is a well-order.
An enumeration `D` of `ω^{<ω}` that takes each value infinitely often carries this order over to an
order `cOrd T D x` of `ω`, whose restriction to `n < ω` depends only on `x ↾ n`. The measure `μ_s`
is the iterated measure along `cOrd T D s` on `κ^{|s|}`.

* If `x ∈ A`, then the order of `ω` for `x` is a well-order, and there are threads through the
  sets of the measures `μ_{x ↾ n}`.
* If `x ∉ A`, then the order for `x` has an infinite descending sequence, and a thread through the
  sets of the order-preserving functions would be a descending sequence of ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {T D s x k l m i N Q : V} {n : ℕ}

open Classical in
/-- The node of `k`: the sequence `D(k)` if it has length at most `k` and belongs to `T_s`, or `∅`.
-/
noncomputable def cNode (T D s k : V) : V :=
  if dom (app D k) ⊆ k ∧ opair (rst s (dom (app D k))) (app D k) ∈ T then app D k else ∅

@[defn] protected theorem DT.cNode {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => cNode (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  classical
  unfold Larson2012.cNode
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

theorem cNode_of (h : dom (app D k) ⊆ k) (h' : opair (rst s (dom (app D k))) (app D k) ∈ T) :
    cNode T D s k = app D k := by classical exact ite_eq_left ⟨h, h'⟩

/-- A node is empty or belongs to `T_s`. -/
theorem cNode_cases (T D s k : V) : cNode T D s k = ∅ ∨
    dom (cNode T D s k) ⊆ k ∧ opair (rst s (dom (cNode T D s k))) (cNode T D s k) ∈ T := by
  classical
  by_cases h : dom (app D k) ⊆ k ∧ opair (rst s (dom (app D k))) (app D k) ∈ T
  · rw [cNode_of h.1 h.2]; exact .inr h
  · exact .inl (ite_eq_right h)

/-- The node of `k` depends only on `s ↾ m` for `k ≤ m`. -/
theorem cNode_rst (h : k ⊆ m) : cNode T D (rst s m) k = cNode T D s k := by
  classical
  unfold cNode
  refine if_congr (and_congr_right fun h1 => ?_) rfl rfl
  rw [rst_rst (Subset.trans h1 h)]

theorem cNode_mem_FinSeq (hT : IsTreeOn T omega) : cNode T D s k ∈ FinSeq (omega : V) := by
  rcases cNode_cases T D s k with h | h
  · rw [h]; exact empty_mem_FinSeq _
  · obtain ⟨j, hj, -, h1⟩ := hT.exists_of_mem h.2
    exact mem_FinSeq.2 ⟨j, hj, h1⟩

/-- The order of the natural numbers that is given by the Brouwer–Kleene order of the nodes, and by
the order of `ω` for equal nodes. -/
noncomputable def cOrd (T D s : V) : V := sep (prod omega omega) fun p =>
  opair (cNode T D s (pfst p)) (cNode T D s (psnd p)) ∈ kbR (memR omega) (omega : V) ∨
    (cNode T D s (pfst p) = cNode T D s (psnd p) ∧ pfst p ∈ psnd p)

@[defn] protected theorem DT.cOrd {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => cOrd (f₁ c) (f₂ c) (f₃ c) := by unfold Larson2012.cOrd; prove_def

theorem opair_mem_cOrd : opair k l ∈ cOrd T D s ↔ (k ∈ (omega : V) ∧ l ∈ (omega : V)) ∧
    (opair (cNode T D s k) (cNode T D s l) ∈ kbR (memR omega) (omega : V) ∨
      (cNode T D s k = cNode T D s l ∧ k ∈ l)) := by
  rw [cOrd, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- The order of the numbers below `m` depends only on `s ↾ m`. -/
theorem opair_mem_cOrd_rst (hm : m ∈ (omega : V)) (hk : k ∈ m) (hl : l ∈ m) :
    opair k l ∈ cOrd T D (rst s m) ↔ opair k l ∈ cOrd T D s := by
  have h1 := (isOrd_of_mem_omega hm).1
  rw [opair_mem_cOrd, opair_mem_cOrd, cNode_rst (h1 k hk), cNode_rst (h1 l hl)]

/-- The order is a well-order of `Q` if the nodes of the elements of `Q` are well-ordered. -/
theorem isWellOn_cOrd (hQ : Q ⊆ omega) (hN : IsWellOn (kbR (memR omega) omega) N)
    (h : ∀ k, k ∈ Q → cNode T D s k ∈ N) : IsWellOn (cOrd T D s) Q := by
  refine (isWellOn_lexR hN (isWellOn_memR isOrd_omega)).of_inj
    (F := fun k => opair (cNode T D s k) k) (fun k hk => opair_mem_prod.2 ⟨h k hk, hQ k hk⟩)
    (fun k l _ _ e => (opair_inj.1 e).2) fun k l hk hl => ?_
  rw [opair_mem_cOrd, opair_mem_lexR, opair_mem_memR]
  simp only [hQ k hk, hQ l hl, h k hk, h l hl, true_and]

/-- The order is a well-order of every natural number. -/
theorem isWellOn_cOrd_of_mem (hT : IsTreeOn T omega) (hm : m ∈ (omega : V)) :
    IsWellOn (cOrd T D s) m := by
  have h1 : ∀ z, z ∈ repl m (cNode T D s) ↔ ∃ k, k ∈ m ∧ z = cNode T D s k := fun z =>
    mem_repl (by prove_def)
  refine isWellOn_cOrd (N := repl m (cNode T D s)) (mem_omega_subset hm)
    (isWellOn_kbR_of_bounded (isWellOn_memR isOrd_omega) (fun z hz => ?_) hm fun z hz => ?_)
      fun k hk => (h1 _).2 ⟨k, hk, rfl⟩
  · obtain ⟨k, -, rfl⟩ := (h1 z).1 hz
    exact cNode_mem_FinSeq hT
  · obtain ⟨k, hk, rfl⟩ := (h1 z).1 hz
    rcases cNode_cases T D s k with h | h
    · rw [h, dom_empty]; exact fun z hz => (notMem_empty z hz).elim
    · exact Subset.trans h.1 ((isOrd_of_mem_omega hm).1 k hk)

/-- If `x` is not in the projection of `T`, then the order for `x` is a well-order of `ω`. -/
theorem isWellOn_cOrd_omega (hT : IsTreeOn T omega) (hx : IsFunc x omega omega)
    (hxT : x ∉ proj T omega) : IsWellOn (cOrd T D x) omega := by
  have h1 : ∀ z, z ∈ repl omega (cNode T D x) ↔ ∃ k, k ∈ (omega : V) ∧ z = cNode T D x k :=
    fun z => mem_repl (by prove_def)
  refine isWellOn_cOrd (N := repl omega (cNode T D x)) (Subset.refl _)
    (isWellOn_kbR (isWellOn_memR isOrd_omega) (fun z hz => ?_) ?_)
      fun k hk => (h1 _).2 ⟨k, hk, rfl⟩
  · obtain ⟨k, -, rfl⟩ := (h1 z).1 hz
    exact cNode_mem_FinSeq hT
  rintro ⟨y, hy, h2⟩
  refine hxT (mem_proj.2 ⟨hx, y, hy, fun n hn => ?_⟩)
  obtain ⟨z, hz, h3, h4⟩ := h2 _ (succ_mem_omega hn)
  obtain ⟨k, -, rfl⟩ := (h1 z).1 hz
  have hns : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  rcases cNode_cases T D x k with h5 | ⟨-, h5⟩
  · rw [h5, dom_empty] at h3
    exact (notMem_empty n (h3 n (by simp))).elim
  · have h6 := hT.2 _ _ n h5 hn
    have h7 := congrArg (fun u => rst u n) h4
    simp only [rst_rst hns] at h7
    rwa [rst_rst (Subset.trans hns h3), h7] at h6

end ZF

variable [IsZFC V] {κ A : V}

/-- **Martin's theorem on coanalytic sets.** If `κ` is a measurable cardinal, then coanalytic sets
are `κ`-homogeneously Suslin. -/
theorem isHomSuslin_of_isCoanalytic (hκ : IsMeasurable κ) (hA : IsCoanalytic A) :
    IsHomSuslin κ A := by
  obtain ⟨T, hT, rfl⟩ := hA
  obtain ⟨U, hU⟩ := isMeasurable_iff.1 hκ
  have hωκ := hU.omega_subset
  obtain ⟨D, -, hD⟩ := exists_enum_inf (FinSeq_leC (.refl (omega : V)))
  let μ : V := lam (FinSeq omega) fun s => itMeas U κ (cOrd T D s) (dom s)
  have hμ : ∀ s, s ∈ FinSeq (omega : V) → app μ s = itMeas U κ (cOrd T D s) (dom s) :=
    fun s hs => app_lam hs
  refine ⟨fun z hz => (mem_sdiff.1 hz).1, κ, μ, fun s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨hd, -⟩ := mem_FinSeq_dom hs
    rw [hμ s hs]
    exact isComplUF_itMeas (isWellOn_cOrd_of_mem hT hd) hd hU.compl
  have hx' := mem_Rl.1 hx
  have ha : ∀ n, n ∈ (omega : V) → app (lam omega fun i => app μ (rst x i)) n =
      itMeas U κ (cOrd T D (rst x n)) n := fun n hn => by
    rw [app_lam hn, hμ _ (hx'.rst_mem_FinSeq hn), (hx'.rst (mem_omega_subset hn)).dom_eq]
  have hUn : ∀ n, n ∈ (omega : V) →
      IsComplUF (itMeas U κ (cOrd T D (rst x n)) n) κ (funcs n κ) := fun n hn =>
    isComplUF_itMeas (isWellOn_cOrd_of_mem hT hn) hn hU.compl
  have hlift : ∀ i j, j ∈ (omega : V) → i ∈ j → ∀ B, B ∈ itMeas U κ (cOrd T D (rst x i)) i →
      sep (funcs j κ) (fun σ => rst σ i ∈ B) ∈ itMeas U κ (cOrd T D (rst x j)) j :=
    fun i j hj hi B hB => by
      have hiω := mem_omega_subset hj i hi
      have hij := (isOrd_of_mem_omega hj).1 i hi
      refine itMeas_lift (mem_omega_subset hj) hij (fun k l hk hl => ?_) hB
      rw [opair_mem_cOrd_rst hiω hl hk, opair_mem_cOrd_rst hj (hij l hl) (hij k hk)]
  have htow : IsMeasTower κ (lam omega fun i => app μ (rst x i)) := by
    refine ⟨fun n hn => by rw [ha n hn]; exact (hUn n hn).of_subset hωκ, fun i j hj hi B hB => ?_⟩
    have hiω := mem_omega_subset hj i hi
    rw [ha j hj, ha i hiω]
    refine ⟨hlift i j hj hi B, fun h1 => ((hUn i hiω).ultra B hB).resolve_right fun h2 => ?_⟩
    obtain ⟨σ, -, h3, h4⟩ := (hUn j hj).exists_of_ae ((hUn j hj).ae_and hωκ h1
      (hlift i j hj hi _ h2))
    exact (mem_sdiff.1 h4).2 h3
  refine Iff.trans ⟨fun hxT B hB => ?_, fun hc => mem_sdiff.2 ⟨hx, fun hxT => ?_⟩⟩
    (and_iff_right htow).symm
  · have h1 : ∀ n, n ∈ (omega : V) → app (lam omega fun n => cOrd T D (rst x n)) n =
        cOrd T D (rst x n) := fun n hn => app_lam hn
    refine exists_thread_itMeas (R' := lam omega fun n => cOrd T D (rst x n))
      (isWellOn_cOrd_omega (D := D) hT hx' (mem_sdiff.1 hxT).2) hU.compl hU.omega_mem
        (fun n hn k l hk hl => ?_) fun n hn => ?_
    · rw [h1 n hn]; exact opair_mem_cOrd_rst hn hl hk
    · rw [h1 n hn, ← ha n hn]; exact hB n hn
  · obtain ⟨-, y, hy, h1⟩ := mem_proj.1 hxT
    -- numbers with the nodes `y ↾ n`
    obtain ⟨q, -, hq⟩ := exists_fn (R := fun n k => k ∈ (omega : V) ∧ cNode T D x k = rst y n)
        omega fun n hn => by
      obtain ⟨k, hk, h2, h3⟩ := hD _ (hy.rst_mem_FinSeq hn) n hn
      have h4 : dom (app D k) = n := by rw [h3]; exact (hy.rst (mem_omega_subset hn)).dom_eq
      exact ⟨k, hk, by rw [cNode_of (by rwa [h4]) (by rw [h4, h3]; exact h1 n hn), h3]⟩
    obtain ⟨v, hv, h2⟩ := hc.exists_thread (R := fun n v => ∀ k l, k ∈ n → l ∈ n →
        opair l k ∈ cOrd T D (rst x n) → app v l ∈ app v k) fun n hn => by
      rw [ha n hn]; exact itMeas_increasing hU (mem_omega_subset hn)
    have h3 : ∀ k l, k ∈ (omega : V) → l ∈ (omega : V) → opair l k ∈ cOrd T D x →
        app v l ∈ app v k := fun k l hk hl hlk => by
      obtain ⟨N, hN, h4, h5⟩ := exists_omega_max (succ_mem_omega hk) hl
      have h6 : k ∈ N := h4 k (by simp)
      have h7 := h2 N hN k l h6 h5 ((opair_mem_cOrd_rst hN h5 h6).2 hlk)
      rwa [hv.app_rst (mem_omega_subset hN) h5, hv.app_rst (mem_omega_subset hN) h6] at h7
    refine not_descending_from (F := fun n => app v (app q n)) (by prove_def) empty_mem_omega
      fun n hn _ => ?_
    have hn' := succ_mem_omega hn
    refine h3 _ _ (hq n hn).1 (hq _ hn').1 (opair_mem_cOrd.2 ⟨⟨(hq _ hn').1, (hq n hn).1⟩, .inl ?_⟩)
    rw [(hq n hn).2, (hq _ hn').2]
    have hns : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
    exact opair_mem_kbR.2 ⟨hy.rst_mem_FinSeq hn', hy.rst_mem_FinSeq hn, n,
      by rw [(hy.rst (mem_omega_subset hn')).dom_eq]; simp,
      by rw [rst_rst hns, rst_rst (Subset.refl n)],
      .inl (hy.rst (mem_omega_subset hn)).dom_eq.symm⟩

end Larson2012
