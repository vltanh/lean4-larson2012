module

public import Larson2012.HomogeneousSets.TowerUltrapower

/-!
# The ultrapower of a tower of measures (Section 8, 8.1 to 8.4)

* `definition8_1_zero`, `definition8_1_ultrapowers`: the measure `μ_0`, the ultrapowers
  `Ult(V, μ_i)` and their limit `Ult(V, μ̄)`, with the embeddings between them.
* `CtblComplete.exists_thread`: threads through the sets that are given by a definable property.
* `exercise8_3`, `lemma8_4`: `Ult(V, μ̄)` is wellfounded if and only if the tower is countably
  complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ : V}

/-- **After Definition 8.1** (`rem:8.1-zero`). In a tower of measures, `μ_0` is the trivial
ultrafilter on `Z^0 = {∅}`. -/
theorem definition8_1_zero (h : IsMeasTower Z μ) :
    app μ ∅ = upair (upair ∅ ∅) (upair ∅ ∅) := by
  have hU := h.uf empty_mem_omega
  have h0 := funcs_empty_eq Z
  refine ext fun A => ?_
  rw [mem_upair, or_self]
  refine ⟨fun hA => ?_, fun hA => hA ▸ h0 ▸ hU.univ_mem⟩
  have h1 := hU.subset A hA
  rw [h0] at h1
  obtain ⟨a, ha⟩ := hU.nonempty_of_mem hA
  refine Subset.antisymm h1 fun z hz => ?_
  rw [mem_upair, or_self] at hz
  have h2 := h1 a ha
  rw [mem_upair, or_self] at h2
  exact hz ▸ h2 ▸ ha

/-- **After Definition 8.1** (`rem:8.1-ultrapowers`). A tower of measures gives the elementary
embeddings `j_i : V → Ult(V, μ_i)`, elementary factor embeddings
`k_{i,l} : Ult(V, μ_i) → Ult(V, μ_l)` for `i ≤ l < ω`, with `k_{i,l}([f]) = [f']` for
`f'(σ) = f(σ ↾ i)`, and their direct limit `Ult(V, μ̄)`, with elementary embeddings
`k_i : Ult(V, μ_i) → Ult(V, μ̄)` for which `k_i([f]) = [f]`. The maps commute, and every element of
the limit is in the range of some `k_i`. -/
theorem definition8_1_ultrapowers (h : IsMeasTower Z μ) :
    ∃ (M : V → Type u) (_ : ∀ i, L.Structure (M i)) (c : ∀ i, V → M i) (N : Type u)
      (_ : L.Structure N) (d : V → V → N) (j : ∀ i, i ∈ (omega : V) → V ↪ₑ[L] M i)
      (j' : V ↪ₑ[L] N) (k : ∀ i l, i ∈ (omega : V) → l ∈ (omega : V) → i ⊆ l → M i ↪ₑ[L] M l)
      (k' : ∀ i, i ∈ (omega : V) → M i ↪ₑ[L] N),
      (∀ i, i ∈ (omega : V) → IsUlt (funcs i Z) (app μ i) (M i) (c i)) ∧ IsTowerUlt Z μ N d ∧
      (∀ i hi x, j i hi x = c i (lam (funcs i Z) fun _ => x)) ∧
      (∀ i hi x, j' x = k' i hi (j i hi x)) ∧
      (∀ i l hi hl hil f, IsFn f (funcs i Z) →
        k i l hi hl hil (c i f) = c l (lam (funcs l Z) fun σ => app f (rst σ i))) ∧
      (∀ i hi f, IsFn f (funcs i Z) → k' i hi (c i f) = d i f) ∧
      (∀ i l hi hl hil u, k' l hl (k i l hi hl hil u) = k' i hi u) ∧
      ∀ u, ∃ i hi v, u = k' i hi v := by
  have hI : ∀ i : V, ∃ l, (i ∈ (omega : V) → l = i) ∧ l ∈ (omega : V) := fun i => by
    by_cases hi : i ∈ (omega : V)
    · exact ⟨i, fun _ => rfl, hi⟩
    · exact ⟨∅, fun h => (hi h).elim, empty_mem_omega⟩
  have hN : ∃ l : V, True ∧ l ∈ (omega : V) := ⟨∅, trivial, empty_mem_omega⟩
  let M : V → Type u := fun i => TUlt h fun l => i ∈ (omega : V) → l = i
  let N : Type u := TUlt h fun _ => True
  let c : ∀ i, V → M i := fun i => tcl h (hI i) i
  let d : V → V → N := tcl h hN
  have hcs : ∀ {i} (_ : i ∈ (omega : V)) (u : M i), ∃ f, IsFn f (funcs i Z) ∧ u = c i f :=
    fun {i} hi u => by
      obtain ⟨l, f, hl, -, hf, rfl⟩ := exists_tcl (hI i) u
      obtain rfl := hl hi
      exact ⟨f, hf, rfl⟩
  let k' : ∀ i, i ∈ (omega : V) → M i ↪ₑ[L] N := fun i _ => tEmb h (hI i) fun _ _ => trivial
  have hk' : ∀ {i f} (hi : i ∈ (omega : V)), IsFn f (funcs i Z) → k' i hi (c i f) = d i f :=
    fun hi hf => tEmb_tcl _ (fun _ => rfl) hi hf
  have hk : ∀ i l (hi : i ∈ (omega : V)) (hl : l ∈ (omega : V)), i ⊆ l → ∀ u : M i,
      ∃ v : M l, k' l hl v = k' i hi u := fun i l hi hl hil u => by
    obtain ⟨f, hf, rfl⟩ := hcs hi u
    exact ⟨_, (hk' hl (isFn_lam _)).trans ((tcl_lift trivial hi hf trivial hl hil).trans
      (hk' hi hf).symm)⟩
  let k : ∀ i l, i ∈ (omega : V) → l ∈ (omega : V) → i ⊆ l → M i ↪ₑ[L] M l :=
    fun i l hi hl hil => elemOf (fun u => (hk i l hi hl hil u).choose) fun _ φ x => by
      rw [← realize_emb (k' l hl), ← realize_emb (k' i hi)]
      simp only [fun m => (hk i l hi hl hil (x m)).choose_spec]
  have hkk : ∀ i l hi hl hil u, k' l hl (k i l hi hl hil u) = k' i hi u :=
    fun i l hi hl hil u => (hk i l hi hl hil u).choose_spec
  have hself : ∀ {i f g} {R : V → V → Prop}, i ∈ (omega : V) →
      (DP fun v : Fin 2 → V => R (v 0) (v 1)) → sep (funcs i Z) (fun σ => R (app f (rst σ i))
        (app g (rst σ i))) = sep (funcs i Z) fun σ => R (app f σ) (app g σ) :=
      fun {i f g R} hi hR => ext fun σ => by
    have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
      fun hf hg => hR.comp₂ hf hg
    rw [mem_sep, mem_sep]
    exact and_congr_right fun hσ => by rw [(mem_funcs.1 hσ).rst_self]
  have hr := Subset.refl (V := V)
  refine ⟨M, fun i => inferInstance, c, N, inferInstance, d,
    fun i hi => jEmb h (fun _ => rfl) hi, jEmb h trivial empty_mem_omega, k, k',
    fun i hi => ⟨fun u => hcs hi u, fun f g hf hg => ?_, fun f g hf hg => ?_⟩,
    ⟨fun u => ?_, fun i j f g hi hj hf hg => ?_, fun i j f g hi hj hf hg => ?_⟩,
    fun i hi x => jEmb_eq_tcl _ hi x, fun i hi x => ?_, fun i l hi hl hil f hf => ?_,
    fun i hi f hf => hk' hi hf, hkk, fun u => ?_⟩
  · rw [← hself hi (by prove_def)]
    exact (tcl_iff (fun _ => rfl) hi hf (fun _ => rfl) hi hg hi (hr i) (hr i)).1
  · rw [← hself (R := fun x y => x = y) hi (by prove_def)]
    exact (tcl_iff (fun _ => rfl) hi hf (fun _ => rfl) hi hg hi (hr i) (hr i)).2
  · obtain ⟨i, f, -, hi, hf, h1⟩ := exists_tcl hN u
    exact ⟨i, f, hi, hf, h1⟩
  · exact (tcl_iff trivial hi hf trivial hj hg (omega_union_mem hi hj) (left_subset_union i j)
      (right_subset_union i j)).1
  · exact (tcl_iff trivial hi hf trivial hj hg (omega_union_mem hi hj) (left_subset_union i j)
      (right_subset_union i j)).2
  · have h0 : ∅ ⊆ i := fun z hz => (notMem_empty z hz).elim
    have h1 : ∀ σ, σ ∈ funcs i Z → app (lam (funcs ∅ Z) fun _ => x) (rst σ ∅) = x :=
      fun σ hσ => app_lam (F := fun _ => x) (funcs_rst hσ h0)
    refine Eq.trans ?_ ((congrArg (k' i hi) (jEmb_eq_tcl (hI := hI i) (fun _ => rfl) hi x)).trans
      (hk' hi (isFn_lam _))).symm
    refine (jEmb_eq_tcl trivial empty_mem_omega x).trans ((tcl_lift trivial empty_mem_omega
      (isFn_lam _) trivial hi h0).symm.trans (congrArg (d i) (lam_congr h1)))
  · refine (k' l hl).injective ((hkk i l hi hl hil _).trans ?_)
    exact (hk' hi hf).trans ((tcl_lift trivial hi hf trivial hl hil).symm.trans
      (hk' hl (isFn_lam _)).symm)
  · obtain ⟨i, f, -, hi, hf, rfl⟩ := exists_tcl hN u
    exact ⟨i, hi, c i f, (hk' hi hf).symm⟩

/-- A thread through the sets of the finite sequences with the property `R k`, for a countably
complete tower. -/
theorem CtblComplete.exists_thread (hc : CtblComplete Z μ) {R : V → V → Prop}
    (h : ∀ k, k ∈ (omega : V) → sep (funcs k Z) (R k) ∈ app μ k)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ σ, IsFunc σ omega Z ∧ ∀ k, k ∈ (omega : V) → R k (rst σ k) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => hR.comp₂ hf hg
  obtain ⟨σ, hσ, h1⟩ := hc (lam omega fun k => sep (funcs k Z) (R k)) fun k hk => by
    rw [app_lam hk]; exact h k hk
  refine ⟨σ, hσ, fun k hk => ?_⟩
  have h2 := h1 k hk
  rw [app_lam hk] at h2
  exact ((mem_sep).1 h2).2

/-- The ultrapower by a countably complete ultrafilter is wellfounded. -/
theorem IsComplUF.ultWF {ω₁ U S : V} (h1 : IsOmega1 ω₁) (hU : IsComplUF U ω₁ S) : UltWF S U := by
  rintro ⟨f, -, -, h2⟩
  have hω : omega ∈ ω₁ := (h1.2 _).2 ⟨isOrd_omega, .refl _⟩
  obtain ⟨s, -, h3⟩ := hU.exists_of_ae (hU.ball (I := omega)
    (R := fun k s => app (app f (succ k)) s ∈ app (app f k) s) ⟨_, hω, .refl _⟩ h2)
  exact not_descending_from (F := fun k => app (app f k) s) (by prove_def) empty_mem_omega
    fun k hk _ => h3 k hk

/-- The measures of a countably complete tower are countably complete. If the intersection `D` of
the sets `A_n ∈ μ_i` is not in `μ_i`, then a thread `σ` with `σ ↾ i ∉ D` and `σ ↾ i ∈ A_n` for all
`n < ω` is a contradiction. -/
theorem IsMeasTower.isComplUF_omega1 {ω₁ i : V} (h1 : IsOmega1 ω₁) (h : IsMeasTower Z μ)
    (hc : CtblComplete Z μ) (hi : i ∈ (omega : V)) : IsComplUF (app μ i) ω₁ (funcs i Z) := by
  have hU := h.uf hi
  refine ⟨hU.subset, hU.empty_notMem, hU.mono, hU.ultra, fun γ f hγ hf => ?_⟩
  refine (hU.ae_or_not _).resolve_right fun h2 => ?_
  obtain ⟨e, -, -, he⟩ := exists_enum_omega ∅ ((h1.2 γ).1 hγ).2
  obtain ⟨σ, hσ, h3⟩ := hc.exists_thread (R := fun k σ => i ⊆ k →
    (¬ ∀ ξ, ξ ∈ γ → rst σ i ∈ app f ξ) ∧ ∀ n, n ∈ k → app e n ∈ γ → rst σ i ∈ app f (app e n))
      fun k hk => by
    by_cases hik : i ⊆ k
    · refine (h.uf hk).ae_mono ((h.pull_sep (P := fun τ => (¬ ∀ ξ, ξ ∈ γ → τ ∈ app f ξ) ∧
        ∀ n, n ∈ k → app e n ∈ γ → τ ∈ app f (app e n)) hk hik hi).1
          (hU.ae_and (Subset.refl _) h2 (hU.ball ⟨k, hk, .refl _⟩
            (R := fun n τ => app e n ∈ γ → τ ∈ app f (app e n)) fun n _ => ?_)))
        fun _ _ h _ => h
      by_cases hn : app e n ∈ γ
      · exact hU.mono _ _ (hf.app_mem hn) (fun τ hτ => (mem_sep).2
          ⟨hU.subset _ (hf.app_mem hn) τ hτ, fun _ => hτ⟩) fun τ hτ => ((mem_sep).1 hτ).1
      · exact hU.ae_of_forall fun _ _ h' => (hn h').elim
    · exact (h.uf hk).ae_of_forall fun _ _ h' => (hik h').elim
  have h4 := (h3 i hi (Subset.refl i)).1
  rw [rst_rst (Subset.refl i)] at h4
  refine h4 fun ξ hξ => ?_
  obtain ⟨n, hn, rfl⟩ := he ξ hξ
  have h5 := left_subset_union i (succ n)
  have h6 := (h3 _ (omega_union_mem hi (succ_mem_omega hn)) h5).2 n
    (right_subset_union i (succ n) _ (by simp)) hξ
  rwa [rst_rst h5] at h6

/-- **Exercise 8.3** (`ex:8.3`). If `⟨μ_i : i < ω⟩` is a countably complete tower of measures, then
each `μ_i` is countably complete, so that `Ult(V, μ_i)` is wellfounded, and `Ult(V, μ̄)` is
wellfounded. The first claim is `IsMeasTower.isComplUF_omega1`: if the intersection `D` of sets
`A_n ∈ μ_i` is not in `μ_i`, then a thread `σ` with `σ ↾ i ∉ D` and `σ ↾ i ∈ A_n` for all `n < ω` is
a contradiction. For the last claim, a thread through the sets on which the functions of a
descending sequence of `Ult(V, μ̄)` decrease gives a descending sequence of sets. -/
theorem exercise8_3 {ω₁ : V} (h1 : IsOmega1 ω₁) (h : IsMeasTower Z μ) (hc : CtblComplete Z μ) :
    (∀ i, i ∈ (omega : V) → IsComplUF (app μ i) ω₁ (funcs i Z) ∧ UltWF (funcs i Z) (app μ i)) ∧
      TowerWF Z μ := by
  have h2 : ∀ i, i ∈ (omega : V) → IsComplUF (app μ i) ω₁ (funcs i Z) := fun i hi =>
    h.isComplUF_omega1 h1 hc hi
  refine ⟨fun i hi => ⟨h2 i hi, (h2 i hi).ultWF h1⟩, ?_⟩
  rintro ⟨e, f, he, -, -, h3⟩
  -- a thread through the sets on which the functions decrease
  let l : V → V := fun k => app e (succ k) ∪ app e k
  have hl : ∀ k, k ∈ (omega : V) → l k ∈ (omega : V) := fun k hk =>
    omega_union_mem (he.app_mem (succ_mem_omega hk)) (he.app_mem hk)
  obtain ⟨σ, hσ, h4⟩ := hc.exists_thread (R := fun n σ => ∀ k, k ∈ n → l k ⊆ n →
    app (app f (succ k)) (rst σ (app e (succ k))) ∈ app (app f k) (rst σ (app e k))) fun n hn => by
    refine (h.uf hn).ball ⟨n, hn, .refl _⟩ (R := fun k σ => l k ⊆ n →
      app (app f (succ k)) (rst σ (app e (succ k))) ∈ app (app f k) (rst σ (app e k)))
      fun k hk => ?_
    have hk' := mem_omega_subset hn k hk
    by_cases hkn : l k ⊆ n
    · refine (h.uf hn).ae_mono ((h.pull_sep hn hkn (hl k hk')).1 (h3 k hk')) fun σ _ h5 _ => ?_
      rwa [rst_rst (left_subset_union _ _), rst_rst (right_subset_union _ _)] at h5
    · exact (h.uf hn).ae_of_forall fun _ _ h' => (hkn h').elim
  refine not_descending_from (F := fun k => app (app f k) (rst σ (app e k))) (by prove_def)
    empty_mem_omega fun k hk _ => ?_
  have h5 := left_subset_union (l k) (succ k)
  have h6 := h4 _ (omega_union_mem (hl k hk) (succ_mem_omega hk)) k
    (right_subset_union (l k) (succ k) _ (by simp)) h5
  rwa [rst_rst (Subset.trans (left_subset_union _ _) h5),
    rst_rst (Subset.trans (right_subset_union _ _) h5)] at h6

/-- **Lemma 8.4** (`lem:8.4`). If a tower of measures `⟨μ_i : i < ω⟩` is not countably complete,
then `Ult(V, μ̄)` is not wellfounded.

Let `A_i ∈ μ_i` be sets without a thread, closed under restriction. Then `T = ⋃_i A_i` is a
wellfounded tree. Let `f` be its rank function, and let `g_i : Z^i → V` agree with `f` on `A_i`. The
functions `g_i` represent a descending sequence in `Ult(V, μ̄)`.

Departure from the paper: to make the sets closed under restriction, the paper replaces `A_i` by
`⋂_{n ≥ i} {σ ↾ i : σ ∈ A_n}`. These sets need not be closed under restriction, and then `f` need
not exist. For example, let `z ∈ Z` with `{⟨z⟩} ∉ μ_1`, remove `⟨z⟩` from `A_1`, and add to `A_n`,
for all `n ≥ 2`, the `σ ∈ Z^n` with `σ(0) = z`. There is still no thread. The sets of the paper
contain all `σ ∈ Z^i` with `σ(0) = z` for `i ≥ 2`, and not `⟨z⟩`. So their union is not a tree, and
the sequences `⟨z, z, …, z⟩` of length at least `2` form an infinite chain of proper extensions in
it. Here `A_i` is replaced by the set of the `σ ∈ Z^i` with `σ ↾ j ∈ A_j` for all `j ≤ i`. This set
is in `μ_i` for every tower of measures, so that the case in which some `μ_i` is not countably
complete needs no separate treatment. -/
theorem lemma8_4 (h : IsMeasTower Z μ) (hc : ¬ CtblComplete Z μ) : ¬ TowerWF Z μ := by
  rw [CtblComplete] at hc
  push Not at hc
  obtain ⟨A, hA, hcon⟩ := hc
  -- the sets that are closed under restriction
  let B : V := lam omega fun i => sep (funcs i Z) fun σ => ∀ j, j ∈ succ i → rst σ j ∈ app A j
  have hB : ∀ {i σ}, i ∈ (omega : V) →
      (σ ∈ app B i ↔ IsFunc σ i Z ∧ ∀ j, j ∈ succ i → rst σ j ∈ app A j) := fun {i σ} hi => by
    rw [show app B i = _ from app_lam hi, mem_sep, mem_funcs]
  have hBμ : ∀ i, i ∈ (omega : V) → app B i ∈ app μ i := fun i hi => by
    rw [show app B i = _ from app_lam hi]
    refine (h.uf hi).ball ⟨_, succ_mem_omega hi, .refl _⟩ (R := fun j σ => rst σ j ∈ app A j)
      fun j hj => ?_
    have hj' := mem_omega_subset (succ_mem_omega hi) j hj
    exact (h.pull hi (((isOrd_of_mem_omega hj').mem_succ_iff (isOrd_of_mem_omega hi)).1 hj) hj'
      ((h.uf hj').subset _ (hA j hj'))).1 (hA j hj')
  -- the tree has no infinite branch
  have hthr : ¬ Thr B := by
    rintro ⟨t, ht, m, hm, h1⟩
    have h2 : ∀ k, k ∈ (omega : V) → IsFunc (rst t (m ∪ succ k)) (m ∪ succ k) Z ∧
        ∀ j, j ∈ succ (m ∪ succ k) → rst (rst t (m ∪ succ k)) j ∈ app A j := fun k hk => by
      have hN := omega_union_mem hm (succ_mem_omega hk)
      exact (hB hN).1 (h1 _ hN (left_subset_union _ _))
    have h3 : ∀ k, k ∈ (omega : V) → k ∈ m ∪ succ k := fun k _ =>
      right_subset_union _ _ _ (by simp)
    obtain ⟨k, hk, h4⟩ := hcon t (ht.isFunc fun k hk => by
      rw [← ht.app_rst (mem_omega_subset (omega_union_mem hm (succ_mem_omega hk))) (h3 k hk)]
      exact (h2 k hk).1.app_mem (h3 k hk))
    have h5 := (h2 k hk).2 k (mem_succ.2 (.inl (h3 k hk)))
    rw [rst_rst ((isOrd_of_mem_omega (omega_union_mem hm (succ_mem_omega hk))).1 _ (h3 k hk))] at h5
    exact h4 h5
  -- the rank function
  obtain ⟨c, -, -, hc'⟩ := exists_rank (Y := FinSeq Z) hthr
  have he : ∀ {k : V}, k ∈ (omega : V) → app (lam omega fun k => k) k = k := fun hk => app_lam hk
  let g : V := lam omega fun k => lam (funcs k Z) fun σ => rk (app c (opair k σ))
  have hg : ∀ {k}, k ∈ (omega : V) → app g k = lam (funcs k Z) fun σ => rk (app c (opair k σ)) :=
    fun hk => app_lam hk
  refine not_not.2 ⟨lam omega fun k => k, g, (isFn_lam _).isFunc fun k hk => by rwa [he hk],
    isFn_lam _, fun k hk => by rw [he hk, hg hk]; exact isFn_lam _, fun k hk => ?_⟩
  have hk' := succ_mem_omega hk
  have hks : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  have h1 : succ k ∪ k = succ k :=
    Subset.antisymm (fun z hz => (mem_union.1 hz).elim id (hks z)) (left_subset_union _ _)
  rw [he hk, he hk', h1]
  refine (h.uf hk').mono _ _ (hBμ _ hk') (fun σ hσ => ?_) fun σ hσ => ((mem_sep).1 hσ).1
  obtain ⟨h2, h3⟩ := (hB hk').1 hσ
  have h4 := h2.rst hks
  have h5 : rst σ k ∈ app B k := (hB hk).2 ⟨h4, fun j hj => by
    rw [rst_rst (((isOrd_of_mem_omega (mem_omega_subset hk' j hj)).mem_succ_iff
      (isOrd_of_mem_omega hk)).1 hj)]
    exact h3 j (mem_succ.2 (.inl hj))⟩
  refine (mem_sep).2 ⟨mem_funcs.2 h2, ?_⟩
  rw [hg hk, hg hk', h2.rst_self, app_lam (mem_funcs.2 h2), app_lam (mem_funcs.2 h4)]
  exact rk_mem (hc' k hk _ _ h5 hσ (mem_FinSeq.2 ⟨k, hk, h4⟩) (mem_FinSeq.2 ⟨_, hk', h2⟩) h4.isFn
    h2.isFn rst_subset)

end Larson2012
