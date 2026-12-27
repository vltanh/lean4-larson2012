module

public import Larson2012.Basic.HomogeneousSets.Defs
public import SetModel.Determinacy.MeasureChoice
public import SetModel.Suslin.PointedFunctions

/-!
# Trees and measures

A homogeneously Suslin set is given by a system of measures. The proofs of Martin and of Martin and
Steel use a tree that is homogeneous for such a system.

* `CtblComplete.exists_thread`: threads through the sets that are given by a definable property.
* `IsComplUF.isCM`: a `κ`-complete ultrafilter is closed under intersections that are indexed by
  the elements of `V_κ`, and not only by the ordinals below `κ`.
* `IsHomSuslin.mono`, `IsWHomSuslin.mono`: the notions for `κ` imply those for `κ' ≤ κ`.
* `IsHomSuslin.isWHomSuslin`: homogeneously Suslin sets are weakly homogeneously Suslin.
* `IsHomSuslin.exReal`: if `B` is homogeneously Suslin, then the set of the `x` with
  `∃ y (x, y) ∈ B` is weakly homogeneously Suslin.
* `Cohr Z μ s`: the measures `μ_{s ↾ i}`, for `i ≤ |s|`, project to each other.
* `exists_tree_of_measures`: for a system of measures there is a tree `T` such that `T_s ∈ μ_s`
  when `Cohr Z μ s` holds, and the projection of `T` is the set of the `x` for which
  `⟨μ_{x ↾ i} : i < ω⟩` is a countably complete tower.
* `isHomSuslin_of_isHomSys`: the projection of a tree with a homogeneity system of ultrafilters on
  the finite sequences is homogeneously Suslin.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

/-! ### The powers of `Z` -/

section

variable [IsZF V] {Z i j σ : V}

theorem funcs_rst (hσ : σ ∈ funcs j Z) (h : i ⊆ j) : rst σ i ∈ funcs i Z :=
  mem_funcs.2 ((mem_funcs.1 hσ).rst h)

/-- The only function on the empty set is the empty set. -/
theorem funcs_empty_eq (Z : V) : funcs ∅ Z = upair ∅ ∅ := ext fun f => by
  rw [mem_funcs, mem_upair, or_self]
  refine ⟨fun hf => eq_empty_iff.2 fun p hp => ?_, ?_⟩
  · obtain ⟨a, _, ha, -⟩ := mem_prod.1 (hf.1 p hp)
    exact notMem_empty a ha
  · rintro rfl
    exact ⟨fun p hp => (notMem_empty p hp).elim, fun a ha => (notMem_empty a ha).elim⟩

end

section

variable [IsZFC V] {Z μ : V}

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

end

/-! ### Intersections indexed by the elements of `V_κ` -/

section ZF

variable [IsZF V] {S U I J κ κ' Z μ s x A M : V}

/-- A function is not changed by the restriction to a set that contains its domain. -/
theorem isFunc_rst_eq_self {d k : V} (hs : IsFunc s d M) (h : d ⊆ k) :
    rst s k = s := ext fun p => by
  rw [mem_rst_iff]
  refine and_iff_left_of_imp fun hp => ?_
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
  exact ⟨a, h a ha, b, rfl⟩

theorem finSeq_rst_mem {k : V} (hs : s ∈ FinSeq M) (hk : k ∈ (omega : V)) : rst s k ∈ FinSeq M := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega h1) with h | h
  · exact mem_FinSeq.2 ⟨k, hk, h2.rst ((isOrd_of_mem_omega h1).1 k h)⟩
  · rwa [isFunc_rst_eq_self h2 h]

/-- The intersection of every family of elements of `U` that is indexed by `I` belongs to `U`. -/
def InterClosed (S U I : V) : Prop :=
  ∀ F, (∀ i, i ∈ I → app F i ∈ U) → sep S (fun y => ∀ i, i ∈ I → y ∈ app F i) ∈ U

@[defn] protected theorem DP.interClosed {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => InterClosed (f c) (g c) (h c) := by
  unfold Larson2012.InterClosed; prove_def

theorem InterClosed.ae (h : InterClosed S U I) {R : V → V → Prop}
    (hR' : ∀ i, i ∈ I → sep S (R i) ∈ U)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    sep S (fun s => ∀ i, i ∈ I → R i s) ∈ U := by
  have hR'' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => hR.comp₂ hf hg
  have h1 := h (lam I fun i => sep S (R i)) fun i hi => by rw [app_lam hi]; exact hR' i hi
  have h2 : ∀ y, y ∈ S → ∀ i, i ∈ I → (y ∈ app (lam I fun i => sep S (R i)) i ↔ R i y) :=
    fun y hy i hi => by rw [app_lam hi]; exact (mem_sep).trans (and_iff_right hy)
  rwa [sep_iff_congr fun y hy => forall₂_congr (h2 y hy)] at h1

/-- A `κ'`-complete ultrafilter is `κ`-complete for `κ ⊆ κ'`. -/
theorem IsComplUF.of_subset (hU : IsComplUF U κ' S) (h : κ ⊆ κ') : IsComplUF U κ S :=
  ⟨hU.subset, hU.empty_notMem, hU.mono, hU.ultra, fun γ f hγ => hU.complete γ f (h γ hγ)⟩

theorem IsHomSuslin.mono (hA : IsHomSuslin κ' A) (h : κ ⊆ κ') : IsHomSuslin κ A :=
  let ⟨h0, Z, μ, h1, h2⟩ := hA
  ⟨h0, Z, μ, fun s hs => (h1 s hs).of_subset h, h2⟩

theorem IsWHomSuslin.mono (hA : IsWHomSuslin κ' A) (h : κ ⊆ κ') : IsWHomSuslin κ A :=
  let ⟨h0, Z, μ, h1, h2⟩ := hA
  ⟨h0, Z, μ, fun s t hs ht hst => (h1 s t hs ht hst).of_subset h, h2⟩

/-- Homogeneously Suslin sets are weakly homogeneously Suslin, with `μ_{s,t} = μ_s`. -/
theorem IsHomSuslin.isWHomSuslin (hA : IsHomSuslin κ A) : IsWHomSuslin κ A := by
  obtain ⟨h0, Z, μ, h1, h2⟩ := hA
  have h3 : ∀ s t, s ∈ FinSeq (omega : V) → t ∈ FinSeq (omega : V) →
      app (lam (prod (FinSeq omega) (FinSeq omega)) fun p => app μ (pfst p)) (opair s t) =
        app μ s := fun s t hs ht => by rw [app_lam (opair_mem_prod.2 ⟨hs, ht⟩), pfst_opair]
  refine ⟨h0, Z, lam (prod (FinSeq omega) (FinSeq omega)) fun p => app μ (pfst p),
    fun s t hs ht _ => by rw [h3 s t hs ht]; exact h1 s hs, fun x hx => ?_⟩
  have h4 : ∀ y, y ∈ Rl V → (lam omega fun i => app (lam (prod (FinSeq omega) (FinSeq omega))
      fun p => app μ (pfst p)) (opair (rst x i) (rst y i))) = lam omega fun i => app μ (rst x i) :=
    fun y hy => lam_congr fun i hi =>
      h3 _ _ ((mem_Rl.1 hx).rst_mem_FinSeq hi) ((mem_Rl.1 hy).rst_mem_FinSeq hi)
  rw [h2 x hx]
  exact ⟨fun h => ⟨x, hx, by rwa [h4 x hx]⟩, fun ⟨y, hy, h⟩ => by rwa [h4 y hy] at h⟩

/-! ### Coherent sequences -/

/-- The measures `μ_{s ↾ i}`, for `i ≤ |s|`, project to each other. -/
def Cohr (Z μ s : V) : Prop :=
  ∀ i j, j ∈ succ (dom s) → i ∈ j → ∀ A, A ⊆ funcs i Z →
    (A ∈ app μ (rst s i) ↔ sep (funcs j Z) (fun σ => rst σ i ∈ A) ∈ app μ (rst s j))

@[defn] protected theorem DP.cohr {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => Cohr (f c) (g c) (h c) := by
  unfold Larson2012.Cohr; prove_def

theorem Cohr.rst_of_mem {k : V} (h : Cohr Z μ s) (hs : dom s ∈ (omega : V)) (hk : k ∈ dom s)
    (hd : dom (rst s k) = k) : Cohr Z μ (rst s k) := by
  intro i j hj hi
  rw [hd] at hj
  have h1 := (isOrd_of_mem_omega hs).1 k hk
  have h2 : j ⊆ k := by
    rcases mem_succ.1 hj with hj | rfl
    · exact (isOrd_of_mem_omega (mem_omega_subset hs k hk)).1 j hj
    · exact Subset.refl _
  have h3 : j ∈ succ (dom s) := by
    rcases mem_succ.1 hj with hj | rfl
    · exact mem_succ.2 (.inl (h1 j hj))
    · exact mem_succ.2 (.inl hk)
  rw [rst_rst h2, rst_rst fun z hz => h2 z ((isOrd_of_mem_omega (mem_omega_subset
    (succ_mem_omega hs) j h3)).1 i hi z hz)]
  exact h i j h3 hi

/-- For a coherent sequence `s`, the sets of `μ_{s ↾ i}` lift to sets of `μ_s`. -/
theorem Cohr.lift {i : V} (h : Cohr Z μ s) (hs : IsFunc s (dom s) M) (hi : i ∈ succ (dom s))
    (hA : A ⊆ funcs i Z) (hA' : A ∈ app μ (rst s i)) :
    sep (funcs (dom s) Z) (fun σ => rst σ i ∈ A) ∈ app μ s := by
  rcases mem_succ.1 hi with hi | rfl
  · have h1 := (h i (dom s) (by simp) hi A hA).1 hA'
    rwa [hs.rst_self] at h1
  · rw [hs.rst_self] at hA'
    rwa [show sep (funcs (dom s) Z) (fun σ => rst σ (dom s) ∈ A) = A from ext fun σ =>
      (mem_sep).trans ⟨fun ⟨h1, h2⟩ => (mem_funcs.1 h1).rst_self ▸ h2, fun h1 =>
        ⟨hA σ h1, ((mem_funcs.1 (hA σ h1)).rst_self).symm ▸ h1⟩⟩]

/-- The measures along `x` form a tower if and only if the restrictions of `x` are coherent. -/
theorem isMeasTower_iff_cohr (hx : IsFunc x omega M)
    (hU : ∀ s, s ∈ FinSeq M → IsComplUF (app μ s) omega (funcs (dom s) Z)) :
    IsMeasTower Z (lam omega fun i => app μ (rst x i)) ↔
      ∀ n, n ∈ (omega : V) → Cohr Z μ (rst x n) := by
  have hd : ∀ n, n ∈ (omega : V) → dom (rst x n) = n := fun n hn =>
    (hx.rst (mem_omega_subset hn)).dom_eq
  have ha : ∀ n, n ∈ (omega : V) → app (lam omega fun i => app μ (rst x i)) n = app μ (rst x n) :=
    fun n hn => app_lam hn
  constructor
  · intro h n hn i j hj hi A hA
    rw [hd n hn] at hj
    have hjω := mem_omega_subset (succ_mem_omega hn) j hj
    have h1 : j ⊆ n := by
      rcases mem_succ.1 hj with hj | rfl
      · exact (isOrd_of_mem_omega hn).1 j hj
      · exact Subset.refl _
    have h2 := h.2 i j hjω hi A hA
    rwa [ha j hjω, ha i (mem_omega_subset hjω i hi), ← rst_rst h1, ← rst_rst fun z hz =>
      h1 z ((isOrd_of_mem_omega hjω).1 i hi z hz)] at h2
  · refine fun h => ⟨fun n hn => ?_, fun i j hj hi A hA => ?_⟩
    · have h1 := hU _ (hx.rst_mem_FinSeq hn)
      rwa [hd n hn, ← ha n hn] at h1
    · have h1 := h j hj i j (by rw [hd j hj]; simp) hi A hA
      rwa [rst_rst (Subset.refl j), rst_rst ((isOrd_of_mem_omega hj).1 i hi), ← ha j hj,
        ← ha i (mem_omega_subset hj i hi)] at h1

end ZF

section ZFC

variable [IsZFC V] {S U I κ Z μ s x A M : V}

/-- If `U` is closed under the intersections indexed by `I`, then it is closed under those indexed
by `P(I)`. Suppose that `F(a) ∈ U` for all `a ⊆ I` and that almost every `y` is outside of some
`F(g(y))`. The set `g(y)` is almost everywhere the same set `a`, and `F(a) ∈ U` is a
contradiction. -/
theorem InterClosed.power (hU : IsComplUF U omega S) (h : InterClosed S U I) :
    InterClosed S U (power I) := fun F hF => by
  refine (hU.ae_or_not _).resolve_right fun h1 => ?_
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun y a => (¬ ∀ i, i ∈ SetModel.power I → y ∈ app F i) →
      a ∈ SetModel.power I ∧ y ∉ app F a) S fun y _ => by
    by_cases h2 : ∀ i, i ∈ SetModel.power I → y ∈ app F i
    · exact ⟨∅, fun h3 => (h3 h2).elim⟩
    · push Not at h2
      exact h2.imp fun a ha _ => ha
  let a : V := sep I fun ξ => sep S (fun y => ξ ∈ app g y) ∈ U
  have h2 : sep S (fun y => ∀ ξ, ξ ∈ I → (ξ ∈ app g y ↔ ξ ∈ a)) ∈ U := by
    refine h.ae (R := fun ξ y => ξ ∈ app g y ↔ ξ ∈ a) fun ξ hξ => ?_
    have h3 : ξ ∈ a ↔ sep S (fun y => ξ ∈ app g y) ∈ U := (mem_sep).trans (and_iff_right hξ)
    rcases hU.ae_or_not (fun y => ξ ∈ app g y) with h4 | h4
    · exact hU.ae_mono h4 fun y _ hy => ⟨fun _ => h3.2 h4, fun _ => hy⟩
    · exact hU.ae_mono h4 fun y _ hy => ⟨fun h5 => (hy h5).elim, fun h5 =>
        ((hU.ae_not_iff (Subset.refl _)).1 h4 (h3.1 h5)).elim⟩
  have ha : a ∈ SetModel.power I := mem_power.2 fun ξ hξ => ((mem_sep).1 hξ).1
  have hFa : sep S (fun y => y ∈ app F a) ∈ U := by
    rw [show sep S (fun y => y ∈ app F a) = app F a from ext fun y =>
      (mem_sep).trans (and_iff_right_of_imp fun hy => hU.subset _ (hF a ha) y hy)]
    exact hF a ha
  obtain ⟨y, hy, ⟨h3, h4⟩, h5⟩ := hU.exists_of_ae
    (hU.ae_and (Subset.refl _) (hU.ae_and (Subset.refl _) h1 h2) hFa)
  obtain ⟨h6, h7⟩ := hg y hy h3
  refine h7 ?_
  rwa [show app g y = a from ext fun ξ => ⟨fun h => (h4 ξ (mem_power.1 h6 ξ h)).1 h, fun h =>
    (h4 ξ ((mem_sep).1 h).1).2 h⟩]

theorem IsComplUF.interClosed_Vs (hκ : IsOrd κ) (hω : omega ⊆ κ) (hU : IsComplUF U κ S) {α : V}
    (hα : α ∈ κ) : InterClosed S U (Vs α) := by
  refine IsOrd.induction (P := fun α => α ∈ κ → InterClosed S U (Vs α)) ?_ (hκ.mem hα)
    (by prove_def) hα
  intro α _ ih hα F hF
  have h1 : ∀ β, β ∈ α → InterClosed S U (SetModel.power (Vs β)) := fun β hβ =>
    (ih β hβ (hκ.trans hβ hα)).power (hU.of_subset hω)
  refine hU.ae_mono (hU.ball ⟨α, hα, .refl _⟩ (R := fun β y => ∀ i, i ∈ SetModel.power (Vs β) →
    y ∈ app F i) fun β hβ => h1 β hβ F fun i hi =>
      hF i (mem_Vs'.2 ⟨β, hβ, mem_power.1 hi⟩)) fun y _ hy i hi => ?_
  obtain ⟨β, hβ, hi⟩ := mem_Vs'.1 hi
  exact hy β hβ i (mem_power.2 hi)

/-- **A `κ`-complete ultrafilter is closed under the intersections that are indexed by the elements
of `V_κ`**, for every infinite ordinal `κ`. -/
theorem IsComplUF.isCM (hκ : IsOrd κ) (hω : omega ⊆ κ) (hU : IsComplUF U κ S) : IsCM κ S U := by
  have h1 : ∀ I F, I ∈ Vs κ → (∀ i, i ∈ I → app F i ∈ U) →
      sep S (fun y => ∀ i, i ∈ I → y ∈ app F i) ∈ U := fun I F hI hF => by
    obtain ⟨α, hα, hI⟩ := mem_Vs'.1 hI
    refine hU.ae_mono ((hU.interClosed_Vs hκ hω hα).ae (R := fun i y => i ∈ I → y ∈ app F i)
      fun i _ => ?_) fun y _ hy i hi => hy i (hI i hi) hi
    by_cases hi : i ∈ I
    · exact hU.mono _ _ (hF i hi) (fun y hy => (mem_sep).2 ⟨hU.subset _ (hF i hi) y hy,
        fun _ => hy⟩) fun y hy => ((mem_sep).1 hy).1
    · exact hU.ae_of_forall fun _ _ h => (hi h).elim
  refine ⟨hU.subset, hU.mono, h1, fun I F hI hF h => ?_⟩
  by_contra hcon
  push Not at hcon
  have h2 := h1 I (lam I fun i => S \ app F i) hI fun i hi => by
    rw [app_lam hi]; exact (hU.ultra _ (hF i hi)).resolve_left (hcon i hi)
  obtain ⟨y, -, ⟨i, hi, h3⟩, h4⟩ := hU.exists_of_ae (hU.ae_and hω h h2)
  have h5 := h4 i hi
  rw [app_lam hi] at h5
  exact (mem_sdiff.1 h5).2 h3

/-- Every finite sequence of natural numbers is an initial segment of a real. -/
theorem exists_real_of_finSeq (hs : s ∈ FinSeq (omega : V)) :
    ∃ x, x ∈ Rl V ∧ rst x (dom s) = s := by
  obtain ⟨hd, hs⟩ := mem_FinSeq_dom hs
  obtain ⟨x, hx, h⟩ := exists_fn (R := fun k m => m ∈ (omega : V) ∧ (k ∈ dom s → m = app s k))
      omega fun k _ => by
    by_cases hk : k ∈ dom s
    · exact ⟨_, hs.app_mem hk, fun _ => rfl⟩
    · exact ⟨∅, empty_mem_omega, fun h => (hk h).elim⟩
  have hx' : IsFunc x omega omega := hx.isFunc fun k hk => (h k hk).1
  have hdω := mem_omega_subset hd
  exact ⟨x, mem_Rl.2 hx', (hx'.rst hdω).ext hs fun k hk => by
    rw [hx'.app_rst hdω hk, (h k (hdω k hk)).2 hk]⟩

/-- **Existential quantification over the reals.** If `B` is `κ`-homogeneously Suslin, then the set
of the `x` with `∃ y (x, y) ∈ B` is `κ`-weakly homogeneously Suslin. The sequence `(x, y) ↾ n` is
determined by `x ↾ n` and `y ↾ n`, and `μ_{x ↾ n, y ↾ n}` is the measure for `(x, y) ↾ n`. -/
theorem IsHomSuslin.exReal {B : V} (hB : IsHomSuslin κ B) : IsWHomSuslin κ (exReal B) := by
  obtain ⟨-, Z, μ, hU, hB⟩ := hB
  obtain ⟨ν, -, hν⟩ := exists_fn (R := fun p W => ∀ x y n, x ∈ Rl V → y ∈ Rl V → n ∈ (omega : V) →
      p = opair (rst x n) (rst y n) → W = app μ (rst (jn x y) n))
      (prod (FinSeq omega) (FinSeq omega)) fun p _ => by
    by_cases h : ∃ x y n, x ∈ Rl V ∧ y ∈ Rl V ∧ n ∈ (omega : V) ∧ p = opair (rst x n) (rst y n)
    · obtain ⟨x, y, n, hx, hy, hn, h1⟩ := h
      refine ⟨app μ (rst (jn x y) n), fun x' y' n' hx' hy' hn' h2 => ?_⟩
      obtain ⟨h3, h4⟩ := opair_inj.1 (h1.symm.trans h2)
      have h5 : n = n' := by
        rw [← ((mem_Rl.1 hx).rst (mem_omega_subset hn)).dom_eq, h3,
          ((mem_Rl.1 hx').rst (mem_omega_subset hn')).dom_eq]
      subst h5
      exact congrArg (app μ) (rst_jn_eq hx' hy' hx hy hn h3 h4)
    · exact ⟨∅, fun x y n hx hy hn h1 => (h ⟨x, y, n, hx, hy, hn, h1⟩).elim⟩
  have hν' : ∀ x y, x ∈ Rl V → y ∈ Rl V → ∀ n, n ∈ (omega : V) →
      app ν (opair (rst x n) (rst y n)) = app μ (rst (jn x y) n) := fun x y hx hy n hn =>
    hν _ (opair_mem_prod.2 ⟨(mem_Rl.1 hx).rst_mem_FinSeq hn, (mem_Rl.1 hy).rst_mem_FinSeq hn⟩)
      x y n hx hy hn rfl
  refine ⟨fun x hx => ((mem_sep).1 hx).1, Z, ν, fun s t hs ht hst => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, h1⟩ := exists_real_of_finSeq hs
    obtain ⟨y, hy, h2⟩ := exists_real_of_finSeq ht
    have hd := (mem_FinSeq_dom hs).1
    have h3 := hν' x y hx hy _ hd
    rw [h1, hst, h2, ← hst] at h3
    have hw := mem_Rl.1 (jn_mem hx hy)
    have h4 := hU _ (hw.rst_mem_FinSeq hd)
    rwa [(hw.rst (mem_omega_subset hd)).dom_eq, ← h3] at h4
  · rw [Larson2012.exReal, mem_sep, and_iff_right hx]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [hB _ (jn_mem hx hy), lam_congr fun i hi => hν' x y hx hy i hi]

/-- **The tree of a system of measures.** For every `x` for which `⟨μ_{x ↾ i} : i < ω⟩` is a tower
that is not countably complete, choose sets `A^x_i ∈ μ_{x ↾ i}` without a thread. The tree `T`
consists of the pairs `(s, u)`, for coherent `s`, such that `u ↾ i ∈ A^x_i` for all `i ≤ |s|` and
all these `x` with `x ↾ i = s ↾ i`. -/
theorem exists_tree_of_measures (hκ : IsLim κ) (hω : omega ∈ κ) (hM : M ∈ Vs κ)
    (hU : ∀ s, s ∈ FinSeq M → IsComplUF (app μ s) κ (funcs (dom s) Z)) :
    ∃ T, (∀ s u, opair s u ∈ T → ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧ IsFunc u k Z) ∧
      (∀ s u k, opair s u ∈ T → k ∈ (omega : V) → opair (rst s k) (rst u k) ∈ T) ∧
      (∀ s u, opair s u ∈ T → Cohr Z μ s) ∧
      (∀ s, s ∈ FinSeq M → Cohr Z μ s →
        sep (funcs (dom s) Z) (fun u => opair s u ∈ T) ∈ app μ s) ∧
      ∀ x, x ∈ projM T M Z ↔ IsFunc x omega M ∧
        IsMeasTower Z (lam omega fun i => app μ (rst x i)) ∧
          CtblComplete Z (lam omega fun i => app μ (rst x i)) := by
  have hωκ := hκ.1.1 _ hω
  have ht := fun x (hx : IsFunc x omega M) => isMeasTower_iff_cohr (Z := Z) (μ := μ) hx
    fun s hs => (hU s hs).of_subset hωκ
  have ha : ∀ x n, n ∈ (omega : V) →
      app (lam omega fun i => app μ (rst x i)) n = app μ (rst x n) := fun x n hn => app_lam hn
  let Bad : V → Prop := fun x => IsMeasTower Z (lam omega fun i => app μ (rst x i)) ∧
    ¬ CtblComplete Z (lam omega fun i => app μ (rst x i))
  have hBad : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Bad (f c) :=
    fun hf => by prove_def
  obtain ⟨W, -, hW⟩ := exists_fn (R := fun x A => Bad x →
      (∀ i, i ∈ (omega : V) → app A i ∈ app μ (rst x i)) ∧
        ¬ ∃ σ, IsFunc σ omega Z ∧ ∀ i, i ∈ (omega : V) → rst σ i ∈ app A i)
      (funcs omega M) fun x _ => by
    by_cases h : Bad x
    · have h1 := h.2
      unfold CtblComplete at h1
      push Not at h1
      obtain ⟨A, h1, h2⟩ := h1
      refine ⟨A, fun _ => ⟨fun i hi => ha x i hi ▸ h1 i hi, fun ⟨σ, hσ, h3⟩ => ?_⟩⟩
      obtain ⟨i, hi, h4⟩ := h2 σ hσ
      exact h4 (h3 i hi)
    · exact ⟨∅, fun h' => (h h').elim⟩
  let P : V → V → Prop := fun s u => ∀ i, i ∈ succ (dom s) → ∀ x, x ∈ funcs omega M → Bad x →
    rst x i = rst s i → rst u i ∈ app (app W x) i
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => by prove_def
  let T : V := sep (prod (FinSeq M) (FinSeq Z)) fun p =>
    dom (pfst p) = dom (psnd p) ∧ Cohr Z μ (pfst p) ∧ P (pfst p) (psnd p)
  have hT : ∀ s u, opair s u ∈ T ↔ (s ∈ FinSeq M ∧ u ∈ FinSeq Z) ∧
      dom s = dom u ∧ Cohr Z μ s ∧ P s u := fun s u => by
    rw [show opair s u ∈ T ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hlarge : ∀ s, s ∈ FinSeq M → Cohr Z μ s →
      sep (funcs (dom s) Z) (fun u => opair s u ∈ T) ∈ app μ s := fun s hs hc => by
    obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
    have hI : prod (succ (dom s)) (funcs omega M) ∈ Vs κ := prod_mem_Vs hκ
      (ord_mem_Vs hκ (hκ.1.trans (succ_mem_omega hd) hω)) (isTrans_mem_Vs hκ
        (fun f hf => mem_power.2 (mem_funcs.1 hf).1)
          (power_mem_Vs hκ (prod_mem_Vs hκ (ord_mem_Vs hκ hω) hM)))
    have hcl : InterClosed (funcs (dom s) Z) (app μ s) (prod (succ (dom s)) (funcs omega M)) :=
      fun F hF => ((hU s hs).isCM hκ.1 hωκ).inter _ F hI hF
    refine (hU s hs).ae_mono (hcl.ae (R := fun p u => Bad (psnd p) →
      rst (psnd p) (pfst p) = rst s (pfst p) → rst u (pfst p) ∈ app (app W (psnd p)) (pfst p))
        fun p hp => ?_) fun u hu h => (hT s u).2 ⟨⟨hs, mem_FinSeq.2 ⟨_, hd, mem_funcs.1 hu⟩⟩,
          (mem_funcs.1 hu).dom_eq.symm, hc, fun i hi x hx => ?_⟩
    · obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 hp
      simp only [pfst_opair, psnd_opair]
      by_cases h : Bad x ∧ rst x i = rst s i
      · have hiω := mem_omega_subset (succ_mem_omega hd) i hi
        have h1 := (hW x hx h.1).1 i hiω
        have h2 := (hU _ ((mem_funcs.1 hx).rst_mem_FinSeq hiω)).subset _ h1
        rw [((mem_funcs.1 hx).rst (mem_omega_subset hiω)).dom_eq] at h2
        rw [h.2] at h1
        exact (hU s hs).ae_mono (hc.lift hs' hi h2 h1) fun u _ hu _ _ => hu
      · exact (hU s hs).ae_of_forall fun _ _ h1 h2 => (h ⟨h1, h2⟩).elim
    · have h1 := h _ (opair_mem_prod.2 ⟨hi, hx⟩)
      rwa [pfst_opair, psnd_opair] at h1
  refine ⟨T, fun s u h => ?_, fun s u k h hk => ?_, fun s u h => ((hT s u).1 h).2.2.1, hlarge,
    fun x => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, -⟩ := (hT s u).1 h
    exact ⟨_, (mem_FinSeq_dom h1).1, (mem_FinSeq_dom h1).2, h3 ▸ (mem_FinSeq_dom h2).2⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := (hT s u).1 h
    obtain ⟨h6, h7⟩ := mem_FinSeq_dom h1
    obtain ⟨h8, h9⟩ := mem_FinSeq_dom h2
    rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega h6) with h10 | h10
    · have h11 := (isOrd_of_mem_omega h6).1 k h10
      have h12 := h7.rst h11
      have h13 := h9.rst (h3 ▸ h11)
      refine (hT _ _).2 ⟨⟨mem_FinSeq.2 ⟨k, hk, h12⟩, mem_FinSeq.2 ⟨k, hk, h13⟩⟩,
        h12.dom_eq.trans h13.dom_eq.symm, h4.rst_of_mem h6 h10 h12.dom_eq, fun i hi x hx hB h => ?_⟩
      rw [h12.dom_eq] at hi
      have h14 : i ⊆ k := by
        rcases mem_succ.1 hi with hi | rfl
        · exact (isOrd_of_mem_omega hk).1 i hi
        · exact Subset.refl _
      rw [rst_rst h14] at h ⊢
      refine h5 i ?_ x hx hB h
      rcases mem_succ.1 hi with hi | rfl
      · exact mem_succ.2 (.inl (h11 i hi))
      · exact mem_succ.2 (.inl h10)
    · rwa [isFunc_rst_eq_self h7 h10, isFunc_rst_eq_self h9 (h3 ▸ h10)]
  · rw [mem_projM]
    refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have h1 := (ht x hx).2 fun n hn => ((hT _ _).1 (h n hn)).2.2.1
      refine ⟨h1, by_contra fun h2 => (hW x (mem_funcs.2 hx) ⟨h1, h2⟩).2 ⟨y, hy, fun i hi => ?_⟩⟩
      have h3 := ((hT _ _).1 (h i hi)).2.2.2 i
        (by rw [(hx.rst (mem_omega_subset hi)).dom_eq]; simp) x (mem_funcs.2 hx) ⟨h1, h2⟩
          (rst_rst (Subset.refl i)).symm
      rwa [rst_rst (Subset.refl i)] at h3
    · obtain ⟨y, hy, h3⟩ := h2.exists_thread (R := fun k u => opair (rst x k) u ∈ T) fun k hk => by
        have h4 := hlarge _ (hx.rst_mem_FinSeq hk) ((ht x hx).1 h1 k hk)
        rwa [(hx.rst (mem_omega_subset hk)).dom_eq, ← ha x k hk] at h4
      exact ⟨y, hy, h3⟩

/-! ### Homogeneity systems -/

/-- The restriction of an ultrafilter to one of its elements. -/
theorem isComplUF_restrict {X : V} (hκ : IsLim κ) (hω : omega ∈ κ) (hU : IsCM κ S U) (hX : X ∈ U) :
    IsComplUF (sep U fun A => A ⊆ X) κ X where
  subset A hA := ((mem_sep).1 hA).2
  empty_notMem h := by
    obtain ⟨z, hz⟩ := hU.exists_mem (ord_mem_Vs hκ (empty_mem_lim hκ)) ((mem_sep).1 h).1
    exact notMem_empty z hz
  mono A B hA hAB hB := (mem_sep).2 ⟨hU.up A B ((mem_sep).1 hA).1 hAB
    (Subset.trans hB (hU.sub X hX)), hB⟩
  ultra A hA := by
    by_cases h : A ∈ U
    · exact .inl ((mem_sep).2 ⟨h, hA⟩)
    · refine .inr ((mem_sep).2 ⟨?_, fun z hz => (mem_sdiff.1 hz).1⟩)
      refine hU.up _ _ (hU.inter_mem hκ hω hX (hU.compl_mem hκ hω (Subset.trans hA (hU.sub X hX))
        h)) (fun z hz => ?_) fun z hz => hU.sub X hX z (mem_sdiff.1 hz).1
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      exact mem_sdiff.2 ⟨h1, (mem_sdiff.1 h2).2⟩
  complete γ f hγ hf := by
    refine (mem_sep).2 ⟨?_, fun z hz => ((mem_sep).1 hz).1⟩
    refine hU.up _ _ (hU.inter_mem hκ hω hX (hU.inter γ f (ord_mem_Vs hκ hγ) fun i hi =>
      ((mem_sep).1 (hf.app_mem hi)).1)) (fun z hz => ?_) fun z hz => hU.sub X hX z
        ((mem_sep).1 hz).1
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    exact (mem_sep).2 ⟨h1, ((mem_sep).1 h2).2⟩

/-- **The projection of a homogeneous tree is homogeneously Suslin**, for a homogeneity system of
ultrafilters on the finite sequences: `μ_s` is restricted to the sequences of length `|s|`. -/
theorem isHomSuslin_of_isHomSys {T Y : V} (hκ : IsLim κ) (hω : omega ∈ κ)
    (h : IsHomSys κ (FinSeq Y) omega Y T μ) : IsHomSuslin κ (projM T omega Y) := by
  have hF : ∀ n, n ∈ (omega : V) → funcs n Y ⊆ FinSeq Y := fun n hn u hu =>
    mem_FinSeq.2 ⟨n, hn, mem_funcs.1 hu⟩
  have hT : ∀ s, s ∈ FinSeq (omega : V) → ∀ u, opair s u ∈ T → IsFunc u (dom s) Y :=
    fun s _ u hu => by
      obtain ⟨k, -, h1, h2⟩ := h.tree s u hu
      rwa [h1.dom_eq]
  have hX : ∀ s, s ∈ FinSeq (omega : V) → funcs (dom s) Y ∈ app μ s := fun s hs =>
    (h.cm s hs).up _ _ (h.large s hs) (fun u hu => mem_funcs.2 (hT s hs u ((mem_sep).1 hu).2))
      (hF _ (mem_FinSeq_dom hs).1)
  let ν : V := lam (FinSeq omega) fun s => sep (app μ s) fun A => A ⊆ funcs (dom s) Y
  have hν : ∀ s, s ∈ FinSeq (omega : V) → ∀ A, A ∈ app ν s ↔ A ∈ app μ s ∧ A ⊆ funcs (dom s) Y :=
    fun s hs A => by rw [show app ν s = _ from app_lam hs, mem_sep]
  have hU : ∀ s, s ∈ FinSeq (omega : V) → IsComplUF (app ν s) κ (funcs (dom s) Y) := fun s hs => by
    rw [show app ν s = _ from app_lam hs]
    exact isComplUF_restrict hκ hω (h.cm s hs) (hX s hs)
  have hωκ := hκ.1.1 _ hω
  refine ⟨fun x hx => mem_funcs.2 (mem_projM.1 hx).1, Y, ν, hU, fun x hx => ?_⟩
  have hx := mem_Rl.1 hx
  have hxn : ∀ n, n ∈ (omega : V) → rst x n ∈ FinSeq (omega : V) := fun n hn =>
    hx.rst_mem_FinSeq hn
  have hd : ∀ n, n ∈ (omega : V) → dom (rst x n) = n := fun n hn =>
    (hx.rst (mem_omega_subset hn)).dom_eq
  have ha : ∀ n, n ∈ (omega : V) → app (lam omega fun i => app ν (rst x i)) n = app ν (rst x n) :=
    fun n hn => app_lam hn
  have hUn : ∀ n, n ∈ (omega : V) → IsComplUF (app ν (rst x n)) κ (funcs n Y) := fun n hn => by
    have h1 := hU _ (hxn n hn)
    rwa [hd n hn] at h1
  have hup : ∀ i j, j ∈ (omega : V) → i ∈ j → ∀ A, A ∈ app ν (rst x i) →
      sep (funcs j Y) (fun σ => rst σ i ∈ A) ∈ app ν (rst x j) := fun i j hj hi A hA => by
    have hij := (isOrd_of_mem_omega hj).1 i hi
    have h1 := h.coh _ (hxn j hj) i (by rwa [hd j hj]) A
      (by rw [rst_rst hij]; exact ((hν _ (hxn i (mem_omega_subset hj i hi)) A).1 hA).1)
    have h2 := (h.cm _ (hxn j hj)).inter_mem hκ hω (hX _ (hxn j hj)) h1
    refine (hν _ (hxn j hj) _).2 ⟨(h.cm _ (hxn j hj)).up _ _ h2 (fun σ hσ => ?_) fun σ hσ =>
      hF j hj σ ((mem_sep).1 hσ).1, fun σ hσ => by rw [hd j hj]; exact ((mem_sep).1 hσ).1⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hσ
    rw [hd j hj] at h3
    exact (mem_sep).2 ⟨h3, ((mem_sep).1 h4).2⟩
  have htow : IsMeasTower Y (lam omega fun i => app ν (rst x i)) := by
    refine ⟨fun n hn => by rw [ha n hn]; exact (hUn n hn).of_subset hωκ, fun i j hj hi A hA => ?_⟩
    have hiω := mem_omega_subset hj i hi
    rw [ha j hj, ha i hiω]
    refine ⟨hup i j hj hi A, fun h1 => ((hUn i hiω).ultra A hA).resolve_right fun h2 => ?_⟩
    obtain ⟨σ, -, h3, h4⟩ := (hUn j hj).exists_of_ae ((hUn j hj).ae_and hωκ h1 (hup i j hj hi _ h2))
    exact (mem_sdiff.1 h4).2 h3
  refine Iff.trans ⟨fun hxT => ?_, fun hc => ?_⟩ (and_iff_right htow).symm
  · intro A hA
    obtain ⟨t, ht, m, hm, h1⟩ := h.cc x hx (mem_projM.1 hxT).2
      (lam omega fun n => sep (funcs n Y) fun u => ∀ i, i ∈ succ n → rst u i ∈ app A i)
        fun n hn => by
      rw [app_lam hn, app_lam hn]
      refine ((hν _ (hxn n hn) _).1 ((hUn n hn).ball ⟨succ n, hκ.1.trans (succ_mem_omega hn) hω,
        .refl _⟩ (R := fun i u => rst u i ∈ app A i) fun i hi => ?_)).1
      rcases mem_succ.1 hi with hi | rfl
      · have hiω := mem_omega_subset hn i hi
        exact hup i n hn hi _ (ha i hiω ▸ hA i hiω)
      · have h1 := hA i hn
        rw [ha i hn] at h1
        exact (hUn i hn).mono _ _ h1 (fun u hu => (mem_sep).2 ⟨(hUn i hn).subset _ h1 u hu, by
          rwa [(mem_funcs.1 ((hUn i hn).subset _ h1 u hu)).rst_self]⟩) fun u hu =>
            ((mem_sep).1 hu).1
    have h2 : ∀ n, n ∈ (omega : V) → m ⊆ n → IsFunc (rst t n) n Y ∧
        ∀ i, i ∈ succ n → rst (rst t n) i ∈ app A i := fun n hn hmn => by
      have h3 := h1 n hn hmn
      rw [app_lam hn] at h3
      exact ⟨mem_funcs.1 ((mem_sep).1 h3).1, ((mem_sep).1 h3).2⟩
    refine ⟨t, ht.isFunc fun k hk => ?_, fun i hi => ?_⟩
    · obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
      rw [← ht.app_rst (mem_omega_subset hN) hkN]
      exact (h2 N hN hmN).1.app_mem hkN
    · obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hi
      have h3 := (h2 N hN hmN).2 i (mem_succ.2 (.inl hkN))
      rwa [rst_rst ((isOrd_of_mem_omega hN).1 i hkN)] at h3
  · obtain ⟨y, hy, h1⟩ := hc.exists_thread (R := fun n u => opair (rst x n) u ∈ T) fun n hn => by
      have h1 := (h.cm _ (hxn n hn)).inter_mem hκ hω (hX _ (hxn n hn)) (h.large _ (hxn n hn))
      rw [ha n hn]
      refine (hν _ (hxn n hn) _).2 ⟨(h.cm _ (hxn n hn)).up _ _ h1 (fun u hu => ?_) fun u hu =>
        hF n hn u ((mem_sep).1 hu).1, fun u hu => by rw [hd n hn]; exact ((mem_sep).1 hu).1⟩
      obtain ⟨h2, h3⟩ := mem_inter.1 hu
      rw [hd n hn] at h2
      exact (mem_sep).2 ⟨h2, ((mem_sep).1 h3).2⟩
    exact mem_projM.2 ⟨hx, y, hy, h1⟩

end ZFC

end Larson2012
