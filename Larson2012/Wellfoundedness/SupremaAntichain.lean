module

public import Larson2012.External.ForemanMagidor.MutualStationarity
public import Larson2012.Basic.SetTheory.StationaryOrdinals
public import Larson2012.Basic.SetTheory.Levels
public import Larson2012.Basic.StationarySets.StationarySets
public import Larson2012.Basic.StationaryTower.Defs

/-!
# Suprema of closed sets, and an antichain of the size-`l` tower

* `exists_closedSeq_cof_omega`: closed sets `X` of size `l` such that `sup (X ∩ k)` has cofinality
  `ω` for all regular `k ∈ X` greater than `l`.
* `exists_sup_separation`: two sets of possible values of the suprema `sup (X ∩ k)`, and closed sets
  with the supremum in the second set at a given `m` and in the first set at all smaller `k`.
* `exists_isAnti_size`: below `[l]^l`, the size-`l` tower of height `α` has an antichain with an
  element for each regular cardinal between `l` and `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {f l K : V}

/-- The union of a small set of ordinals below a regular cardinal is below the cardinal. -/
theorem sUnion_mem_of_isReg {k a : V} (hk : IsReg k) (ha : a ⊆ k) (h : SizeLt a k) :
    sUnion a ∈ k := by
  obtain ⟨β, hβ, h1⟩ := exists_bound_of_sizeLt_cof hk.1 (a := a) (F := fun x => x)
    (by rwa [hk.cof_eq]) ha
  refine (isOrd_sUnion fun x hx => hk.1.1.mem (ha x hx)).mem_of_subset_of_mem hk.1.1
    (fun z hz => ?_) hβ
  obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz
  exact (hk.1.1.mem hβ).trans hz (h1 x hx)

/-- The step of the construction: the closure under `f` of `X` and of the ordinals
`sup (X ∩ k) + 1` for the elements `k ∈ K` of `X`. -/
noncomputable def supCl (f Y K X : V) : V :=
  seqHull f Y (X ∪ repl (X ∩ K) fun k => succ (sUnion (X ∩ k)))

@[defn] protected theorem DT.supCl {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => supCl (f c) (g c) (h c) (k c) := by
  unfold Larson2012.supCl; prove_def

/-- The set with the index `n` in the sequence with the first set `X` and the step `supCl`. -/
noncomputable def supCls (f Y K X n : V) : V := natRec X (fun _ X => supCl f Y K X) n

@[defn] protected theorem DT.supCls {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DT fun c => supCls (f c) (g c) (h c) (k c) (l c) := by
  unfold Larson2012.supCls; prove_def

/-- **Closed sets of size `l` whose suprema have cofinality `ω`.** Let `N ⊆ Y` be closed under `f`,
let `K` be a set of regular cardinals greater than the infinite ordinal `l` such that `k ⊆ N` for
all `k ∈ K ∩ N`, and let `X₀ ⊆ N` have size at most `l`. Then `X₀` is contained in a closed set
`X ⊆ N` of size at most `l` such that `sup (X ∩ k)` is an element of `k` of cofinality `ω` for all
`k ∈ K ∩ X`. -/
theorem exists_closedSeq_cof_omega {Y N X₀ : V} (hf : IsFunc f (FinSeq Y) Y) (hNY : N ⊆ Y)
    (hN : ClosedSeq f N) (hl : IsOrd l) (hω : omega ⊆ l) (hK : ∀ k, k ∈ K → IsReg k ∧ l ∈ k)
    (hKN : ∀ k, k ∈ K → k ∈ N → k ⊆ N) (h0 : X₀ ⊆ N) (h0l : X₀ ≼ᶜ l) :
    ∃ X, X₀ ⊆ X ∧ X ⊆ N ∧ ClosedSeq f X ∧ X ≼ᶜ l ∧
      ∀ k, k ∈ K → k ∈ X → sUnion (X ∩ k) ∈ k ∧ cof (sUnion (X ∩ k)) = omega := by
  have hz : supCls f Y K X₀ ∅ = X₀ := natRec_empty (by prove_def)
  have hs : ∀ {n}, n ∈ (omega : V) → supCls f Y K X₀ (succ n) = supCl f Y K (supCls f Y K X₀ n) :=
    fun hn => natRec_succ (H := fun _ X => supCl f Y K X) (by prove_def) hn
  have hsup : ∀ {X k : V}, X ≼ᶜ l → k ∈ K → sUnion (X ∩ k) ∈ k := fun hX hk =>
    sUnion_mem_of_isReg (hK _ hk).1 (fun z hz => (mem_inter.1 hz).2)
      ⟨l, (hK _ hk).2, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hX⟩
  -- the sets of the sequence
  have h1 : ∀ n, n ∈ (omega : V) → supCls f Y K X₀ n ⊆ N ∧ supCls f Y K X₀ n ≼ᶜ l := fun n hn => by
    refine omega_induction (P := fun n => supCls f Y K X₀ n ⊆ N ∧ supCls f Y K X₀ n ≼ᶜ l)
      (by prove_def) (by rw [hz]; exact ⟨h0, h0l⟩) (fun n hn ih => ?_) hn
    rw [hs hn]
    have h2 : supCls f Y K X₀ n ∪ repl (supCls f Y K X₀ n ∩ K)
        (fun k => succ (sUnion (supCls f Y K X₀ n ∩ k))) ⊆ N := fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact ih.1 z hz
      · obtain ⟨k, hk, rfl⟩ := (mem_repl (by prove_def)).1 hz
        obtain ⟨hk, hkK⟩ := mem_inter.1 hk
        exact hKN k hkK (ih.1 k hk) _ ((hK k hkK).1.1.2.2 _ (hsup ih.2 hkK))
    exact ⟨seqHull_subset_of h2 hNY hN, seqHull_leC hf (Subset.trans h2 hNY) hl hω
      (union_leC_ord hl hω ih.2 ((repl_leC _).trans
        ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans ih.2)))⟩
  have hsub : ∀ n, n ∈ (omega : V) → ClosedSeq f (supCls f Y K X₀ (succ n)) ∧
      supCls f Y K X₀ n ⊆ supCls f Y K X₀ (succ n) ∧ ∀ k, k ∈ K → k ∈ supCls f Y K X₀ n →
        succ (sUnion (supCls f Y K X₀ n ∩ k)) ∈ supCls f Y K X₀ (succ n) := fun n hn => by
    obtain ⟨h2, h3⟩ := h1 n hn
    have h4 : supCls f Y K X₀ n ∪ repl (supCls f Y K X₀ n ∩ K)
        (fun k => succ (sUnion (supCls f Y K X₀ n ∩ k))) ⊆ supCls f Y K X₀ (succ n) := by
      rw [hs hn]
      refine subset_seqHull fun z hz => ?_
      rcases mem_union.1 hz with hz | hz
      · exact hNY z (h2 z hz)
      · obtain ⟨k, hk, rfl⟩ := (mem_repl (by prove_def)).1 hz
        obtain ⟨hk, hkK⟩ := mem_inter.1 hk
        exact hNY _ (hKN k hkK (h2 k hk) _ ((hK k hkK).1.1.2.2 _ (hsup h3 hkK)))
    refine ⟨by rw [hs hn]; exact closedSeq_seqHull hf, fun z hz => h4 z (mem_union.2 (.inl hz)),
      fun k hk hkX => h4 _ (mem_union.2 (.inr ((mem_repl (by prove_def)).2
        ⟨k, mem_inter.2 ⟨hkX, hk⟩, rfl⟩)))⟩
  have hmono : ∀ i j, j ∈ (omega : V) → i ∈ j →
      supCls f Y K X₀ i ⊆ supCls f Y K X₀ j := fun i j hj =>
    omega_induction (P := fun j => i ∈ j → supCls f Y K X₀ i ⊆ supCls f Y K X₀ j) (by prove_def)
      (fun h => (notMem_empty _ h).elim) (fun j hj ih h => by
        rcases mem_succ.1 h with h | rfl
        · exact Subset.trans (ih h) (hsub j hj).2.1
        · exact (hsub i hj).2.1) hj
  have hmem : ∀ {z}, z ∈ bigU omega (supCls f Y K X₀) ↔
      ∃ n, n ∈ (omega : V) ∧ z ∈ supCls f Y K X₀ n := fun {z} => mem_bigU (by prove_def)
  have hXl : bigU omega (supCls f Y K X₀) ≼ᶜ l :=
    bigU_leC_ord hl hω (leC_of_subset hω) (by prove_def) fun n hn => (h1 n hn).2
  refine ⟨bigU omega (supCls f Y K X₀), fun z hz' => hmem.2 ⟨∅, empty_mem_omega, by rwa [hz]⟩,
    fun z hz => ?_, fun t ht => ?_, hXl, fun k hk hkX => ⟨hsup hXl hk, ?_⟩⟩
  · obtain ⟨n, hn, hz⟩ := hmem.1 hz
    exact (h1 n hn).1 z hz
  · obtain ⟨n, hn, ht⟩ := exists_stage_of_FinSeq (by prove_def) hmono ht
    exact hmem.2 ⟨_, succ_mem_omega hn, (hsub n hn).1 t (FinSeq_subset (hsub n hn).2.1 t ht)⟩
  -- the suprema of the sets of the sequence are cofinal in the supremum
  obtain ⟨n₀, hn₀, hkn⟩ := hmem.1 hkX
  have hkO := (hK k hk).1.1.1
  have hσO := hkO.mem (hsup hXl hk)
  have h2 : ∀ n, n ∈ (omega : V) → sUnion (supCls f Y K X₀ n ∩ k) ∈
      sUnion (bigU omega (supCls f Y K X₀) ∩ k) := fun n hn => by
    -- a later set that contains `k`
    obtain ⟨m, hm, hkm, h3⟩ : ∃ m, m ∈ (omega : V) ∧ k ∈ supCls f Y K X₀ m ∧
        supCls f Y K X₀ n ⊆ supCls f Y K X₀ m := by
      rcases (isOrd_of_mem_omega hn).trichotomy (isOrd_of_mem_omega hn₀) with h | rfl | h
      · exact ⟨n₀, hn₀, hkn, hmono _ _ hn₀ h⟩
      · exact ⟨n, hn, hkn, Subset.refl _⟩
      · exact ⟨n, hn, hmono _ _ hn h k hkn, Subset.refl _⟩
    have h4 := hsup (h1 m hm).2 hk
    refine mem_sUnion.2 ⟨_, mem_inter.2 ⟨hmem.2 ⟨_, succ_mem_omega hm, (hsub m hm).2.2 k hk hkm⟩,
      (hK k hk).1.1.2.2 _ h4⟩, ((hkO.mem (hsup (h1 n hn).2 hk)).mem_succ_iff (hkO.mem h4)).2
        fun z hz => ?_⟩
    obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz
    exact mem_sUnion.2 ⟨x, mem_inter.2 ⟨h3 x (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩, hz⟩
  have h3 : ∀ β, β ∈ sUnion (bigU omega (supCls f Y K X₀) ∩ k) →
      ∃ n, n ∈ (omega : V) ∧ β ∈ sUnion (supCls f Y K X₀ n ∩ k) := fun β hβ => by
    obtain ⟨x, hx, hβ⟩ := mem_sUnion.1 hβ
    obtain ⟨hx, hxk⟩ := mem_inter.1 hx
    obtain ⟨n, hn, hx⟩ := hmem.1 hx
    exact ⟨n, hn, mem_sUnion.2 ⟨x, mem_inter.2 ⟨hx, hxk⟩, hβ⟩⟩
  have hσl : IsLim (sUnion (bigU omega (supCls f Y K X₀) ∩ k)) :=
    ⟨hσO, ⟨_, h2 ∅ empty_mem_omega⟩, fun β hβ => by
      obtain ⟨n, hn, h4⟩ := h3 β hβ
      have h5 := hσO.mem (h2 n hn)
      exact (h5.mem h4).succ.mem_of_subset_of_mem hσO (fun z hz => by
        rcases mem_succ.1 hz with hz | rfl
        · exact h5.trans hz h4
        · exact h4) (h2 n hn)⟩
  refine Subset.antisymm (cof_subset_of_cofinal
    (f := lam omega fun n => sUnion (supCls f Y K X₀ n ∩ k)) isOrd_omega
    ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact h2 n hn) fun β hβ => ?_)
    (omega_subset_cof hσl)
  obtain ⟨n, hn, h4⟩ := h3 β hβ
  exact ⟨n, hn, by rw [app_lam hn]; exact (hσO.mem (h2 n hn)).1 β h4⟩

/-- **Separation by suprema.** Let `l` be an infinite cardinal and `K` a set of regular cardinals
greater than `l`. There are disjoint sets `S k, T k ⊆ k`, for `k ∈ K`, such that for each `m ∈ K`
and each function `f` some closed set `X ⊆ m + 1` of size `l` with `l ⊆ X` and `m ∈ X` has
`sup (X ∩ m) ∈ T m` and `sup (X ∩ k) ∈ S k` for all `k ∈ K ∩ X ∩ m`.

If `l > ω`, then `S k` and `T k` are the sets of the ordinals of cofinality `ω` and `ω₁`. If
`l = ω`, then they are disjoint stationary sets of ordinals of cofinality `ω`, and `X` is given by
the theorem of Foreman and Magidor. -/
theorem exists_sup_separation (hl : IsCard l) (hω : omega ⊆ l)
    (hK : ∀ k, k ∈ K → IsReg k ∧ l ∈ k) : ∃ S T : V,
    (∀ k, k ∈ K → ∀ δ, δ ∈ app S k → δ ∉ app T k) ∧
    ∀ m, m ∈ K → ∀ f, IsFunc f (FinSeq (succ m)) (succ m) →
      ∃ X, X ⊆ succ m ∧ ClosedSeq f X ∧ X ≼ᶜ l ∧ l ⊆ X ∧ m ∈ X ∧ sUnion (X ∩ m) ∈ app T m ∧
        ∀ k, k ∈ K → k ∈ X → k ∈ m → sUnion (X ∩ k) ∈ app S k := by
  have hωK : ∀ {k}, k ∈ K → omega ∈ k := fun hk =>
    isOrd_omega.mem_of_subset_of_mem (hK _ hk).1.1.1 hω (hK _ hk).2
  have hsm : ∀ {m k : V}, k ∈ succ m → IsOrd m → k ⊆ succ m := fun hk hm => hm.succ.1 _ hk
  rcases (isOrd_omega.subset_iff hl.1).1 hω with hωl | rfl
  · -- the ordinals of cofinality `ω` and `ω₁`
    have hω₁ : csucc (omega : V) ⊆ l := hl.csucc_subset hωl
    refine ⟨lam K fun k => sep k fun β => cof β = omega,
      lam K fun k => sep k fun β => cof β = csucc omega, fun k hk δ h1 h2 => ?_,
      fun m hm f hf => ?_⟩
    · rw [app_lam hk, mem_sep] at h1 h2
      have h3 := mem_csucc_self (isOrd_omega : IsOrd (omega : V))
      rw [← h2.2, h1.2] at h3
      exact mem_irrefl _ h3
    obtain ⟨hmr, hlm⟩ := hK m hm
    have hmO := hmr.1.1
    have hmm : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
    obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_mem (mem_succ.2 (.inr rfl) : m ∈ succ m)
    obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_and hf hf₁
    obtain ⟨e₁, he₁, h3⟩ := exists_closedSeq_lift (nonempty_iff.2 ⟨_, hlm⟩) hmm hf₂
    obtain ⟨e₂, he₂, h4⟩ := exists_closedSeq_mem hlm
    obtain ⟨e, he, h5⟩ := exists_closedSeq_and he₁ he₂
    obtain ⟨δ, hδT, hδ, hδe⟩ := exists_closedSeq_statO hmr (hωK hm)
      (statO_cof_eq (hmr.smallCard (hωK hm)) (isReg_csucc (.refl _))
        ((isOrd_csucc _).mem_of_subset_of_mem hmO hω₁ hlm)) he
    have hδc := ((mem_sep).1 hδT).2
    have hδO := hmO.mem hδ
    obtain ⟨h6, h7⟩ := h5 δ (hmO.1 _ hδ) hδe
    obtain ⟨N, hNY, hNf, hδN, hNm, -⟩ := h3 δ (hmO.1 _ hδ) h6
    obtain ⟨h8, h9⟩ := h2 N hNY hNf
    have hlδ : l ⊆ δ := hδO.1 _ (h4 δ h7)
    obtain ⟨c, hc, hcδ⟩ := exists_cofinal hδO
    rw [hδc] at hc hcδ
    have hcc : ∀ ξ, ξ ∈ csucc (omega : V) → app c ξ ∈ δ := fun ξ hξ => hc.app_mem hξ
    have hδl := isLim_of_omega_subset_cof hδO (by
      rw [hδc]; exact subset_csucc isOrd_omega)
    obtain ⟨X, h10, h11, h12, h13, h14⟩ := exists_closedSeq_cof_omega (K := sep K fun k => k ∈ m)
      (X₀ := l ∪ (upair m m ∪ repl (csucc omega) (app c))) hf hNY h8 hl.1 hω
      (fun k hk => hK k ((mem_sep).1 hk).1) (fun k hk hkN => by
        have h : k ∈ δ := by rw [← hNm]; exact mem_inter.2 ⟨hkN, ((mem_sep).1 hk).2⟩
        exact Subset.trans (hδO.1 _ h) hδN) (fun z hz => by
        rcases mem_union.1 hz with hz | hz
        · exact hδN z (hlδ z hz)
        rcases mem_union.1 hz with hz | hz
        · rw [mem_upair, or_self] at hz; exact hz ▸ h1 N h9
        · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
          exact hδN _ (hcc ξ hξ))
      (union_leC_ord hl.1 hω (.refl _) (union_leC_ord hl.1 hω (singleton_leC hω)
        ((repl_leC _).trans (leC_of_subset hω₁))))
    refine ⟨X, Subset.trans h11 hNY, h12, h13, fun z hz => h10 z (mem_union.2 (.inl hz)),
      h10 m (by simp), ?_, fun k hk hkX hkm => ?_⟩
    · have h15 : sUnion (X ∩ m) = δ := ext fun z => by
        rw [mem_sUnion]
        constructor
        · rintro ⟨x, hx, hz⟩
          have h16 : x ∈ δ := by
            rw [← hNm]; exact mem_inter.2 ⟨h11 x (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
          exact hδO.trans hz h16
        · intro hz
          obtain ⟨ξ, hξ, h16⟩ := hcδ _ (hδl.2.2 z hz)
          exact ⟨_, mem_inter.2 ⟨h10 _ (mem_union.2 (.inr (mem_union.2 (.inr
            ((mem_repl (by prove_def)).2 ⟨ξ, hξ, rfl⟩))))), hmO.trans (hcc ξ hξ) hδ⟩,
            h16 z (mem_succ.2 (.inr rfl))⟩
      rw [h15, app_lam hm]; exact hδT
    · rw [app_lam hk]
      exact (mem_sep).2 (h14 k ((mem_sep).2 ⟨hk, hkm⟩) hkX)
  · -- disjoint stationary sets
    obtain ⟨T, -, hT⟩ := exists_fn (R := fun k T => T ⊆ (sep k fun β => cof β = omega) ∧ StatO k T ∧
      StatO k (sep k fun β => cof β = omega ∧ β ∉ T)) K fun k hk =>
        exists_statO_split ((hK k hk).1.smallCard (hK k hk).2) isReg_omega (hK k hk).2
    refine ⟨lam K fun k => sep k fun β => cof β = omega ∧ β ∉ app T k, T, fun k hk δ h1 => ?_,
      fun m hm f hf => ?_⟩
    · rw [app_lam hk, mem_sep] at h1
      exact h1.2.2
    obtain ⟨hmr, hωm⟩ := hK m hm
    have hmO := hmr.1.1
    obtain ⟨f₁, hf₁, h1⟩ := exists_closedSeq_mem (mem_succ.2 (.inr rfl) : m ∈ succ m)
    obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_omega (X := succ m)
      (hmO.succ.1 _ (mem_succ.2 (.inl hωm)))
    obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_and hf₁ hf₂
    obtain ⟨g, hg, h4⟩ := exists_closedSeq_and hf hf₃
    obtain ⟨S, -, hS⟩ := exists_fn (R := fun k S => (k = m → S = app T m) ∧
      (k ≠ m → S = sep k fun β => cof β = omega ∧ β ∉ app T k)) K fun k _ => by
        by_cases h : k = m
        · exact ⟨_, fun _ => rfl, fun h' => (h' h).elim⟩
        · exact ⟨_, fun h' => (h h').elim, fun _ => rfl⟩
    obtain ⟨X, hX, h5, h6, h7⟩ := exists_closedSeq_mutuallyStat (K := sep (succ m) fun k => k ∈ K)
      (S := S) hg (fun k hk => ((mem_sep).1 hk).1) (fun k hk => by
        obtain ⟨h5, h6⟩ := (mem_sep).1 hk
        exact ⟨(hK k h6).1, (hK k h6).2, hsm h5 hmO⟩) fun k hk => by
          obtain ⟨-, h6⟩ := (mem_sep).1 hk
          obtain ⟨h7, h8, h9⟩ := hT k h6
          by_cases h : k = m
          · rw [(hS k h6).1 h, ← h]
            exact ⟨h8, fun δ hδ => (mem_sep).1 (h7 δ hδ)⟩
          · rw [(hS k h6).2 h]
            exact ⟨h9, fun δ hδ => ⟨((mem_sep).1 hδ).1, ((mem_sep).1 hδ).2.1⟩⟩
    obtain ⟨h8, h9⟩ := h4 X hX h5
    obtain ⟨h10, h11⟩ := h3 X hX h9
    have h12 := h1 X h10
    refine ⟨X, hX, h8, h6, h2 X hX h11, h12, ?_, fun k hk hkX hkm => ?_⟩
    · rw [← (hS m hm).1 rfl]
      exact h7 m ((mem_sep).2 ⟨mem_succ.2 (.inr rfl), hm⟩) h12
    · rw [app_lam hk, ← (hS k hk).2 fun h => mem_irrefl m (h ▸ hkm)]
      exact h7 k ((mem_sep).2 ⟨mem_succ.2 (.inl hkm), hk⟩) hkX

/-- **An antichain of the size-`l` tower.** The condition `[l]^l` has pairwise incompatible
extensions `a_m`, for the regular cardinals `m > l` below `α`, with `⋃ a_m = m + 1`: the condition
`a_m` consists of sets `X` with `sup (X ∩ m) ∈ T m` and `sup (X ∩ k) ∈ S k` for the regular
`k ∈ X ∩ m` greater than `l`, where the sets `S k` and `T k` are those of `exists_sup_separation`.
-/
theorem exists_isAnti_size {α : V} (h : Suits (some l) α) : ∃ A, IsAnti (tow (some l) α) A ∧
    (∀ a, a ∈ A → Pr a (pkEq l l)) ∧
    ∀ m, IsReg m → l ∈ m → m ∈ α → ∃ a, a ∈ A ∧ sUnion a = succ m := by
  obtain ⟨hl, hω, -⟩ := h.size l rfl
  obtain ⟨K, hK⟩ : ∃ K : V, ∀ k, k ∈ K ↔ k ∈ α ∧ IsReg k ∧ l ∈ k :=
    ⟨sep α fun k => IsReg k ∧ l ∈ k, fun k => by rw [mem_sep]⟩
  obtain ⟨S, T, hST, hX⟩ := exists_sup_separation hl hω fun k hk => ((hK k).1 hk).2
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun m a => ∀ X, X ∈ a ↔ X ∈ pkEq (succ m) l ∧ l ⊆ X ∧ m ∈ X ∧
    sUnion (X ∩ m) ∈ app T m ∧ ∀ k, k ∈ K → k ∈ X → k ∈ m → sUnion (X ∩ k) ∈ app S k) K
    fun m _ => ⟨sep (pkEq (succ m) l) fun X => l ⊆ X ∧ m ∈ X ∧ sUnion (X ∩ m) ∈ app T m ∧
      ∀ k, k ∈ K → k ∈ X → k ∈ m → sUnion (X ∩ k) ∈ app S k, fun X => by rw [mem_sep]⟩
  have hstat : ∀ m, m ∈ K → Stat (app F m) ∧ sUnion (app F m) = succ m := fun m hm => by
    refine IsStatIn.stat (isStatIn_iff.2 ⟨nonempty_iff.2 ⟨m, mem_succ.2 (.inr rfl)⟩,
      fun X hXF => mem_power.2 (mem_pkEq.1 ((hF m hm X).1 hXF).1).1, fun f hf => ?_⟩)
    obtain ⟨X, h1, h2, h3, h4, h5⟩ := hX m hm f hf
    exact ⟨X, (hF m hm X).2 ⟨mem_pkEq.2 ⟨h1, h3, leC_of_subset h4⟩, h4, h5⟩, mem_power.2 h1, h2⟩
  -- incompatibility
  have key : ∀ m k, m ∈ K → k ∈ K → m ∈ k → ∀ c, Stat c → Pr c (app F m) → Pr c (app F k) →
      False := fun m k hm hk hmk c hc h1 h2 => by
    rw [Pr, (hstat m hm).2] at h1
    rw [Pr, (hstat k hk).2] at h2
    obtain ⟨g, hg, h3⟩ := exists_closedSeq_mem (h1.1 m (mem_succ.2 (.inr rfl)))
    obtain ⟨Z, hZ, h4⟩ := (stat_iff.1 hc).2 g hg
    have h5 := ((hF m hm _).1 (h1.2 Z hZ)).2.2.2.1
    have h6 := ((hF k hk _).1 (h2.2 Z hZ)).2.2.2.2 m hm
      (mem_inter.2 ⟨h3 Z h4, mem_succ.2 (.inl hmk)⟩) hmk
    have hkO := ((hK k).1 hk).2.1.1.1
    have h7 : (Z ∩ succ m) ∩ m = (Z ∩ succ k) ∩ m := ext fun z => by
      simp only [mem_inter]
      exact ⟨fun hz => ⟨⟨hz.1.1, mem_succ.2 (.inl (hkO.trans hz.2 hmk))⟩, hz.2⟩,
        fun hz => ⟨⟨hz.1.1, mem_succ.2 (.inl hz.2)⟩, hz.2⟩⟩
    rw [h7] at h5
    exact hST m hm _ h6 h5
  have hmem : ∀ {a}, a ∈ repl K (app F) ↔ ∃ m, m ∈ K ∧ a = app F m := fun {a} =>
    mem_repl (by prove_def)
  refine ⟨repl K (app F), ⟨fun a ha => ?_, fun a ha b hb hne ⟨c, hc, h1, h2⟩ => ?_⟩,
    fun a ha => ?_, fun m hm hlm hmα => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hmem.1 ha
    obtain ⟨h1, h2⟩ := hstat m hm
    have h3 : app F m ⊆ pkEq (succ m) l := fun X hX => ((hF m hm X).1 hX).1
    have h4 : pkEq (succ m) l ⊆ power (succ m) := fun X hX => mem_power.2 (mem_pkEq.1 hX).1
    exact mem_tow.2 ⟨isTrans_mem_Vs h.lim (Subset.trans h3 h4) (power_mem_Vs h.lim
      (ord_mem_Vs h.lim (h.lim.2.2 _ ((hK m).1 hm).1))), h1, by rw [h2]; exact h3⟩
  · obtain ⟨m, hm, rfl⟩ := hmem.1 ha
    obtain ⟨k, hk, rfl⟩ := hmem.1 hb
    have hcs := (mem_tow.1 hc).2.1
    rcases ((hK m).1 hm).2.1.1.1.trichotomy ((hK k).1 hk).2.1.1.1 with h3 | rfl | h3
    · exact key m k hm hk h3 c hcs h1 h2
    · exact hne rfl
    · exact key k m hk hm h3 c hcs h2 h1
  · obtain ⟨m, hm, rfl⟩ := hmem.1 ha
    have hlm := ((hK m).1 hm).2
    have hU : sUnion (pkEq l l) = l := h.sUnion_subs (X := l)
      ⟨nonempty_iff.2 ⟨∅, hω _ empty_mem_omega⟩, fun γ' h' => by cases h'; exact .refl _⟩
    rw [Pr, hU, (hstat m hm).2]
    refine ⟨fun z hz => mem_succ.2 (.inl (hlm.1.1.1.trans hz hlm.2)), fun X hX => ?_⟩
    have h1 : X ∩ l = l := ext fun z => by
      rw [mem_inter]
      exact ⟨fun hz => hz.2, fun hz => ⟨((hF m hm X).1 hX).2.1 z hz, hz⟩⟩
    rw [h1]; exact mem_pkEq.2 ⟨Subset.refl _, .refl _, .refl _⟩
  · have h1 := (hK m).2 ⟨hmα, hm, hlm⟩
    exact ⟨_, hmem.2 ⟨m, h1, rfl⟩, (hstat m h1).2⟩

end Larson2012
