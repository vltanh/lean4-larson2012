module

public import Larson2012.External.Presat.Measurable
public import SetModel.SetTheory.BrouwerKleene
public import SetModel.UniversallyBaire.Trees

/-!
# Iterated measures along finite linear orders

D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970).

Let `U` be a `κ`-complete ultrafilter on `κ`, let `D ⊆ ω`, and let `R` be a well-order of `D`. A
selector `S` gives a set `S(k, w) ∈ U` for every `k < ω` and every partial function `w` from `ω` to
`κ`. A function `v : D → κ` is generic for `S` if `v(k) ∈ S(k, v ↾ {l : l R k})` for all `k ∈ D`.

* `itMeas U κ R D`: the set of the `A ⊆ κ^D` that contain all generic functions for some selector.
  For a finite set `D = {k_0 R k_1 R ⋯ R k_{m-1}}` it is the iterated measure, with `A ∈ itMeas` if
  and only if for `U`-almost all `α_0`, for `U`-almost all `α_1`, and so on, the function
  `k_i ↦ α_i` belongs to `A`.
* `exists_gen`: every selector has a generic function.
* `Gen.rst`: restrictions of generic functions are generic.
* `isComplUF_itMeas`: for `n < ω`, `itMeas U κ R n` is a `κ`-complete ultrafilter on `κ^n`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {U κ S S' R R' D D' J v : V} {n : ℕ}

/-- `S` is a **selector**: `S(k, w) ∈ U` for `k < ω` and every partial function `w` from `ω` to
`κ`. -/
def IsSel (U κ S : V) : Prop :=
  ∀ k w, k ∈ (omega : V) → w ∈ power (prod omega κ) → app S (opair k w) ∈ U

@[defn] protected theorem DP.isSel {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsSel (f c) (g c) (h c) := by unfold Larson2012.IsSel; prove_def

/-- The set of the elements of `D` that are before `k` in the order `R`. -/
noncomputable def prR (R D k : V) : V := sep D fun l => opair l k ∈ R

@[defn] protected theorem DT.prR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => prR (f c) (g c) (h c) := by unfold Larson2012.prR; prove_def

theorem mem_prR {k l : V} : l ∈ prR R D k ↔ l ∈ D ∧ opair l k ∈ R := mem_sep

theorem prR_subset (R D k : V) : prR R D k ⊆ D := fun _ h => ((mem_sep).1 h).1

/-- The function `v : D → κ` is **generic** for the selector `S` at the elements of `D ∖ J`. -/
def Gen (κ R D S J v : V) : Prop := IsFunc v D κ ∧
  ∀ k, k ∈ D → k ∉ J → app v k ∈ app S (opair k (rst v (prR R D k)))

@[defn] protected theorem DP.gen {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Gen (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold Larson2012.Gen; prove_def

/-- The sets that contain all generic functions for some selector. -/
noncomputable def itMeas (U κ R D : V) : V :=
  sep (power (funcs D κ)) fun A => ∃ S, IsSel U κ S ∧ ∀ v, Gen κ R D S ∅ v → v ∈ A

@[defn] protected theorem DT.itMeas {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => itMeas (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold Larson2012.itMeas; prove_def

theorem mem_itMeas {A : V} : A ∈ itMeas U κ R D ↔ A ⊆ funcs D κ ∧
    ∃ S, IsSel U κ S ∧ ∀ v, Gen κ R D S ∅ v → v ∈ A := by
  rw [itMeas, mem_sep, mem_power]

theorem rst_mem_partial (hD : D ⊆ omega) (hv : IsFunc v D κ) (J : V) :
    rst v J ∈ power (prod omega κ) := mem_power.2 fun p hp => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hv.1 p (rst_subset p hp))
  exact opair_mem_prod.2 ⟨hD a ha, hb⟩

/-- **Restrictions of generic functions.** If `v : D → κ` is generic for `S`, `D' ⊆ D`, the orders
`R` and `R'` agree on `D'`, and `S(k, w) ⊆ S'(k, w ↾ D')`, then `v ↾ D'` is generic for `S'`. -/
theorem Gen.rst (h : Gen κ R D S ∅ v) (hD : D ⊆ omega) (hD' : D' ⊆ D)
    (hR : ∀ k l, k ∈ D' → l ∈ D' → (opair l k ∈ R' ↔ opair l k ∈ R))
    (hS : ∀ k w, k ∈ D' → w ∈ power (prod omega κ) →
      app S (opair k w) ⊆ app S' (opair k (SetModel.rst w D'))) :
    Gen κ R' D' S' ∅ (SetModel.rst v D') := by
  refine ⟨h.1.rst hD', fun k hk hk0 => ?_⟩
  have h1 := hS k _ hk (rst_mem_partial hD h.1 (prR R D k)) _ (h.2 k (hD' k hk) hk0)
  rw [h.1.app_rst hD' hk, rst_rst (prR_subset _ _ _)]
  refine (?_ : SetModel.rst (SetModel.rst v (prR R D k)) D' = SetModel.rst v (prR R' D' k)) ▸ h1
  refine ext fun p => ?_
  rw [mem_rst_iff, mem_rst_iff, mem_rst_iff, and_assoc]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha, b, rfl⟩, a', ha', b', h2⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact ⟨a, mem_prR.2 ⟨ha', (hR k a hk ha').2 (mem_prR.1 ha).2⟩, b, rfl⟩
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨h2, h3⟩ := mem_prR.1 ha
    exact ⟨⟨a, mem_prR.2 ⟨hD' a h2, (hR k a hk h2).1 h3⟩, b, rfl⟩, a, h2, b, rfl⟩

end ZF

variable [IsZFC V] {U κ S R D n : V}

/-- **Every selector has a generic function**, for a well-order. It is defined by recursion along
the order. -/
theorem exists_gen (hR : IsWellOn R D) (hD : D ⊆ omega) (hU : IsComplUF U κ κ)
    (hS : IsSel U κ S) : ∃ v, Gen κ R D S ∅ v := by
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun p α => α ∈ app S p)
      (prod omega (power (prod omega κ))) fun p hp => by
    obtain ⟨k, w, hk, hw, rfl⟩ := mem_prod.1 hp
    exact hU.nonempty_of_mem (hS k w hk hw)
  let r : V := wrk R D
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun ξ k => k ∈ D ∧ app r k = ξ) (ran r) fun ξ hξ =>
    hR.mem_ran_wrk.1 hξ
  have hqr : ∀ k, k ∈ D → app q (app r k) = k := fun k hk => by
    obtain ⟨h1, h2⟩ := hq _ (hR.mem_ran_wrk.2 ⟨k, hk, rfl⟩)
    exact hR.wrk_inj h1 hk h2
  let H : V → V → V := fun ξ g =>
    app c (opair (app q ξ) (lam (sep D fun l => app r l ∈ ξ) fun l => app g (app r l)))
  let v : V := lam D fun k => recV H (app r k)
  have hv : ∀ k, k ∈ D → app v k = app c (opair k (rst v (prR R D k))) := fun k hk => by
    rw [show app v k = _ from app_lam hk, recV_eq (H := H) _ (by prove_def)]
    change app c (opair (app q (app r k)) _) = _
    rw [hqr k hk]
    refine congrArg (fun w => app c (opair k w)) ?_
    have h1 : (sep D fun l => app r l ∈ app r k) = prR R D k :=
      sep_iff_congr fun l hl => hR.wrk_mem_iff hl hk
    rw [h1]
    refine (isFn_lam _).ext ((isFn_lam D).rst (prR_subset R D k)) fun l hl => ?_
    obtain ⟨h2, h3⟩ := (mem_sep).1 hl
    rw [app_lam hl, app_lam ((hR.wrk_mem_iff h2 hk).2 h3),
      (isFn_lam D).app_rst (prR_subset R D k) hl, app_lam h2]
  have key : ∀ k, k ∈ D → IsFunc (rst v (prR R D k)) (prR R D k) κ := by
    intro k hk
    refine hR.induction (P := fun k => IsFunc (rst v (prR R D k)) (prR R D k) κ)
      (fun k _ ih => ((isFn_lam D).rst (prR_subset R D k)).isFunc fun l hl => ?_) hk
    obtain ⟨h2, h3⟩ := (mem_sep).1 hl
    have h4 : rst v (prR R D l) ∈ power (prod omega κ) := by
      have h5 := rst_mem_partial (fun z hz => hD z (prR_subset R D l z hz)) (ih l h2 h3)
        (prR R D l)
      rwa [rst_rst (Subset.refl _)] at h5
    rw [(isFn_lam D).app_rst (prR_subset R D k) hl]
    change app v l ∈ κ
    rw [hv l h2]
    exact hU.subset _ (hS l _ (hD l h2) h4) _ (hc _ (opair_mem_prod.2 ⟨hD l h2, h4⟩))
  have hvS : ∀ k, k ∈ D → app v k ∈ app S (opair k (rst v (prR R D k))) ∧ app v k ∈ κ :=
      fun k hk => by
    have h4 : rst v (prR R D k) ∈ power (prod omega κ) := by
      have h5 := rst_mem_partial (fun z hz => hD z (prR_subset R D k z hz)) (key k hk)
        (prR R D k)
      rwa [rst_rst (Subset.refl _)] at h5
    have h6 := hc _ (opair_mem_prod.2 ⟨hD k hk, h4⟩)
    rw [← hv k hk] at h6
    exact ⟨h6, hU.subset _ (hS k _ (hD k hk) h4) _ h6⟩
  exact ⟨v, (isFn_lam D).isFunc fun k hk => (hvS k hk).2, fun k hk _ => (hvS k hk).1⟩

/-- A definable family of sets of `U` gives a selector. -/
theorem exists_isSel {F : V → V → V}
    (h : ∀ k w, k ∈ (omega : V) → w ∈ power (prod omega κ) → F k w ∈ U)
    (hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def) :
    ∃ S, IsSel U κ S ∧
      ∀ k w, k ∈ (omega : V) → w ∈ power (prod omega κ) → app S (opair k w) = F k w := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have h1 : ∀ k w, k ∈ (omega : V) → w ∈ power (prod omega κ) →
      app (lam (prod omega (power (prod omega κ))) fun p => F (pfst p) (psnd p)) (opair k w) =
        F k w := fun k w hk hw => by
    rw [app_lam (opair_mem_prod.2 ⟨hk, hw⟩), pfst_opair, psnd_opair]
  exact ⟨_, fun k w hk hw => (h1 k w hk hw).symm ▸ h k w hk hw, h1⟩

theorem sep_mem_self {A : V} (hU : IsComplUF U κ κ) (hA : A ∈ U) : sep κ (fun α => α ∈ A) ∈ U := by
  rwa [show sep κ (fun α => α ∈ A) = A from ext fun α =>
    (mem_sep).trans (and_iff_right_of_imp fun h => hU.subset _ hA α h)]

/-- For some selector, `B` contains the functions that agree with `v₀` on `J` and are generic
outside of `J`. -/
def DecOn (U κ R n J v₀ B : V) : Prop :=
  ∃ S, IsSel U κ S ∧ ∀ v, Gen κ R n S J v → rst v J = rst v₀ J → v ∈ B

@[defn] protected theorem DP.decOn {m : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin m → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => DecOn (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by
  unfold Larson2012.DecOn; prove_def

/-- One step of the iteration: if for almost all `α` the set `B` contains the generic functions with
the value `α` at `k`, then it contains the generic functions. -/
theorem DecOn.step {J J' k v₀ B : V} (hR : IsWellOn R n) (hn : n ⊆ omega) (hk : k ∈ n)
    (hJ : J = prR R n k) (hJ' : ∀ l, l ∈ n → (l ∈ J' ↔ l ∈ J ∨ l = k))
    (hJn : J' ⊆ n) (hX : sep κ (fun α => ∃ v', IsFunc v' n κ ∧ rst v' J = rst v₀ J ∧
      app v' k = α ∧ DecOn U κ R n J' v' B) ∈ U) : DecOn U κ R n J v₀ B := by
  have hJ0 : J ⊆ n := hJ ▸ prR_subset R n k
  have hkJ : k ∉ J := fun h => hR.irrefl hk (mem_prR.1 (hJ ▸ h)).2
  generalize hXd : sep κ (fun α => ∃ v', IsFunc v' n κ ∧ rst v' J = rst v₀ J ∧
      app v' k = α ∧ DecOn U κ R n J' v' B) = X at hX
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun α S => IsSel U κ S ∧ ∀ v, Gen κ R n S J' v →
      rst v J = rst v₀ J → app v k = α → v ∈ B) X fun α hα => by
    rw [← hXd] at hα
    obtain ⟨-, v', hv', h1, h2, S, hS, h3⟩ := (mem_sep).1 hα
    refine ⟨S, hS, fun v hv h4 h5 => h3 v hv ?_⟩
    refine (hv.1.rst hJn).ext (hv'.rst hJn) fun l hl => ?_
    rw [hv.1.app_rst hJn hl, hv'.app_rst hJn hl]
    rcases (hJ' l (hJn l hl)).1 hl with h6 | rfl
    · rw [← hv.1.app_rst hJ0 h6, h4, ← h1, hv'.app_rst hJ0 h6]
    · rw [h5, h2]
  obtain ⟨S, -, hS⟩ := exists_fn (R := fun p y => y ∈ U ∧ (pfst p = k → y = X) ∧
      (pfst p ≠ k → app (psnd p) k ∈ X → y = app (app F (app (psnd p) k)) p))
      (prod omega (power (prod omega κ))) fun p hp => by
    obtain ⟨l, w, hl, hw, rfl⟩ := mem_prod.1 hp
    simp only [pfst_opair, psnd_opair]
    by_cases h1 : l = k
    · exact ⟨X, hX, fun _ => rfl, fun h => (h h1).elim⟩
    by_cases h2 : app w k ∈ X
    · exact ⟨_, (hF _ h2).1 l w hl hw, fun h => (h1 h).elim, fun _ _ => rfl⟩
    · exact ⟨X, hX, fun _ => rfl, fun _ h => (h2 h).elim⟩
  refine ⟨S, fun l w hl hw => (hS _ (opair_mem_prod.2 ⟨hl, hw⟩)).1, fun v hv h1 => ?_⟩
  have hp : ∀ l, l ∈ n → opair l (rst v (prR R n l)) ∈
      prod omega (power (prod omega κ)) := fun l hl =>
    opair_mem_prod.2 ⟨hn l hl, rst_mem_partial hn hv.1 _⟩
  have h2 : app v k ∈ X := by
    have h3 := hv.2 k hk hkJ
    rwa [(hS _ (hp k hk)).2.1 (pfst_opair _ _)] at h3
  refine (hF _ h2).2 v ⟨hv.1, fun l hl hlJ => ?_⟩ h1 rfl
  have h3 : l ∉ J := fun h => hlJ ((hJ' l hl).2 (.inl h))
  have h4 : l ≠ k := fun h => hlJ ((hJ' l hl).2 (.inr h))
  have h5 : k ∈ prR R n l := mem_prR.2 ⟨hk, ((hR.2.1 k hk l hl).resolve_right fun h6 => by
    rcases h6 with h6 | h6
    · exact h4 h6.symm
    · exact h3 (hJ ▸ mem_prR.2 ⟨hl, h6⟩))⟩
  have h6 := hv.2 l hl h3
  have h7 : app (rst v (prR R n l)) k = app v k := hv.1.app_rst (prR_subset R n l) h5
  rwa [(hS _ (hp l hl)).2.2 (by rwa [pfst_opair]) (by rwa [psnd_opair, h7]), psnd_opair,
    h7] at h6

/-- The iterated measure decides every set. The proof is by induction along the order, from the last
element to the first one. -/
theorem itMeas_ultra {A : V} (hR : IsWellOn R n) (hn : n ∈ (omega : V)) (hU : IsComplUF U κ κ)
    (hA : A ⊆ funcs n κ) : A ∈ itMeas U κ R n ∨ funcs n κ \ A ∈ itMeas U κ R n := by
  have hnω := mem_omega_subset hn
  let r : V := wrk R n
  let m : V := ran r
  have hm : m ∈ (omega : V) := hR.ran_wrk_mem isCard_omega ⟨n, hn, .refl _⟩
  let J : V → V := fun i => sep n fun l => app r l ∈ i
  have hJn : ∀ i, J i ⊆ n := fun i l hl => ((mem_sep).1 hl).1
  have key : ∀ i, i ∈ (omega : V) → i ⊆ m → (∀ v₀, IsFunc v₀ n κ → DecOn U κ R n (J i) v₀ A ∨
      DecOn U κ R n (J i) v₀ (funcs n κ \ A)) → ∀ v₀, IsFunc v₀ n κ →
        DecOn U κ R n (J ∅) v₀ A ∨ DecOn U κ R n (J ∅) v₀ (funcs n κ \ A) := by
    intro i hi
    refine omega_induction (P := fun i => i ⊆ m → (∀ v₀, IsFunc v₀ n κ →
      DecOn U κ R n (J i) v₀ A ∨ DecOn U κ R n (J i) v₀ (funcs n κ \ A)) → ∀ v₀, IsFunc v₀ n κ →
        DecOn U κ R n (J ∅) v₀ A ∨ DecOn U κ R n (J ∅) v₀ (funcs n κ \ A)) (by prove_def)
      (fun _ h => h) (fun i _ ih him h => ih (fun z hz => him z (mem_succ.2 (.inl hz)))
        fun v₀ hv₀ => ?_) hi
    obtain ⟨k, hk, hki⟩ := hR.mem_ran_wrk.1 (him i (mem_succ.2 (.inr rfl)))
    have hki : app r k = i := hki
    have hJ : J i = prR R n k := sep_iff_congr fun l hl => by
      rw [← hki]; exact hR.wrk_mem_iff hl hk
    have hJ' : ∀ l, l ∈ n → (l ∈ J (succ i) ↔ l ∈ J i ∨ l = k) := fun l hl => by
      rw [show l ∈ J (succ i) ↔ _ from mem_sep, show l ∈ J i ↔ _ from mem_sep, mem_succ]
      simp only [hl, true_and]
      exact or_congr_right ⟨fun h1 => hR.wrk_inj hl hk (h1.trans hki.symm), fun h1 => h1 ▸ hki⟩
    have hkJ : k ∉ J i := fun h => hR.irrefl hk (mem_prR.1 (hJ ▸ h)).2
    have hv : ∀ α, α ∈ κ → ∃ v', IsFunc v' n κ ∧ rst v' (J i) = rst v₀ (J i) ∧ app v' k = α :=
        fun α hα => by
      obtain ⟨v', hv', h1⟩ := exists_fn (R := fun l β => β ∈ κ ∧ (l = k → β = α) ∧
          (l ≠ k → β = app v₀ l)) n fun l hl => by
        by_cases h1 : l = k
        · exact ⟨α, hα, fun _ => rfl, fun h => (h h1).elim⟩
        · exact ⟨_, hv₀.app_mem hl, fun h => (h1 h).elim, fun _ => rfl⟩
      have h2 : IsFunc v' n κ := hv'.isFunc fun l hl => (h1 l hl).1
      refine ⟨v', h2, (h2.rst (hJn i)).ext (hv₀.rst (hJn i)) fun l hl => ?_, (h1 k hk).2.1 rfl⟩
      rw [h2.app_rst (hJn i) hl, hv₀.app_rst (hJn i) hl]
      exact (h1 l (hJn i l hl)).2.2 fun h3 => hkJ (h3 ▸ hl)
    rcases hU.ae_or_not (fun α => ∃ v', IsFunc v' n κ ∧ rst v' (J i) = rst v₀ (J i) ∧
      app v' k = α ∧ DecOn U κ R n (J (succ i)) v' A) with h1 | h1
    · exact .inl (DecOn.step hR hnω hk hJ hJ' (hJn _) h1)
    · refine .inr (DecOn.step hR hnω hk hJ hJ' (hJn _) (hU.ae_mono h1 fun α hα h2 => ?_))
      obtain ⟨v', h3, h4, h5⟩ := hv α hα
      exact ⟨v', h3, h4, h5, (h v' h3).resolve_left fun h6 => h2 ⟨v', h3, h4, h5, h6⟩⟩
  obtain ⟨S₀, hS₀, -⟩ := exists_isSel (F := fun _ _ => κ) fun _ _ _ _ => hU.univ_mem
  obtain ⟨v₀, hv₀⟩ := exists_gen hR hnω hU hS₀
  have hJ0 : J ∅ = ∅ := eq_empty_iff.2 fun l hl => notMem_empty _ ((mem_sep).1 hl).2
  have hJm : J m = n := ext fun l => ⟨fun hl => hJn m l hl, fun hl =>
    (mem_sep).2 ⟨hl, hR.mem_ran_wrk.2 ⟨l, hl, rfl⟩⟩⟩
  have h1 := key m hm (Subset.refl m) (fun v₀ hv₀ => by
    rw [hJm]
    have h2 : ∀ v, Gen κ R n S₀ n v → rst v n = rst v₀ n → v = v₀ := fun v hv h => by
      rwa [hv.1.rst_self, hv₀.rst_self] at h
    by_cases h3 : v₀ ∈ A
    · exact .inl ⟨S₀, hS₀, fun v hv h => h2 v hv h ▸ h3⟩
    · exact .inr ⟨S₀, hS₀, fun v hv h => h2 v hv h ▸ mem_sdiff.2 ⟨mem_funcs.2 hv₀, h3⟩⟩) v₀ hv₀.1
  rw [hJ0] at h1
  have h2 : ∀ B, B ⊆ funcs n κ → DecOn U κ R n ∅ v₀ B → B ∈ itMeas U κ R n :=
    fun B hB ⟨S, hS, h3⟩ => mem_itMeas.2 ⟨hB, S, hS, fun v hv =>
      h3 v hv (by rw [rst_empty, rst_empty])⟩
  exact h1.imp (h2 A hA) (h2 _ fun z hz => (mem_sdiff.1 hz).1)

/-- **The iterated measure is a `κ`-complete ultrafilter.** -/
theorem isComplUF_itMeas (hR : IsWellOn R n) (hn : n ∈ (omega : V)) (hU : IsComplUF U κ κ) :
    IsComplUF (itMeas U κ R n) κ (funcs n κ) where
  subset A hA := (mem_itMeas.1 hA).1
  empty_notMem h := by
    obtain ⟨-, S, hS, h1⟩ := mem_itMeas.1 h
    obtain ⟨v, hv⟩ := exists_gen hR (mem_omega_subset hn) hU hS
    exact notMem_empty v (h1 v hv)
  mono A B hA hAB hB := by
    obtain ⟨-, S, hS, h1⟩ := mem_itMeas.1 hA
    exact mem_itMeas.2 ⟨hB, S, hS, fun v hv => hAB v (h1 v hv)⟩
  ultra A hA := itMeas_ultra hR hn hU hA
  complete γ f hγ hf := by
    obtain ⟨F, -, hF⟩ := exists_fn (R := fun ξ S => IsSel U κ S ∧
      ∀ v, Gen κ R n S ∅ v → v ∈ app f ξ) γ fun ξ hξ => (mem_itMeas.1 (hf.app_mem hξ)).2
    obtain ⟨S, hS, h1⟩ := exists_isSel (U := U) (κ := κ) (F := fun k w => sep κ fun α =>
        ∀ ξ, ξ ∈ γ → α ∈ app (app F ξ) (opair k w)) fun k w hk hw =>
      hU.ball ⟨γ, hγ, .refl _⟩ (R := fun ξ α => α ∈ app (app F ξ) (opair k w)) fun ξ hξ =>
        sep_mem_self hU ((hF ξ hξ).1 k w hk hw)
    refine mem_itMeas.2 ⟨fun v hv => ((mem_sep).1 hv).1, S, hS, fun v hv =>
      (mem_sep).2 ⟨mem_funcs.2 hv.1, fun ξ hξ => (hF ξ hξ).2 v ⟨hv.1, fun k hk hk0 => ?_⟩⟩⟩
    have h2 := hv.2 k hk hk0
    rw [h1 k _ (mem_omega_subset hn k hk) (rst_mem_partial (mem_omega_subset hn) hv.1 _)] at h2
    exact ((mem_sep).1 h2).2 ξ hξ

/-- The iterated measures project to each other: a set of the measure for a restriction of the order
lifts. -/
theorem itMeas_lift {R' D' A : V} (hD : D ⊆ omega) (hD' : D' ⊆ D)
    (hR : ∀ k l, k ∈ D' → l ∈ D' → (opair l k ∈ R' ↔ opair l k ∈ R))
    (hA : A ∈ itMeas U κ R' D') :
    sep (funcs D κ) (fun v => rst v D' ∈ A) ∈ itMeas U κ R D := by
  obtain ⟨-, S, hS, h1⟩ := mem_itMeas.1 hA
  obtain ⟨S', hS', h2⟩ := exists_isSel (U := U) (κ := κ) (F := fun k w =>
    app S (opair k (rst w D'))) fun k w hk hw =>
      hS k _ hk (mem_power.2 (Subset.trans rst_subset (mem_power.1 hw)))
  refine mem_itMeas.2 ⟨fun v hv => ((mem_sep).1 hv).1, S', hS', fun v hv =>
    (mem_sep).2 ⟨mem_funcs.2 hv.1, h1 _ (hv.rst hD hD' hR fun k w hk hw => ?_)⟩⟩
  rw [h2 k w (hD k (hD' k hk)) hw]
  exact Subset.refl _

/-- **Threads.** If `R` is a well-order of `ω`, then there is a thread through every sequence of
sets `A_n ⊆ κ^n` of the iterated measures for the restrictions of `R`. -/
theorem exists_thread_itMeas {R' A : V} (hR : IsWellOn R omega) (hU : IsComplUF U κ κ)
    (hω : omega ∈ κ) (hR' : ∀ n, n ∈ (omega : V) → ∀ k l, k ∈ n → l ∈ n →
      (opair l k ∈ app R' n ↔ opair l k ∈ R))
    (hA : ∀ n, n ∈ (omega : V) → app A n ∈ itMeas U κ (app R' n) n) :
    ∃ v, IsFunc v omega κ ∧ ∀ n, n ∈ (omega : V) → rst v n ∈ app A n := by
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun n S => IsSel U κ S ∧
    ∀ v, Gen κ (app R' n) n S ∅ v → v ∈ app A n) omega fun n hn => (mem_itMeas.1 (hA n hn)).2
  obtain ⟨S, hS', hS⟩ := exists_isSel (U := U) (κ := κ) (F := fun k w => sep κ fun α =>
      ∀ n, n ∈ (omega : V) → α ∈ app (app F n) (opair k (rst w n))) fun k w hk hw =>
    hU.ball ⟨_, hω, .refl _⟩ (R := fun n α => α ∈ app (app F n) (opair k (rst w n))) fun n hn =>
      sep_mem_self hU ((hF n hn).1 k (rst w n) hk
        (mem_power.2 (Subset.trans rst_subset (mem_power.1 hw))))
  obtain ⟨v, hv⟩ := exists_gen hR (Subset.refl _) hU hS'
  refine ⟨v, hv.1, fun n hn => (hF n hn).2 _ (hv.rst (Subset.refl _) (mem_omega_subset hn)
    (hR' n hn) fun k w hk hw α hα => ?_)⟩
  rw [hS k w (mem_omega_subset hn k hk) hw] at hα
  exact ((mem_sep).1 hα).2 n hn

/-- Almost all functions preserve the order. -/
theorem itMeas_increasing (hU : IsMeasOn U κ) (hn : n ⊆ omega) :
    sep (funcs n κ) (fun v => ∀ k l, k ∈ n → l ∈ n → opair l k ∈ R → app v l ∈ app v k) ∈
      itMeas U κ R n := by
  obtain ⟨S, hS, h1⟩ := exists_isSel (U := U) (κ := κ) (F := fun _ w => sep κ fun α =>
      ∀ l, l ∈ (omega : V) → app w l ∈ κ → app w l ∈ α) fun k w _ _ =>
    hU.compl.ball ⟨_, hU.omega_mem, .refl _⟩ (R := fun l α => app w l ∈ κ → app w l ∈ α)
      fun l _ => by
    by_cases h2 : app w l ∈ κ
    · exact hU.compl.ae_mono (hU.ae_gt h2) fun _ _ h _ => h
    · exact hU.compl.ae_of_forall fun _ _ h => (h2 h).elim
  refine mem_itMeas.2 ⟨fun v hv => ((mem_sep).1 hv).1, S, hS, fun v hv =>
    (mem_sep).2 ⟨mem_funcs.2 hv.1, fun k l hk hl hlk => ?_⟩⟩
  have h2 := hv.2 k hk (notMem_empty k)
  rw [h1 k _ (hn k hk) (rst_mem_partial hn hv.1 _)] at h2
  have h3 := ((mem_sep).1 h2).2 l (hn l hl)
  rw [hv.1.app_rst (prR_subset R n k) (mem_prR.2 ⟨hl, hlk⟩)] at h3
  exact h3 (hv.1.app_mem hl)

end Larson2012
