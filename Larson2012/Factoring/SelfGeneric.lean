module

public import SetModel.StationaryTower.CaptureChain
public import Larson2012.Factoring.Restriction
public import Larson2012.Wellfoundedness.CapturingChains

/-!
# Elementary submodels that are generic for a tower

The construction in the proof of Lemma 5.1. An elementary submodel `X` of `V_θ` is extended in `ω`
steps, such that every predense set of `ℚ_{<δ}` in one of the sets of the sequence is captured at a
later step.

* `exists_omega_chain`: the sequence `⟨X_i : i < ω⟩` with the ordinals `ξ_i`. The enumerations `e_i`
  and the bookkeeping function `π` are those of `exists_dc_tasks`.
* `exists_tower_chain`: a sequence of `ω` extensions, one for each of the towers below `δ_n`,
  `n < ω`.
* `IsClubFun`: a function whose closed sets witness that `D ∩ V_l` is semi-proper.
* `exists_selfGeneric`: every countable `X ≺ V_θ` with the necessary parameters has a countable
  extension that captures each predense set of `ℚ_{<δ}` in it, with the same trace on `V_ξ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {X Y l ξ d : V}

/-- If `X ⊆ Y` have the same trace on `V_ξ`, then they have the same trace on `⋃ d`, for
`d ∈ V_ξ`. -/
theorem inter_sUnion_eq_of_inter_Vs (hξ : IsOrd ξ) (h : Y ∩ Vs ξ = X ∩ Vs ξ) (hd : d ∈ Vs ξ) :
    Y ∩ sUnion d = X ∩ sUnion d := by
  have hT := isTrans_Vs hξ
  have h1 : ∀ z, z ∈ sUnion d → z ∈ Vs ξ := fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact hT y (hT d hd y hy) z hz
  refine ext fun z => ?_
  simp only [mem_inter]
  refine and_congr_left fun hz => ?_
  have h2 : z ∈ Y ∩ Vs ξ ↔ z ∈ X ∩ Vs ξ := by rw [h]
  simpa only [mem_inter, h1 z hz, and_true] using h2

/-- If `Y` end-extends `X` below `V_l`, then they have the same trace on `V_ξ`, for an ordinal
`ξ ∈ X` below `l`. -/
theorem EndExtends.inter_Vs_eq (hl : IsLim l) (h : EndExtends (Y ∩ Vs l) (X ∩ Vs l)) (hξ : ξ ∈ X)
    (hξl : ξ ∈ l) : Y ∩ Vs ξ = X ∩ Vs ξ := by
  have hξO := hl.1.mem hξl
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_inter.1 hz
    refine mem_inter.2 ⟨(mem_inter.1 ((endExtends_iff.1 h).2 z (mem_inter.2 ⟨h1,
      Vs_mono hξO hl.1 (hl.1.1 _ hξl) z h2⟩) ?_)).1, h2⟩
    have h3 := rk_mem (mem_inter.2 ⟨hξ, ord_mem_Vs hl hξl⟩)
    rw [rk_ord hξO] at h3
    exact (isOrd_rk _).trans ((mem_Vs hξO).1 h2) h3
  · exact mem_inter.2 ⟨(mem_inter.1 (h.1 z (mem_inter.2 ⟨(mem_inter.1 hz).1,
      Vs_mono hξO hl.1 (hl.1.1 _ hξl) z (mem_inter.1 hz).2⟩))).1, (mem_inter.1 hz).2⟩

/-- The function `f` witnesses that `D ∩ V_l` is semi-proper: its closed sets of the right size
belong to `sp(D ∩ V_l)`. -/
def IsClubFun (o : Option V) (l D f : V) : Prop :=
  IsFunc f (FinSeq (Vs (succ l))) (Vs (succ l)) ∧ ∀ Z, Z ∈ subs o (Vs (succ l)) → SizeLt Z l →
    ClosedSeq f Z → Z ∈ sp l (D ∩ Vs l)

@[defn] protected theorem DP.isClubFun (o : Option V) {f g h : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) (hh : DT h) : DP fun c => IsClubFun o (f c) (g c) (h c) := by
  unfold IsClubFun; prove_def

end ZF

section ZFC

variable [IsZFC V] {o : Option V} {δ θ l ξ D X : V}

/-- The union of an increasing sequence of elementary submodels `F_i` of `V_θ`, where the step from
`F_i` to `F_{i+1}` does not change the trace on `V_{E_i}`, for increasing ordinals `E_i`. -/
theorem isElemSub_bigU_omega {F E : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hE : DT fun c : Fin 1 → V => E (c 0))
    (h : ∀ i, i ∈ (omega : V) → IsElemSub (F i) (Vs θ) ∧ IsOrd (E i))
    (h1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i) ∧ E i ⊆ E (succ i) ∧
      F (succ i) ∩ Vs (E i) = F i ∩ Vs (E i)) :
    IsElemSub (bigU omega F) (Vs θ) ∧ (∀ i, i ∈ (omega : V) → F i ⊆ bigU omega F ∧
      bigU omega F ∩ Vs (E i) = F i ∩ Vs (E i)) ∧
    ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → E i ⊆ E j := by
  refine ⟨IsElemSub.bigU_chain hF (nonempty_iff.2 ⟨∅, empty_mem_omega⟩) (fun i hi j hj => ?_)
    fun i hi => (h i hi).1, fun i hi => ⟨fun z hz => (mem_bigU hF).2 ⟨i, hi, hz⟩,
      bigU_inter_Vs hF hE (fun i hi => (h i hi).2) (fun i hi => (h1 i hi).2.1)
        (fun i hi => (h1 i hi).1) (fun i hi => (h1 i hi).2.2) hi⟩,
    fun i j hi hj => subset_of_omega hE (fun i hi => (h1 i hi).2.1) hi hj⟩
  have h4 := fun {i j} hi hj => subset_of_omega (i := i) (j := j) hF (fun i hi => (h1 i hi).1) hi hj
  rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h | rfl | h
  · exact .inl (h4 hi hj ((isOrd_of_mem_omega hj).1 _ h))
  · exact .inl (Subset.refl _)
  · exact .inr (h4 hj hi ((isOrd_of_mem_omega hi).1 _ h))

/-- **The sequence in the proof of Lemma 5.1.** The elements of `S` are pairs `(X, ξ)` of an
elementary submodel `X` of `V_θ` and an ordinal `ξ`, and each of them has a countable set `Z` of
tasks. A task `t` at `(X, ξ)` asks to capture the sets `D` with `K t (X, ξ) D`. If it can be carried
out by an extension `(Y, ζ)` with `Y ∩ V_ξ = X ∩ V_ξ`, where the captured conditions are in `V_ζ`,
then there is a sequence `⟨(X_i, ξ_i) : i < ω⟩` in which every task of `(X_j, ξ_j)` is carried out
at some step `i ≥ j`. The union of the `X_i` is an elementary submodel of `V_θ` with the trace of
`X_i` on `V_{ξ_i}`, and it captures the same sets. -/
theorem exists_omega_chain {S s₀ : V} {Z : V → V} {K : V → V → V → Prop}
    (hZ : DT fun c : Fin 1 → V => Z (c 0)) (hK : DP fun c : Fin 3 → V => K (c 0) (c 1) (c 2))
    (h0 : s₀ ∈ S) (hS : ∀ x, x ∈ S → IsElemSub (pfst x) (Vs θ) ∧ IsOrd (psnd x))
    (hZω : ∀ x, x ∈ S → Z x ≼ᶜ omega) (hZ0 : ∀ x, x ∈ S → ∃ t, t ∈ Z x)
    (step : ∀ t x, x ∈ S → t ∈ Z x → ∃ y, y ∈ S ∧ Z x ⊆ Z y ∧ pfst x ⊆ pfst y ∧ psnd x ⊆ psnd y ∧
      pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧ ∀ D, K t x D →
        ∃ d, d ∈ D ∧ d ∈ pfst y ∧ d ∈ Vs (psnd y) ∧ pfst y ∩ sUnion d ∈ d) :
    ∃ f Y, IsFunc f omega S ∧ app f ∅ = s₀ ∧ Y = bigU omega (fun i => pfst (app f i)) ∧
      IsElemSub Y (Vs θ) ∧ (∀ i, i ∈ (omega : V) → pfst (app f i) ⊆ Y ∧
        Y ∩ Vs (psnd (app f i)) = pfst (app f i) ∩ Vs (psnd (app f i))) ∧
      (∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → psnd (app f i) ⊆ psnd (app f j)) ∧
      ∀ j t, j ∈ (omega : V) → t ∈ Z (app f j) → ∃ i, i ∈ (omega : V) ∧ j ⊆ i ∧
        ∀ D, K t (app f i) D → Captures Y D := by
  have hZ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Z (f c) :=
    fun hf => hZ.subst (t := fun _ => _) fun _ => hf
  have hK' : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => K (f c) (g c) (h c) :=
    fun hf hg hh => (hK.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  let R : V → V → V → Prop := fun t x y => pfst x ⊆ pfst y ∧ psnd x ⊆ psnd y ∧
    pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧ ∀ D, K t x D →
      ∃ d, d ∈ D ∧ d ∈ pfst y ∧ d ∈ Vs (psnd y) ∧ pfst y ∩ sUnion d ∈ d
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := exists_dc_tasks (S := S) (s₀ := s₀) (Z := Z) (R := R) hZ
    (by prove_def) h0 hZω hZ0 fun t x hx ht => by
      obtain ⟨y, h1, h2, h3⟩ := step t x hx ht
      exact ⟨y, h1, h2, h3⟩
  let F : V → V := fun i => pfst (app f i)
  let E : V → V := fun i => psnd (app f i)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hE : DT fun c : Fin 1 → V => E (c 0) := by prove_def
  have hS' : ∀ i, i ∈ (omega : V) → IsElemSub (F i) (Vs θ) ∧ IsOrd (E i) := fun i hi =>
    hS _ (hf.app_mem hi)
  obtain ⟨h1, h2, h3⟩ := isElemSub_bigU_omega hF hE hS' fun i hi => by
    obtain ⟨t, h1, h2, h3, -⟩ := hf1 i hi; exact ⟨h1, h2, h3⟩
  refine ⟨f, bigU omega F, hf, hf0, rfl, h1, h2, h3, fun j t hj ht => ?_⟩
  obtain ⟨i, hi, hji, -, -, -, h4⟩ := hf2 j t hj ht
  refine ⟨i, hi, hji, fun D hD => ?_⟩
  obtain ⟨d, hd, hdF, hdE, h5⟩ := h4 D hD
  have h6 := h2 _ (succ_mem_omega hi)
  refine ⟨d, h6.1 d hdF, hd, ?_⟩
  rwa [inter_sUnion_eq_of_inter_Vs (hS' _ (succ_mem_omega hi)).2 h6.2 hdE]

/-- **The sequence for Exercise 5.3.** Let `⟨δ_n : n < ω⟩` be increasing. The elements of `S` are
pairs `(X, η)` of an elementary submodel `X` of `V_θ` and an ordinal `η`. If each `(X, η) ∈ S` with
`η < δ_n` has an extension `(Y, δ_n + 1) ∈ S` with `Y ∩ V_η = X ∩ V_η`, such that `Y` captures the
predense sets of the tower below `δ_n` in it, then `ω` steps, one for each `n`, give an extension
that captures the predense sets of all these towers in it. Indeed `D ⊆ V_{δ_n}` belongs to
`V_{δ_n + 1}`, on which the trace does not change after the step `n`. -/
theorem exists_tower_chain {d S s₀ : V} {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))
    (hd : ∀ n, n ∈ (omega : V) → IsLim (app d n) ∧ app d n ∈ app d (succ n))
    (h0 : s₀ ∈ S) (h0' : psnd s₀ ∈ app d ∅)
    (hS : ∀ x, x ∈ S → IsElemSub (pfst x) (Vs θ) ∧ IsOrd (psnd x))
    (step : ∀ n x, n ∈ (omega : V) → x ∈ S → psnd x ∈ app d n → ∃ y, y ∈ S ∧
      psnd y = succ (app d n) ∧ pfst x ⊆ pfst y ∧ pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧
        Q n y ∧ ∀ D, D ∈ pfst y → Predense (tow o (app d n)) D → Captures (pfst y) D) :
    ∃ f Y, IsFunc f omega S ∧ Y = bigU omega (fun i => pfst (app f i)) ∧ IsElemSub Y (Vs θ) ∧
      pfst s₀ ⊆ Y ∧ (∀ n, n ∈ (omega : V) → Q n (app f (succ n)) ∧
        Y ∩ Vs (succ (app d n)) = pfst (app f (succ n)) ∩ Vs (succ (app d n))) ∧
      ∀ n D, n ∈ (omega : V) → D ∈ Y → Predense (tow o (app d n)) D → Captures Y D := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  let R : V → V → V → Prop := fun n x y => psnd x ∈ app d n → psnd y = succ (app d n) ∧
    pfst x ⊆ pfst y ∧ pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧ Q n y ∧
      ∀ D, D ∈ pfst y → Predense (tow o (app d n)) D → Captures (pfst y) D
  obtain ⟨f, hf, hf0, hf1⟩ := exists_dc (S := S) (s₀ := s₀) (R := R) (by prove_def) h0
    fun n hn x hx => by
      by_cases h : psnd x ∈ app d n
      · obtain ⟨y, h1, h2⟩ := step n x hn hx h
        exact ⟨y, h1, fun _ => h2⟩
      · exact ⟨x, hx, fun h' => (h h').elim⟩
  have h1 : ∀ n, n ∈ (omega : V) → psnd (app f n) ∈ app d n := fun n hn => by
    refine omega_induction (P := fun n => psnd (app f n) ∈ app d n) (by prove_def) (hf0 ▸ h0')
      (fun n hn ih => ?_) hn
    rw [(hf1 n hn ih).1]
    exact (hd _ (succ_mem_omega hn)).1.2.2 _ (hd n hn).2
  have h2 := fun n hn => hf1 n hn (h1 n hn)
  obtain ⟨h3, h4, -⟩ := isElemSub_bigU_omega (F := fun i => pfst (app f i))
    (E := fun i => psnd (app f i)) (θ := θ) (by prove_def) (by prove_def)
    (fun i hi => hS _ (hf.app_mem hi)) fun i hi => by
      obtain ⟨h5, h6, h7, -⟩ := h2 i hi
      refine ⟨h6, ?_, h7⟩
      rw [h5]
      exact fun z hz => mem_succ.2 (.inl ((hd i hi).1.1.1 _ (h1 i hi) z hz))
  have h5 : ∀ n, n ∈ (omega : V) → bigU omega (fun i => pfst (app f i)) ∩ Vs (succ (app d n)) =
      pfst (app f (succ n)) ∩ Vs (succ (app d n)) := fun n hn => by
    have h := (h4 _ (succ_mem_omega hn)).2
    rwa [(h2 n hn).1] at h
  refine ⟨f, _, hf, rfl, h3, hf0 ▸ (h4 ∅ empty_mem_omega).1, fun n hn => ⟨(h2 n hn).2.2.2.1,
    h5 n hn⟩, fun n D hn hD hDp => ?_⟩
  have hO := (hd n hn).1.1
  have hDV : D ⊆ Vs (app d n) := fun e he => (mem_tow.1 (hDp.1 e he)).1
  have hD' := mem_inter.2 ⟨hD, mem_Vs_succ_of_subset hO hDV⟩
  rw [h5 n hn] at hD'
  obtain ⟨e, he, heD, h6⟩ := (h2 n hn).2.2.2.2 D (mem_inter.1 hD').1 hDp
  refine ⟨e, (h4 _ (succ_mem_omega hn)).1 e he, heD, ?_⟩
  rwa [inter_sUnion_eq_of_inter_Vs hO.succ (h5 n hn) (Vs_subset_succ hO e (hDV e heD))]

/-- The function `J` chooses, for a predense set `D` of the tower and `ξ < δ`, a measurable cardinal
`l` with `ξ < l < δ` such that `D ∩ V_l` is semi-proper, and a function that witnesses this. -/
def IsReflection (o : Option V) (δ J : V) : Prop :=
  ∀ D ξ, Predense (tow o δ) D → ξ ∈ δ → ∃ l f, app J (opair D ξ) = opair l f ∧
    l ∈ δ ∧ ξ ∈ l ∧ IsMeasurable l ∧ IsClubFun o l D f

/-- Theorem 3.10 gives a choice function as in `IsReflection`. Its values are in `V_δ`, so that it
belongs to `V_μ` for each limit ordinal `μ > δ`. -/
theorem exists_isReflection (hδ : IsWoodin δ)
    (ho : ∀ χ, o = some χ → IsCard χ ∧ omega ⊆ χ ∧ χ ∈ δ) :
    ∃ J, IsReflection o δ J ∧ ∀ μ : V, IsLim μ → δ ∈ μ → J ∈ Vs μ := by
  have hδL : IsLim δ := hδ.1.1.1
  have h0 : (∅ : V) ∈ δ := empty_mem_lim hδL
  obtain ⟨J, hJf, hJ⟩ := exists_fn (R := fun p y => y ∈ Vs δ ∧ ∀ D ξ, p = opair D ξ →
    Predense (tow o δ) D → ξ ∈ δ →
      ∃ l f, y = opair l f ∧ l ∈ δ ∧ ξ ∈ l ∧ IsMeasurable l ∧ IsClubFun o l D f)
    (prod (power (Vs δ)) δ) fun p hp => by
      obtain ⟨D, ξ, -, hξ, rfl⟩ := mem_prod.1 hp
      by_cases hD : Predense (tow o δ) D
      · obtain ⟨l, h1, h2, h3, h4⟩ :=
          exists_isMeasurable_semiProper (D := lam δ fun _ => D) hδ ho hξ
        have h5 := h4 ∅ (empty_mem_lim h3.isInacc.1.1)
        rw [app_lam h0] at h5
        obtain ⟨f, h6⟩ := (h5 hD).exists_fun
        have hV := Vs_mem_Vs hδL (hδL.2.2 _ h1)
        refine ⟨opair l f, opair_mem_Vs hδL (ord_mem_Vs hδL h1) (isTrans_mem_Vs hδL h6.1.1
          (prod_mem_Vs hδL (FinSeq_mem_Vs_of hδL hδ.1.2.1 hV) hV)), fun D' ξ' h hD' hξ' => ?_⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h
        exact ⟨l, f, rfl, h1, h2, h3, h6⟩
      · refine ⟨∅, ord_mem_Vs hδL h0, fun D' ξ' h hD' => ?_⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h
        exact (hD hD').elim
  refine ⟨J, fun D ξ hD hξ => (hJ _ (opair_mem_prod.2 ⟨mem_power.2 fun d hd =>
    (mem_tow.1 (hD.1 d hd)).1, hξ⟩)).2 D ξ rfl hD hξ, fun μ hμ hδμ => ?_⟩
  have hV := Vs_mem_Vs hμ hδμ
  exact isTrans_mem_Vs hμ (hJf.isFunc fun p hp => (hJ p hp).1).1
    (prod_mem_Vs hμ (prod_mem_Vs hμ (power_mem_Vs hμ hV) (ord_mem_Vs hμ hδμ)) hV)

/-- The levels of the hierarchy below an inaccessible cardinal are small, so that it is a `ℶ`-fixed
point. -/
theorem isBethFixed_of_isInacc (h : IsInacc l) : IsBethFixed l := by
  have hl : IsLim l := h.1.1
  refine ⟨h.1.isCard, h.2.1, ?_⟩
  rw [show Vs l = bigU l fun α => Vs (succ α) from ext fun x => by
    rw [mem_bigU (by prove_def)]
    exact ⟨fun hx => ⟨rk x, (mem_Vs hl.1).1 hx, mem_Vs_succ_rk x⟩, fun ⟨α, hα, hx⟩ =>
      Vs_mono (hl.1.mem hα).succ hl.1 (hl.1.1 _ (hl.2.2 _ hα)) x hx⟩]
  refine bigU_leC_ord hl.1 (hl.1.1 _ h.2.1) (.refl l) (by prove_def) fun α hα => ?_
  obtain ⟨β, hβ, h1⟩ := h.sizeLt_Vs (hl.2.2 _ hα)
  exact h1.trans (leC_of_subset (hl.1.1 _ hβ))

/-- The sizes in the construction. A set has size less than `ρ` if and only if it has size less than
`l`, and at most `χ` for the size-`χ` tower. -/
theorem exists_sizeBound (hl : IsInacc l) (ho : ∀ χ, o = some χ → omega ⊆ χ ∧ χ ∈ l) :
    ∃ ρ, SmallCard ρ ∧ ρ ⊆ l ∧ (∀ Z, SizeLt Z ρ ↔ SizeLt Z l ∧ ∀ χ, o = some χ → Z ≼ᶜ χ) ∧
      ∀ d, d ∈ tow o l → ∀ Z, Z ∩ sUnion d ∈ d → SizeLt (Z ∩ sUnion d) ρ := by
  have hlO := hl.1.1.1
  cases o with
  | none =>
    refine ⟨l, hl.smallCard, Subset.refl l, fun Z => ⟨fun h => ⟨h, fun _ h => by cases h⟩,
      fun h => h.1⟩, fun d hd Z _ => ?_⟩
    exact .mono (leC_of_subset fun z hz => (mem_inter.1 hz).2)
      (hl.sizeLt_of_mem (sUnion_mem_Vs hl.1.1 (mem_tow.1 hd).1))
  | some χ =>
    obtain ⟨h1, h2⟩ := ho χ rfl
    refine ⟨csucc χ, smallCard_csucc (leC_of_subset h1), fun α hα => ?_, fun Z => ⟨fun h =>
      ⟨⟨χ, h2, sizeLt_csucc_iff.1 h⟩, fun _ h' => Option.some.inj h' ▸ sizeLt_csucc_iff.1 h⟩,
      fun h => sizeLt_csucc_iff.2 (h.2 χ rfl)⟩, fun d hd Z hZ =>
        sizeLt_csucc_iff.2 ((mem_tow_some.1 hd).2.2 _ hZ).1⟩
    obtain ⟨hα, h3⟩ := mem_csucc.1 hα
    exact (hα.mem_or_subset hlO).resolve_right fun h => hl.1.isCard.2 χ h2
      ((leC_of_subset h).trans h3)

/-- **One step in the proof of Lemma 5.1**, by Lemma 3.5. Let `X` be an elementary submodel of `V_θ`
of size less than `l`, and let `X` and `X ∩ V_l` have size `χ` for the size-`χ` tower. Suppose that
`X` contains `l` and a function `f` as in `IsClubFun` for `D ∩ V_l`. Then `X` has an extension of
the same size that captures an element of `D ∩ V_l`, and whose trace on `V_l` is an end-extension of
the trace of `X`. -/
theorem IsClubFun.exists_capturesBy {f : V} (hf : IsClubFun o l D f) (hD : D ⊆ tow o δ)
    (hθ : SmallCard θ) (hl : IsInacc l) (hlθ : l ∈ θ) (hX : IsElemSub X (Vs θ)) (hlX : l ∈ X)
    (hfX : f ∈ X) (hXl : SizeLt X l)
    (ho : ∀ χ, o = some χ → omega ⊆ χ ∧ χ ∈ l ∧ X ≼ᶜ χ ∧ χ ≼ᶜ X ∩ Vs l) :
    ∃ Y, CapturesBy l (Vs θ) (D ∩ Vs l) X Y ∧ SizeLt Y l ∧ ∀ χ, o = some χ → Y ≼ᶜ χ := by
  have hlO := hl.1.1.1
  obtain ⟨ρ, hρ, -, h1, h2⟩ := exists_sizeBound (o := o) hl fun χ h => ⟨(ho χ h).1, (ho χ h).2.1⟩
  have h3 : ∀ d, d ∈ D ∩ Vs l → d ∈ tow o l := fun d hd =>
    mem_tow.2 ⟨(mem_inter.1 hd).2, (mem_tow.1 (hD d (mem_inter.1 hd).1)).2⟩
  have hXo : X ∩ Vs (succ l) ∈ subs o (Vs (succ l)) := by
    cases o with
    | none => exact mem_power.2 fun z hz => (mem_inter.1 hz).2
    | some χ =>
      exact mem_pkEq.2 ⟨fun z hz => (mem_inter.1 hz).2,
        (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (ho χ rfl).2.2.1,
        (ho χ rfl).2.2.2.trans (leC_of_subset fun z hz =>
          mem_inter.2 ⟨(mem_inter.1 hz).1, Vs_subset_succ hlO z (mem_inter.1 hz).2⟩)⟩
  obtain ⟨Y, hY, hYρ⟩ := exists_capturesBy_sizeLt (isBethFixed_of_isInacc hl) hθ.1 hlθ
    (fun d hd => mem_tow_none.2 ⟨(mem_tow.1 (h3 d hd)).1, (mem_tow.1 (h3 d hd)).2.1⟩) hX hlX hf.1
    hfX hf.2 hXo hXl hρ ((h1 X).2 ⟨hXl, fun χ h => (ho χ h).2.2.1⟩)
    fun Y d _ hd hYd => h2 d (h3 d hd) Y hYd
  exact ⟨Y, hY, (h1 Y).1 hYρ⟩

/-- An elementary submodel of `V_θ` contains the natural numbers. -/
theorem IsElemSub.omega_subset_of_mem (hθ : SmallCard θ) (hX : IsElemSub X (Vs θ)) :
    omega ⊆ X := fun _ hz =>
  hX.Vs_omega_subset hθ.1.1 hθ.2.1 _ (ord_mem_Vs isLim_omega hz)

/-- **The construction in the proof of Lemma 5.1.** Let `X` be a countable elementary submodel of
`V_θ` that contains `ξ < δ` and a function `J` as in `IsReflection` for the tower `ℚ_{<δ}`. Then `X`
has a countable extension `Y ≺ V_θ` with `Y ∩ V_ξ = X ∩ V_ξ` that captures an element of each
predense set `D ∈ Y` of `ℚ_{<δ}`. The tasks at a pair `(X_i, ξ_i)` are the predense sets in `X_i`,
and the next ordinal is `ξ_{i+1} = l` for `J(D, ξ_i) = (l, f)`, which is in `X_i`. -/
theorem exists_selfGeneric {J : V} (hθ : SmallCard θ) (hδ : IsLim δ) (hδθ : δ ∈ θ)
    (hJ : IsReflection (some omega) δ J) (hX : IsElemSub X (Vs θ)) (hXω : X ≼ᶜ omega)
    (hJX : J ∈ X) (hξ : ξ ∈ X) (hξδ : ξ ∈ δ) : ∃ Y, IsElemSub Y (Vs θ) ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧
      Y ∩ Vs ξ = X ∩ Vs ξ ∧ ∀ D, D ∈ Y → Predense (tow (some omega) δ) D → Captures Y D := by
  have hθL : IsLim θ := hθ.1.1
  let S : V := sep (prod (power (Vs θ)) δ) fun x => IsElemSub (pfst x) (Vs θ) ∧ pfst x ≼ᶜ omega ∧
    J ∈ pfst x ∧ psnd x ∈ pfst x
  have hS : ∀ {X ξ}, opair X ξ ∈ S ↔ ξ ∈ δ ∧ IsElemSub X (Vs θ) ∧ X ≼ᶜ omega ∧ J ∈ X ∧ ξ ∈ X :=
    fun {X ξ} => by
      simp only [S]
      rw [mem_sep, opair_mem_prod, mem_power, pfst_opair, psnd_opair]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.1, h.1⟩, h.2⟩⟩
  have hS' : ∀ x, x ∈ S → ∃ X ξ, x = opair X ξ := fun x hx => by
    obtain ⟨X, ξ, -, -, h⟩ := mem_prod.1 ((mem_sep).1 hx).1; exact ⟨X, ξ, h⟩
  obtain ⟨f, Y, hf, hf0, hY, h1, h2, -, h3⟩ := exists_omega_chain (θ := θ) (S := S)
    (s₀ := opair X ξ) (Z := pfst) (K := fun t _ D => D = t ∧ Predense (tow (some omega) δ) D)
    (by prove_def) (by prove_def) (hS.2 ⟨hξδ, hX, hXω, hJX, hξ⟩) (fun x hx => by
      obtain ⟨X, ξ, rfl⟩ := hS' x hx
      rw [pfst_opair, psnd_opair]
      exact ⟨(hS.1 hx).2.1, hδ.1.mem (hS.1 hx).1⟩) (fun x hx => by
      obtain ⟨X, ξ, rfl⟩ := hS' x hx
      rw [pfst_opair]; exact (hS.1 hx).2.2.1) (fun x hx => by
      obtain ⟨X, ξ, rfl⟩ := hS' x hx
      rw [pfst_opair]; exact ⟨J, (hS.1 hx).2.2.2.1⟩) fun D x hx hDx => by
      obtain ⟨X, ξ, rfl⟩ := hS' x hx
      obtain ⟨hξδ, hX, hXω, hJX, hξ⟩ := hS.1 hx
      rw [pfst_opair] at hDx
      by_cases hD : Predense (tow (some omega) δ) D
      · obtain ⟨l, f, h1, hlδ, hξl, hl, hf⟩ := hJ D ξ hD hξδ
        have hli := hl.isInacc
        have h2 : opair l f ∈ X := h1 ▸ hX.app_mem_of_defF hθL (F := fun p => app J p)
          (by prove_in) (hX.opair_mem hθL hDx hξ)
        obtain ⟨hlX, hfX⟩ := hX.of_opair_mem hθL h2
        obtain ⟨Y, ⟨h3, h4, h5, d, hd, hdY, h6⟩, h7, h8⟩ := hf.exists_capturesBy hD.1 hθ hli
          (hθL.1.trans hlδ hδθ) hX hlX hfX (hli.smallCard.of_countable hXω) (fun χ h => by
            obtain rfl := Option.some.inj h
            exact ⟨Subset.refl _, hli.2.1, hXω, leC_of_subset fun z hz => mem_inter.2
              ⟨hX.omega_subset_of_mem hθ z hz, ord_mem_Vs hli.1.1 (hli.1.1.1.trans hz hli.2.1)⟩⟩)
        refine ⟨opair Y l, hS.2 ⟨hlδ, h3, h8 _ rfl, h4 J hJX, h4 l hlX⟩, ?_⟩
        simp only [pfst_opair, psnd_opair]
        refine ⟨h4, h4, hli.1.1.1.1 _ hξl, h5.inter_Vs_eq hli.1.1 hξ hξl, fun D' hD' => ?_⟩
        obtain ⟨hdD, hdl⟩ := mem_inter.1 hd
        exact ⟨d, hD'.1 ▸ hdD, hdY, hdl, h6⟩
      · exact ⟨_, hx, Subset.refl _, Subset.refl _, Subset.refl _, rfl, fun D' hD' =>
          (hD (hD'.1 ▸ hD'.2)).elim⟩
  have h0 := h2 ∅ empty_mem_omega
  rw [hf0, pfst_opair, psnd_opair] at h0
  refine ⟨Y, h1, ?_, h0.1, h0.2, fun D hD hDp => ?_⟩
  · rw [hY]
    refine bigU_leC_ord isOrd_omega (Subset.refl _) (.refl _) (by prove_def) fun i hi => ?_
    obtain ⟨X, ξ, h⟩ := hS' _ (hf.app_mem hi)
    have h4 := hf.app_mem hi
    rw [h] at h4 ⊢
    rw [pfst_opair]; exact (hS.1 h4).2.2.1
  · rw [hY, mem_bigU (by prove_def)] at hD
    obtain ⟨j, hj, hD⟩ := hD
    obtain ⟨i, -, -, h4⟩ := h3 j D hj hD
    exact h4 D ⟨rfl, hDp⟩

/-- The trace of `Y` on `V_β` captures an element of `D ⊆ V_β`, if `Y` does. -/
theorem Captures.inter_Vs {Y β : V} (h : Captures Y D) (hβ : IsOrd β) (hD : D ⊆ Vs β) :
    Captures (Y ∩ Vs β) D := by
  obtain ⟨d, hdY, hd, h1⟩ := h
  refine ⟨d, mem_inter.2 ⟨hdY, hD d hd⟩, hd, ?_⟩
  rwa [inter_sUnion_eq_of_inter_Vs (X := Y) hβ (ext fun z => by simp [mem_inter]) (hD d hd)]

end ZFC

end Larson2012
