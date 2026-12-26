module

public import Larson2012.ForcingApplications.QuotientNames

/-!
# Factoring a forcing notion (Section 4, 4.1 to 4.4)

In 4.1 and 4.2, `(B, R)` and `(C, S)` are complete Boolean algebras of `V`, and `σ` is a name for a
`V`-generic filter on `C`, for the forcing notion of the nonzero elements of `B`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- `σ` is a `ℚ`-name for a `V`-generic filter on `ℙ`, and every condition of `ℙ` is forced by some
condition of `ℚ` to be in this filter. -/
structure IsGenName (ℚ ℙ : ForcingNotion V) (σ : V) : Prop where
  gen : ∀ H : Generic ℚ, ∃ g : Generic ℙ, ∀ x, x ∈ H.val σ ↔ ∃ p, p ∈ g ∧ x = H.chkEmb p
  forced : ∀ p, p ∈ ℙ.P → ∃ q, q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → H.chkEmb p ∈ H.val σ

section Boolean

variable {B R C S σ : V} (hB : IsCBA B R) (hC : IsCBA C S)

/-- The Boolean value `[[Ǎ ∈ σ]]` in `B`: the least upper bound of the conditions that force
`Ǎ ∈ σ`. It is the value at `A` of the embedding `π` of Remark 4.1. -/
noncomputable def bval (hB : IsCBA B R) (σ A : V) : V :=
  lubOf B R (sep (cbaP B R) fun b => ∀ H : Generic (cbaF B R hB), b ∈ H → H.chkEmb A ∈ H.val σ)

/-- `E ≤ F` in the quotient of `B` by the `π`-image of the complement of the generic filter `g` on
`C`: the difference `E ∖ F` is below `π(A)` for some `A ∈ C ∖ g`. -/
def QuoLe (hB : IsCBA B R) (hC : IsCBA C S) (σ : V) (g : Generic (cbaF C S hC)) (E F : V) : Prop :=
  ∃ A, A ∈ C ∧ A ∉ g ∧ Le B R (bmeet B R E (bcompl B R F)) (bval hB σ A)

omit [Countable V] in
theorem IsGenName.names {ℚ ℙ : ForcingNotion V} {σ : V} (h : IsGenName ℚ ℙ σ) :
    NamesGen ℚ ℙ σ := h.gen

theorem IsGenName.exists_mem {ℚ ℙ : ForcingNotion V} {σ : V} (h : IsGenName ℚ ℙ σ) (p : V)
    (hp : p ∈ ℙ.P) : ∃ H : Generic ℚ, H.chkEmb p ∈ H.val σ :=
  let ⟨_, hq, h1⟩ := h.forced p hp; let ⟨H, hH⟩ := exists_generic ℚ hq; ⟨H, h1 H hH⟩

theorem bval_eq (A : V) : bval hB σ A =
    lubOf B R (sep (cbaP B R) fun b => QuotientForcing.In (cbaF B R hB) σ b A) := by
  have h : ∀ b, (b ∈ cbaP B R → QuotientForcing.In (cbaF B R hB) σ b A) ↔
      ∀ H : Generic (cbaF B R hB), b ∈ H → H.chkEmb A ∈ H.val σ := fun b =>
    ⟨fun h H hH => (h (H.mem_P hH)).2 H hH, fun h hb => ⟨hb, h⟩⟩
  have h1 : sep (cbaP B R) (fun b => ∀ H : Generic (cbaF B R hB), b ∈ H →
      H.chkEmb A ∈ H.val σ) = sep (cbaP B R) fun b => QuotientForcing.In (cbaF B R hB) σ b A := by
    refine SetModel.ext fun b => ?_
    rw [mem_sep ((by prove_def : DP fun c : Fin 1 → V => c 0 ∈ cbaP B R →
      QuotientForcing.In (cbaF B R hB) σ (c 0) A).congr fun c => (h (c 0)).symm), mem_sep]
    exact and_congr_right fun hb => (h b).symm.trans ⟨fun h1 => h1 hb, fun h1 _ => h1⟩
  rw [bval, h1]

@[defn] protected theorem DT.bval {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => bval hB σ (f c) := by simp only [bval_eq]; prove_def

variable {hB} {hC} in
/-- The generic filter `H` on `B` contains `[[Ǎ ∈ σ]]` if and only if `A ∈ σ_H`. -/
theorem mem_bval {A : V} {H : Generic (cbaF B R hB)} : bval hB σ A ∈ H ↔ H.chkEmb A ∈ H.val σ := by
  rw [bval_eq, hB.gen_lub fun b hb => (mem_cbaP.1 ((mem_sep).1 hb).1).1]
  refine ⟨fun ⟨b, hb, h⟩ => ((mem_sep).1 hb).2.2 H h, fun h => ?_⟩
  obtain ⟨b, hb, h1⟩ := QuotientForcing.exists_in H h
  exact ⟨b, (mem_sep).2 ⟨H.mem_P hb, h1⟩, hb⟩

theorem bval_mem (A : V) : bval hB σ A ∈ B := by
  rw [bval_eq]; exact hB.lub_mem fun b hb => (mem_cbaP.1 ((mem_sep).1 hb).1).1

variable {hB} {hC} in
/-- The preorder of the quotient in terms of the complements: `E ∖ F ≤ π(A)` for some `A ∈ C ∖ g` if
and only if `E ∧ π(A) ≤ F` for some `A ∈ g`. -/
theorem quoLe_iff (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {g : Generic (cbaF C S hC)}
    {E F : V} : QuoLe hB hC σ g E F ↔ QLe hB σ g E F := by
  have h : ∀ {H : Generic (cbaF B R hB)} {A : V}, H.chkEmb (bcompl C S A) ∈ H.val σ ↔
      H.chkEmb A ∉ H.val σ := fun {H A} => by
    rw [← hσ.names.mem_gen, hC.gen_bcompl, hσ.names.mem_gen]
  constructor
  · rintro ⟨A, hA, hAg, h1⟩
    refine ⟨bcompl C S A, hC.gen_bcompl.2 hAg, fun H hE h2 => ?_⟩
    by_contra h3
    exact h.1 h2 (mem_bval.1 (hB.gen_up (hB.gen_bmeet.2 ⟨hE, hB.gen_bcompl.2 h3⟩) h1))
  · rintro ⟨p, hp, h1⟩
    refine ⟨bcompl C S p, hC.bcompl_mem, fun h2 => hC.gen_bcompl.1 h2 hp,
      (hB.le_iff hB.bmeet_mem (bval_mem hB _)).2 fun H h2 => mem_bval.2 (h.2 fun h3 => ?_)⟩
    obtain ⟨h4, h5⟩ := hB.gen_bmeet.1 h2
    exact hB.gen_bcompl.1 h5 (h1 H h4 h3)

/-- **Remark 4.1** (`rem:4.1-embedding`). The map `π(A) = [[Ǎ ∈ σ]]` is an embedding of `C` in `B`:
it preserves the order in both directions, complements and all least upper bounds. Each of these
holds because the generic filter `H` on `B` contains `π(A)` if and only if the generic filter `σ_H`
on `C` contains `A`. -/
theorem remark4_1_embedding (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    (∀ A, A ∈ C → bval hB σ A ∈ B) ∧
    (∀ A A', A ∈ C → A' ∈ C → (Le B R (bval hB σ A) (bval hB σ A') ↔ Le C S A A')) ∧
    (∀ A, A ∈ C → bval hB σ (bcompl C S A) = bcompl B R (bval hB σ A)) ∧
    ∀ T, T ⊆ C → bval hB σ (lubOf C S T) = lubOf B R (repl T (bval hB σ)) := by
  have h : ∀ {H : Generic (cbaF B R hB)} {A : V}, bval hB σ A ∈ H ↔ A ∈ hσ.names.gen H :=
    mem_bval.trans (hσ.names.mem_gen).symm
  have hT : ∀ T, repl T (bval hB σ) ⊆ B := fun T x hx => by
    obtain ⟨A, -, rfl⟩ := (mem_repl).1 hx; exact bval_mem hB A
  refine ⟨fun A _ => bval_mem hB A, fun A A' hA hA' => ⟨fun h1 => ?_, fun h1 =>
    (hB.le_iff (bval_mem hB A) (bval_mem hB A')).2 fun H h2 => h.2 (hC.gen_up (h.1 h2) h1)⟩,
    fun A _ => hB.eq_of_gen (bval_mem hB _) hB.bcompl_mem fun H => by
      rw [h, hC.gen_bcompl, hB.gen_bcompl, h], fun T hT' =>
    hB.eq_of_gen (bval_mem hB _) (hB.lub_mem (hT T)) fun H => ?_⟩
  · -- a nonzero element below `A` and disjoint from `A'` belongs to some `σ_H`
    by_contra h2
    have h3 : bmeet C S A (bcompl C S A') ∈ cbaP C S := by
      rw [hC.le_iff hA hA'] at h2
      push Not at h2
      obtain ⟨g, h3, h4⟩ := h2
      exact g.mem_P (hC.gen_bmeet.2 ⟨h3, hC.gen_bcompl.2 h4⟩)
    obtain ⟨H, hH⟩ := hσ.exists_mem _ h3
    obtain ⟨h4, h5⟩ := hC.gen_bmeet.1 ((hσ.names.mem_gen).2 hH)
    exact hC.gen_bcompl.1 h5 (h.1 (hB.gen_up (h.2 h4) h1))
  · rw [h, hC.gen_lub hT', hB.gen_lub (hT T)]
    constructor
    · rintro ⟨A, hA, h1⟩; exact ⟨_, (mem_repl).2 ⟨A, hA, rfl⟩, h.2 h1⟩
    · rintro ⟨x, hx, h1⟩
      obtain ⟨A, hA, rfl⟩ := (mem_repl).1 hx
      exact ⟨A, hA, h.1 h1⟩

/-- The name `τ = (A, Q)` of Remark 4.1: for every generic filter `g` on `C`, `(A_g, Q_g)` is the
complete Boolean algebra of the classes `k(E)` of the elements `E` of `B` for the relation `∼`,
where `E ∼ F` if and only if `E △ F ≤ π(A)` for some `A ∈ C ∖ g`. The map `k` that sends each
element of `B` to its class is an element of `V[g]`. -/
def IsQuoName (hB : IsCBA B R) (hC : IsCBA C S) (σ A Q : V) : Prop :=
  ∀ g : Generic (cbaF C S hC), IsCBA (g.val A) (g.val Q) ∧ ∃ k : g.Ext, IsFn k (g.chkEmb B) ∧
    (∀ u, u ∈ g.val A ↔ ∃ E, E ∈ B ∧ u = app k (g.chkEmb E)) ∧
    ∀ E F, E ∈ B → F ∈ B →
      (Le (g.val A) (g.val Q) (app k (g.chkEmb E)) (app k (g.chkEmb F)) ↔ QuoLe hB hC σ g E F)

variable {hB} {hC} in
theorem isQuoName_iff (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A Q : V} :
    IsQuoName hB hC σ A Q ↔ ∀ g : Generic (cbaF C S hC),
      ∃ k, IsQuoAt hB σ g (g.val A) (g.val Q) k := by
  simp only [IsQuoName, IsQuoAt, quoLe_iff hσ, exists_and_left]

/-- **Remark 4.1** (`rem:4.1`). If `B` and `C` are complete Boolean algebras and `σ` is a `B`-name
for a `V`-generic filter on `C` such that `[[Ǎ ∈ σ]] ≠ 0` for each nonzero `A ∈ C`, then there is a
`C`-name `τ` for a complete Boolean algebra, the quotient of `B` by the image of the complement of
the generic filter, such that `B` is forcing equivalent to `C ∗ τ`. -/
theorem remark4_1 (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    ∃ A Q A' Q', IsQuoName hB hC σ A Q ∧
      (∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q) ∧
        g.val Q' = cbaR (g.val A) (g.val Q)) ∧
      ∃ h, ForcEquiv (iterF (cbaF C S hC) A' Q' h) (cbaF B R hB) := by
  obtain ⟨A, Q, A', Q', h⟩ := exists_quo_names hσ.names hσ.exists_mem
  obtain ⟨K, hK⟩ := exists_classMap_name fun g => (h g).1
  exact ⟨A, Q, A', Q', (isQuoName_iff hσ).2 fun g => (h g).1, fun g => (h g).2, fun g => by
    rw [(h g).2.1, (h g).2.2]; exact (hK g).1.isPoset_cba,
    (isDenseEmb_iter hσ.names hK (fun g => (h g).2.1) (fun g => (h g).2.2) _).forcEquiv⟩

/-- The set of the pairs `(A, E)` that represent the conditions `(A, ρ_E)` of `C ∗ τ` in Remark 4.1:
`A ∈ C` is not zero, `E ∈ B`, and `E ∧ π(A') ≠ 0` for all nonzero `A' ≤ A`. -/
noncomputable def pairP (hB : IsCBA B R) (C S σ : V) : V :=
  sep (prod (cbaP C S) B) fun z => ∀ A, Le (cbaP C S) (cbaR C S) A (pfst z) →
    bmeet B R (psnd z) (bval hB σ A) ∈ cbaP B R

/-- The order of the pairs: `(A, E) ≤ (A', E')` if `A ≤ A'` and `A` forces `ρ_E ≤ ρ_{E'}`. -/
noncomputable def pairR (hB : IsCBA B R) (hC : IsCBA C S) (σ : V) : V :=
  sep (prod (pairP hB C S σ) (pairP hB C S σ)) fun w =>
    Le (cbaP C S) (cbaR C S) (pfst (pfst w)) (pfst (psnd w)) ∧
    ∀ g : Generic (cbaF C S hC), pfst (pfst w) ∈ g →
      QuoLe hB hC σ g (psnd (pfst w)) (psnd (psnd w))

/-- The forcing notion of the pairs. -/
noncomputable def pairF (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) : ForcingNotion V where
  P := pairP hB C S σ
  R := pairR hB hC σ
  isPoset := by sorry

/-- The map `ν(A, ρ_E) = E ∧ π(A)`. -/
noncomputable def nuMap (hB : IsCBA B R) (C S σ : V) : V :=
  lam (pairP hB C S σ) fun z => bmeet B R (psnd z) (bval hB σ (pfst z))

/-- **Remark 4.1** (`rem:4.1-pairs`). The conditions of `C ∗ τ` can be represented as pairs
`(A, ρ_E)`, and the map `ν(A, ρ_E) = E ∧ π(A)` is a dense embedding of the pairs into `B`. -/
theorem remark4_1_pairs (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    IsDenseEmb (pairF hB hC hσ) (cbaF B R hB) (nuMap hB C S σ) ∧
    ∀ A Q A' Q', IsQuoName hB hC σ A Q →
      (∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q) ∧
        g.val Q' = cbaR (g.val A) (g.val Q)) →
      ∀ h, ForcEquiv (pairF hB hC hσ) (iterF (cbaF C S hC) A' Q' h) := by
  sorry

/-- **Exercise 4.2** (`ex:4.2`). The embedding `ν` of Remark 4.1 maps `V`-generic filters for `C ∗
τ` to `V`-generic filters for `B`: the upward closure of the image is a generic filter. The inverse
`ν⁻¹` does the reverse. -/
theorem exercise4_2 (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    (∀ K : Generic (pairF hB hC hσ), ∃ H : Generic (cbaF B R hB),
      ∀ b, b ∈ H ↔ b ∈ B ∧ ∃ z, z ∈ K ∧ Le B R (app (nuMap hB C S σ) z) b) ∧
    ∀ H : Generic (cbaF B R hB), ∃ K : Generic (pairF hB hC hσ),
      ∀ z, z ∈ K ↔ z ∈ pairP hB C S σ ∧ app (nuMap hB C S σ) z ∈ H := by
  sorry

end Boolean

/-- **Remark 4.3** (`rem:4.3-name`). If `ℙ` and `ℚ` are partial orders, `ℙ` is infinite, and forcing
with `ℚ` makes `P(ℙ)^V` countable, then there is a `ℚ`-name for a `V`-generic filter on `ℙ` with the
property that every condition of `ℙ` is forced by some condition of `ℚ` to be in this filter.

The paper does not say that `ℙ` is infinite. If `ℙ` consists of two incompatible conditions and `ℚ`
is trivial, the conclusion fails (`remark4_3_false_of_finite`). -/
theorem remark4_3_name {ℙ ℚ : ForcingNotion V} (hP : omega ≼ᶜ ℙ.P)
    (hc : ∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) : ∃ σ, IsGenName ℚ ℙ σ := by
  sorry

/-- **Remark 4.3** (`rem:4.3-name`) fails for finite partial orders. -/
theorem remark4_3_false_of_finite : ∃ ℙ ℚ : ForcingNotion V,
    (∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) ∧ ¬ ∃ σ, IsGenName ℚ ℙ σ := by
  sorry

/-- **Remark 4.3** (`rem:4.3`). Under the hypotheses of `remark4_3_name`, there is a `ℙ`-name `τ`
for a partial order such that `ℙ ∗ τ` is forcing equivalent to `ℚ`. -/
theorem remark4_3 {ℙ ℚ : ForcingNotion V} (hP : omega ≼ᶜ ℙ.P)
    (hc : ∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) :
    ∃ A R h, ForcEquiv (iterF ℙ A R h) ℚ := by
  sorry

/-- **Remark 4.3** (`rem:4.3-tower`). If `P ∈ V_α` for a limit ordinal `α > ω`, then forcing with
`ℚ_{<α}` makes `P(P)^V` countable, and so does forcing with `ℙ_{<α}` below the condition
`[P(P)]^{ℵ_0}`. -/
theorem remark4_3_tower {α P : V} (hP : P ∈ Vs α) :
    (∀ (h : Suits (some omega) α) (G : Generic (towF (some omega) α h)),
      G.chkEmb (power P) ≼ᶜ omega) ∧
    (omega ≼ᶜ power P → ∀ (h : Suits none α), pkEq (power P) omega ∈ tow none α ∧
      ∀ G : Generic (towF none α h), pkEq (power P) omega ∈ G → G.chkEmb (power P) ≼ᶜ omega) := by
  sorry

/-- **Exercise 4.4** (`ex:4.4`). Assume `V = L`. Every set `x` that is generic over `V` exists, in a
forcing extension of `V[H]`, in a class-sized model of `V = L` that is wellfounded up to any given
ordinal `β`: the generic ultrapower `Ult(V, G)` for a tower `ℚ_{<α}` with `α > β`. That `x` exists
in the model means that its transitive closure is isomorphic to a transitive set of the model. -/
theorem exercise4_4 (hL : ∀ x : V, InL ∅ x) {ℙ : ForcingNotion V} (H : Generic ℙ) (x : H.Ext)
    {β : V} (hβ : IsOrd β) :
    ∃ (α : V) (h : Suits (some omega) α) (G : Generic (towF (some omega) α h)), β ∈ α ∧
      (∀ y : (uf G).Ult, InL ∅ y) ∧ Nonempty (EndEmb (setSub (tc (upair x x))) (uf G).Ult) ∧
      ∃ (𝕋 : ForcingNotion H.Ext) (K : Generic 𝕋) (g : K.Ext),
        ∀ z, z ∈ g ↔ ∃ a, a ∈ G ∧ z = K.chkEmb (H.chkEmb a) := by
  sorry

/-- **Exercise 4.4** (`ex:4.4-illfounded`). The model must be ill-founded if the set is not in `L`:
a transitive class of `V[H]` that contains all ordinals and satisfies `V = L` is contained in `V`.
-/
theorem exercise4_4_illfounded (hL : ∀ x : V, InL ∅ x) {ℙ : ForcingNotion V} (H : Generic ℙ)
    {M : H.Ext → Prop} (hM : ∀ x y, M x → y ∈ x → M y) (hO : ∀ β, IsOrd β → M β)
    [IsZF (classSub M)] (hML : ∀ y : classSub M, InL ∅ y) (x : H.Ext) (hx : M x) :
    ∃ y, x = H.chkEmb y := by
  sorry

/-- **Exercise 4.4** (`ex:4.4-omega1`). The `ω₁` of a generic ultrapower of `L` by a partial order
of the form `ℚ_{<α}` is ill-founded. -/
theorem exercise4_4_omega1 (hL : ∀ x : V, InL ∅ x) {ω₁ α : V} (h1 : IsOmega1 ω₁) (hα : ω₁ ∈ α)
    {h : Suits (some omega) α} (G : Generic (towF (some omega) α h)) :
    IllFounded G ((uf G).j ω₁) := by
  sorry

end Larson2012
