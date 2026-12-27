module

public import Larson2012.Basic.SetTheory.Beth
public import Larson2012.Basic.SetTheory.SeqClosure
public import SetModel.UniversallyBaire.MissedSets

/-!
# Cardinals, successor cardinals, cofinalities, order types, and the beth function

Basic facts on the operations of `Larson2012.Basic.SetTheory.Beth`.

* `card x` is a cardinal, and `x` and `card x` inject into each other.
* `β ∈ csucc x` if and only if `β` is an ordinal that injects into `x`. For infinite `x` the
  cardinal `csucc x` is regular.
* `cof α` is a regular cardinal for a limit ordinal `α`, and every function from an element of
  `cof α` to `α` is bounded. The cofinality of a regular cardinal is the cardinal itself.
* For a set `S` of ordinals, `ot S` is an ordinal, and `col S` is an isomorphism of `S` with `ot S`.
* `beth α` is an infinite cardinal, `beth` and `omegaAdd` are strictly increasing, and
  `omegaAdd κ = κ` for every uncountable cardinal `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {α β γ κ μ x y S T : V}

/-! ### Cardinals -/

theorem IsCard.isOrd (h : IsCard κ) : IsOrd κ := h.1

/-- A cardinal is contained in every ordinal into which it injects. -/
theorem IsCard.subset_of_leC (hκ : IsCard κ) (hα : IsOrd α) (h : κ ≼ᶜ α) : κ ⊆ α :=
  (hα.mem_or_subset hκ.1).resolve_left fun h' => hκ.2 α h' h

/-- Two cardinals that inject into each other are equal. -/
theorem IsCard.eq_of_leC (hκ : IsCard κ) (hμ : IsCard μ) (h : κ ≼ᶜ μ) (h' : μ ≼ᶜ κ) : κ = μ :=
  Subset.antisymm (hκ.subset_of_leC hμ.1 h) (hμ.subset_of_leC hκ.1 h')

theorem IsCard.mem_iff (hκ : IsCard κ) (hα : IsOrd α) : α ∈ κ ↔ ¬ κ ≼ᶜ α :=
  ⟨hκ.2 α, fun h => (hα.mem_or_subset hκ.1).resolve_right fun h' => h (leC_of_subset h')⟩

/-- The successor of an infinite ordinal injects into the ordinal. -/
theorem succ_leC_ord (hα : IsOrd α) (hω : omega ⊆ α) : succ α ≼ᶜ α :=
  (succ_leC_square (hω _ empty_mem_omega) (hω _ (succ_mem_omega empty_mem_omega))).trans
    (square_leC_ord hα hω)

/-- An infinite cardinal is a limit ordinal. -/
theorem IsCard.isLim (hκ : IsCard κ) (hω : omega ⊆ κ) : IsLim κ := by
  refine ⟨hκ.1, ⟨∅, hω _ empty_mem_omega⟩, fun α hα => ?_⟩
  have h1 := hκ.1.mem hα
  rcases h1.mem_or_subset isOrd_omega with h | h
  · exact hω _ (succ_mem_omega h)
  · exact (h1.succ.mem_or_subset hκ.1).resolve_right fun h' =>
      hκ.2 α hα ((leC_of_subset h').trans (succ_leC_ord h1 h))

/-! ### The successor cardinal -/

/-- The elements of the successor cardinal of `x` are the ordinals that inject into `x`. -/
theorem mem_csucc : β ∈ csucc x ↔ IsOrd β ∧ β ≼ᶜ x := by
  obtain ⟨μ, hμ, h⟩ := exists_hartogs x
  have h1 : ¬ μ ≼ᶜ x := fun h' => mem_irrefl μ ((h μ).2 ⟨hμ.1, h'⟩)
  have h2 : csucc x = μ := (lst_eq_iff.2 (.inl ⟨hμ.1, h1, fun γ hγ h' => h' ((h γ).1 hγ).2⟩)).symm
  rw [h2, h]

theorem isOrd_csucc (x : V) : IsOrd (csucc x) := isOrd_lst _

theorem not_csucc_leC (x : V) : ¬ csucc x ≼ᶜ x := fun h =>
  mem_irrefl _ (mem_csucc.2 ⟨isOrd_csucc x, h⟩)

theorem isCard_csucc (x : V) : IsCard (csucc x) :=
  ⟨isOrd_csucc x, fun _ hα h => not_csucc_leC x (h.trans (mem_csucc.1 hα).2)⟩

theorem mem_csucc_self (hα : IsOrd α) : α ∈ csucc α := mem_csucc.2 ⟨hα, .refl α⟩

theorem subset_csucc (hα : IsOrd α) : α ⊆ csucc α := (isOrd_csucc α).1 _ (mem_csucc_self hα)

/-- The successor cardinal is the least ordinal that does not inject into the set. -/
theorem csucc_subset (hα : IsOrd α) (h : ¬ α ≼ᶜ x) : csucc x ⊆ α :=
  (hα.mem_or_subset (isOrd_csucc x)).resolve_left fun h' => h (mem_csucc.1 h').2

theorem IsCard.csucc_subset (hμ : IsCard μ) (h : κ ∈ μ) : csucc κ ⊆ μ :=
  SetModel.csucc_subset hμ.1 (hμ.2 κ h)

theorem isOmega1_iff : IsOmega1 κ ↔ κ = csucc omega :=
  ⟨fun h => ext fun β => by rw [h.2, mem_csucc], fun h => h ▸ ⟨isOrd_csucc _, fun _ => mem_csucc⟩⟩

theorem isOmega1_csucc : IsOmega1 (csucc omega : V) := isOmega1_iff.2 rfl

theorem omega_mem_csucc (hω : omega ⊆ κ) : omega ∈ csucc κ :=
  mem_csucc.2 ⟨isOrd_omega, leC_of_subset hω⟩

/-! ### Order types -/

/-- The collapse of an ordinal `a` along `S` is the order type of the part of `S` below `a`. -/
theorem col_eq_ot (hα : IsOrd α) : col S α = ot (S ∩ α) := hα.col_eq_otp

theorem mem_ot {z : V} : z ∈ ot S ↔ ∃ a, a ∈ S ∧ z = col S a := by
  rw [ot, mem_col]
  exact exists_congr fun a => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem col_mem_ot {a : V} (ha : a ∈ S) : col S a ∈ ot S := mem_ot.2 ⟨a, ha, rfl⟩

theorem isTrans_ot (X : V) : IsTrans (ot X) := fun y hy z hz => by
  obtain ⟨x, -, rfl⟩ := mem_ot.1 hy
  obtain ⟨w, -, hw, rfl⟩ := mem_col.1 hz
  exact mem_ot.2 ⟨w, hw, rfl⟩

theorem ot_of_isOrd (hα : IsOrd α) : ot α = α := col_eq_self hα.1 (Subset.refl _) (Subset.refl _)

theorem ot_eq_col (h : S ⊆ α) : ot S = col S α := ext fun z => by
  rw [mem_ot, mem_col]
  exact exists_congr fun a => ⟨fun h' => ⟨h a h'.1, h'⟩, fun h' => h'.2⟩

/-- The order type of a subset of an ordinal is at most this ordinal. -/
theorem ot_subset_ord (hα : IsOrd α) (h : S ⊆ α) : ot S ⊆ α := ot_eq_col h ▸ hα.col.2

section

variable (hS : ∀ a, a ∈ S → IsOrd a)
include hS

theorem isOrd_ot : IsOrd (ot S) := isOrd_otp hS

theorem col_inj_ot {a b : V} (ha : a ∈ S) (hb : b ∈ S) (h : col S a = col S b) : a = b :=
  (isExt_of_isOrd hS).col_inj ha hb h

theorem col_mem_col_iff_ot {a b : V} (ha : a ∈ S) : col S a ∈ col S b ↔ a ∈ b :=
  (isExt_of_isOrd hS).col_mem_iff ha

theorem ot_inter_mem {a : V} (ha : a ∈ S) : ot (S ∩ a) ∈ ot S := by
  rw [← col_eq_ot (hS a ha)]; exact col_mem_ot ha

/-- The elements of the order type of `S` are the order types of the proper initial segments of
`S`. -/
theorem mem_ot_iff {ξ : V} : ξ ∈ ot S ↔ ∃ a, a ∈ S ∧ ξ = ot (S ∩ a) := by
  rw [mem_ot]
  exact exists_congr fun a => and_congr_right fun ha => by rw [col_eq_ot (hS a ha)]

theorem leC_ot : S ≼ᶜ ot S := leC_of (F := col S) (fun _ => col_mem_ot) fun _ _ => col_inj_ot hS

theorem ot_leC : ot S ≼ᶜ S := by
  refine leC_of_bij (F := col S) (fun b hb => ?_) fun _ _ => col_inj_ot hS
  obtain ⟨a, ha, rfl⟩ := mem_ot.1 hb
  exact ⟨a, ha, rfl⟩

/-- The order type is monotone. -/
theorem ot_mono (hT : T ⊆ S) : ot T ⊆ ot S := by
  have hT' : ∀ a, a ∈ T → IsOrd a := fun a ha => hS a (hT a ha)
  have key : ∀ a : V, IsOrd a → col T a ⊆ col S a := fun a ha => by
    refine IsOrd.induction (P := fun a => col T a ⊆ col S a) (fun a ha ih z hz => ?_) ha
    obtain ⟨b, hb, hbT, rfl⟩ := mem_col.1 hz
    have hbO := ha.mem hb
    exact (hbO.col).1.mem_of_subset_of_mem ha.col.1 (ih b hb) (col_mem_col hb (hT b hbT))
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_ot.1 hz
  have h1 := hT' a ha
  exact h1.col.1.mem_of_subset_of_mem (isOrd_ot hS) (key a h1) (col_mem_ot (hT a ha))

/-- The order type of `S` is the only ordinal that is isomorphic to `S`. -/
theorem ot_eq_of_iso (hβ : IsOrd β) {F : V → V} (h1 : ∀ a, a ∈ S → F a ∈ β)
    (h2 : ∀ ξ, ξ ∈ β → ∃ a, a ∈ S ∧ F a = ξ)
    (h3 : ∀ a b, a ∈ S → b ∈ S → a ∈ b → F a ∈ F b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ot S = β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have h4 : ∀ a b, a ∈ S → b ∈ S → F a ∈ F b → a ∈ b := fun a b ha hb h => by
    rcases (hS a ha).trichotomy (hS b hb) with h' | rfl | h'
    · exact h'
    · exact (mem_irrefl _ h).elim
    · exact (mem_asymm h (h3 b a hb ha h')).elim
  have key : ∀ a : V, IsOrd a → a ∈ S → col S a = F a := fun a ha => by
    refine IsOrd.induction (P := fun a => a ∈ S → col S a = F a) (fun a ha ih haS => ?_) ha
    refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨b, hb, hbS, rfl⟩ := mem_col.1 hz
      exact ih b hb hbS ▸ h3 b a hbS haS hb
    · obtain ⟨b, hbS, rfl⟩ := h2 z (hβ.trans hz (h1 a haS))
      have hb := h4 b a hbS haS hz
      exact mem_col.2 ⟨b, hb, hbS, (ih b hb hbS).symm⟩
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_ot.1 hz
    exact key a (hS a ha) ha ▸ h1 a ha
  · obtain ⟨a, ha, rfl⟩ := h2 z hz
    exact mem_ot.2 ⟨a, ha, (key a (hS a ha) ha).symm⟩

theorem ot_mem_csucc_iff : ot S ∈ csucc x ↔ S ≼ᶜ x :=
  mem_csucc.trans ⟨fun h => (leC_ot hS).trans h.2, fun h => ⟨isOrd_ot hS, (ot_leC hS).trans h⟩⟩

end

/-! ### Cofinalities -/

theorem cof_spec (hα : IsOrd α) : IsOrd (cof α) ∧
    (∃ f, IsFunc f (cof α) α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ cof α ∧ β ⊆ app f ξ) ∧
    ∀ γ, γ ∈ cof α → ¬ ∃ f, IsFunc f γ α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ γ ∧ β ⊆ app f ξ :=
  lst_spec (P := fun γ => ∃ f, IsFunc f γ α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ γ ∧ β ⊆ app f ξ) hα
    ⟨lam α fun ξ => ξ, (isFn_lam α).isFunc fun ξ hξ => by rwa [app_lam hξ],
      fun β hβ => ⟨β, hβ, by rw [app_lam hβ]; exact Subset.refl _⟩⟩

theorem isOrd_cof (α : V) : IsOrd (cof α) := isOrd_lst _

/-- There is a map from the cofinality of `α` to `α` with cofinal values. -/
theorem exists_cofinal (hα : IsOrd α) :
    ∃ f, IsFunc f (cof α) α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ cof α ∧ β ⊆ app f ξ := (cof_spec hα).2.1

theorem cof_subset_of_cofinal {f : V} (hγ : IsOrd γ) (hf : IsFunc f γ α)
    (h : ∀ β, β ∈ α → ∃ ξ, ξ ∈ γ ∧ β ⊆ app f ξ) : cof α ⊆ γ :=
  lst_subset (P := fun γ => ∃ f, IsFunc f γ α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ γ ∧ β ⊆ app f ξ) hγ ⟨f, hf, h⟩

theorem cof_subset (hα : IsOrd α) : cof α ⊆ α :=
  cof_subset_of_cofinal (f := lam α fun ξ => ξ) hα
    ((isFn_lam α).isFunc fun ξ hξ => by rwa [app_lam hξ])
    fun β hβ => ⟨β, hβ, by rw [app_lam hβ]; exact Subset.refl _⟩

/-- Every function from an element of the cofinality of a limit ordinal `α` to `α` is bounded. -/
theorem exists_bound_of_mem_cof (hα : IsLim α) (hγ : γ ∈ cof α) {F : V → V}
    (h : ∀ ξ, ξ ∈ γ → F ξ ∈ α) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ β, β ∈ α ∧ ∀ ξ, ξ ∈ γ → F ξ ∈ β := by
  by_contra hcon
  push Not at hcon
  refine (cof_spec hα.1).2.2 γ hγ ⟨lam γ F, (isFn_lam γ hF).isFunc fun ξ hξ => by
    rw [app_lam hξ hF]; exact h ξ hξ, fun β hβ => ?_⟩
  obtain ⟨ξ, hξ, h1⟩ := hcon β hβ
  exact ⟨ξ, hξ, by
    rw [app_lam hξ hF]; exact ((hα.1.mem (h ξ hξ)).not_mem_iff (hα.1.mem hβ)).1 h1⟩

/-- The cofinality of a limit ordinal is a regular cardinal. -/
theorem isReg_cof (hα : IsLim α) : IsReg (cof α) := by
  obtain ⟨f, hf, h1⟩ := exists_cofinal hα.1
  have hO := isOrd_cof α
  have hL : ∀ η, η ∈ cof α → succ η ∈ cof α := fun η hη => by
    refine ((hO.mem hη).succ.mem_or_subset hO).resolve_right fun h2 => ?_
    obtain ⟨δ, hδ, h3⟩ := exists_bound_of_mem_cof hα hη (F := app f) fun ζ hζ =>
      hf.app_mem (hO.trans hζ hη)
    obtain ⟨ξ, hξ, h4⟩ := h1 _ (hα.2.2 _ (hα.1.union_mem hδ (hf.app_mem hη)))
    rcases mem_succ.1 (h2 ξ hξ) with h5 | rfl
    · have h6 := h3 ξ h5
      exact mem_irrefl _ (h4 _ (mem_succ.2 (.inl (mem_union.2 (.inl h6)))))
    · refine mem_irrefl _ (h4 _ (((hα.1.mem (hf.app_mem hη)).mem_succ_iff
        (hα.1.mem (hα.1.union_mem hδ (hf.app_mem hη)))).2 fun z hz => mem_union.2 (.inr hz)))
  obtain ⟨β, hβ⟩ := hα.2.1
  obtain ⟨ξ₀, hξ₀, -⟩ := h1 β hβ
  refine ⟨⟨hO, ⟨ξ₀, hξ₀⟩, hL⟩, fun γ hγ g hg => ?_⟩
  -- the least ordinal above the values of `f` below `η`
  let G : V → V := fun η => lst fun δ => δ ∈ α ∧ ∀ ζ, ζ ∈ η → app f ζ ∈ δ
  have hG : ∀ η, η ∈ cof α → G η ∈ α ∧ ∀ ζ, ζ ∈ η → app f ζ ∈ G η := fun η hη => by
    obtain ⟨δ, hδ, h2⟩ := exists_bound_of_mem_cof hα hη (F := app f) fun ζ hζ =>
      hf.app_mem (hO.trans hζ hη)
    exact (lst_spec (P := fun δ => δ ∈ α ∧ ∀ ζ, ζ ∈ η → app f ζ ∈ δ) (hα.1.mem hδ) ⟨hδ, h2⟩).2.1
  obtain ⟨δ, hδ, h2⟩ := exists_bound_of_mem_cof hα hγ (F := fun ξ => G (app g ξ))
    fun ξ hξ => (hG _ (hg.app_mem hξ)).1
  obtain ⟨η, hη, h3⟩ := h1 δ hδ
  refine ⟨succ η, hL η hη, fun ξ hξ => ((hO.mem (hg.app_mem hξ)).mem_succ_iff (hO.mem hη)).2 ?_⟩
  refine ((hO.mem hη).mem_or_subset (hO.mem (hg.app_mem hξ))).resolve_left fun h5 => ?_
  exact mem_asymm ((hG _ (hg.app_mem hξ)).2 η h5) (h3 _ (h2 ξ hξ))

theorem isCard_cof (hα : IsLim α) : IsCard (cof α) := (isReg_cof hα).isCard

theorem omega_subset_cof (hα : IsLim α) : omega ⊆ cof α := omega_subset_of_isLim (isReg_cof hα).1

/-- The cofinality of a regular cardinal is the cardinal itself. -/
theorem IsReg.cof_eq (h : IsReg κ) : cof κ = κ := by
  refine (((isOrd_cof κ).subset_iff h.1.1).1 (cof_subset h.1.1)).resolve_left fun h1 => ?_
  obtain ⟨f, hf, h2⟩ := exists_cofinal h.1.1
  obtain ⟨β, hβ, h3⟩ := h.2 _ h1 f hf
  obtain ⟨ξ, hξ, h4⟩ := h2 β hβ
  exact mem_irrefl _ (h4 _ (h3 ξ hξ))

theorem isReg_iff_cof (h : IsLim κ) : IsReg κ ↔ cof κ = κ :=
  ⟨IsReg.cof_eq, fun h' => h' ▸ isReg_cof h⟩

theorem cof_cof (hα : IsLim α) : cof (cof α) = cof α := (isReg_cof hα).cof_eq

/-- A function from a set of size less than the cofinality of a limit ordinal `α` to `α` is
bounded. -/
theorem exists_bound_of_sizeLt_cof {a : V} (hα : IsLim α) (ha : SizeLt a (cof α)) {F : V → V}
    (h : ∀ x, x ∈ a → F x ∈ α) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ β, β ∈ α ∧ ∀ x, x ∈ a → F x ∈ β := by
  classical
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨γ, hγ, i, hi, hinj⟩ := ha
  obtain ⟨β₀, hβ₀⟩ := hα.2.1
  let H : V → V := fun ξ => sUnion (sep a fun x => app i x = ξ)
  have hH : ∀ x, x ∈ a → H (app i x) = x := fun x hx => by
    have h1 : sep a (fun y => app i y = app i x) = upair x x := ext fun y => by
      rw [mem_sep, mem_upair, or_self]
      exact ⟨fun h' => hinj _ _ h'.1 hx h'.2, fun h' => by rw [h']; exact ⟨hx, rfl⟩⟩
    refine ext fun z => ?_
    simp only [H, h1, mem_sUnion, mem_upair, or_self, exists_eq_left]
  obtain ⟨β, hβ, h1⟩ := exists_bound_of_mem_cof hα hγ
    (F := fun ξ => if F (H ξ) ∈ α then F (H ξ) else β₀) fun ξ _ => by
      split_ifs with h2
      exacts [h2, hβ₀]
  refine ⟨β, hβ, fun x hx => ?_⟩
  have h2 := h1 _ (hi.app_mem hx)
  rwa [hH x hx, ite_eq_left (h x hx)] at h2

/-- A function from a countable set to a limit ordinal of uncountable cofinality is bounded. -/
theorem exists_bound_of_countable {a : V} (hα : IsLim α) (hc : omega ∈ cof α) (ha : a ≼ᶜ omega)
    {F : V → V} (h : ∀ x, x ∈ a → F x ∈ α)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ∃ β, β ∈ α ∧ ∀ x, x ∈ a → F x ∈ β :=
  exists_bound_of_sizeLt_cof hα ⟨omega, hc, ha⟩ h hF

/-- The cofinality of `α` is at most the order type of a cofinal subset of `α`. -/
theorem cof_subset_ot (hα : IsOrd α) (hS : S ⊆ α) (h : ∀ β, β ∈ α → ∃ ξ, ξ ∈ S ∧ β ⊆ ξ) :
    cof α ⊆ ot S := by
  have hSO : ∀ a, a ∈ S → IsOrd a := fun a ha => hα.mem (hS a ha)
  obtain ⟨g, -, hg⟩ := exists_fn_of_unique (R := fun ξ a => a ∈ S ∧ col S a = ξ) (ot S)
    (fun ξ hξ => by
      obtain ⟨a, ha, h1⟩ := mem_ot.1 hξ
      exact ⟨a, ha, h1.symm⟩)
    fun _ _ a b h1 h2 => col_inj_ot hSO h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine cof_subset_of_cofinal (f := lam (ot S) (app g)) (isOrd_ot hSO)
    ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hS _ (hg ξ hξ).1) fun β hβ => ?_
  obtain ⟨ξ, hξ, h1⟩ := h β hβ
  refine ⟨_, col_mem_ot hξ, ?_⟩
  obtain ⟨h2, h3⟩ := hg _ (col_mem_ot hξ)
  rw [app_lam (col_mem_ot hξ), col_inj_ot hSO h2 hξ h3]
  exact h1

/-- A limit ordinal `α` has a cofinal subset of size at most `cof α`. -/
theorem exists_cofinal_subset (hα : IsLim α) :
    ∃ C, C ⊆ α ∧ C ≼ᶜ cof α ∧ ∀ β, β ∈ α → ∃ γ, γ ∈ C ∧ β ∈ γ := by
  obtain ⟨f, hf, h⟩ := exists_cofinal hα.1
  refine ⟨repl (cof α) (app f), fun z hz => ?_,
    repl_leC_of_leC_ord (isOrd_cof α) (.refl _), fun β hβ => ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
    exact hf.app_mem hξ
  · obtain ⟨ξ, hξ, h1⟩ := h _ (hα.2.2 β hβ)
    exact ⟨_, mem_repl_of_mem hξ, h1 β (by simp)⟩

/-- A limit ordinal of uncountable cofinality is uncountable. -/
theorem omega_mem_of_cof (hα : IsOrd α) (hc : omega ∈ cof α) : omega ∈ α := cof_subset hα _ hc

/-- An ordinal of uncountable cofinality is a limit ordinal. -/
theorem isLim_of_cof (hα : IsOrd α) (hc : omega ∈ cof α) : IsLim α := by
  rcases hα.cases with rfl | ⟨β, hβ, rfl⟩ | h
  · exact (notMem_empty _ (cof_subset hα _ hc)).elim
  · have h1 : cof (succ β) ⊆ succ ∅ := cof_subset_of_cofinal (f := lam (succ ∅) fun _ => β)
      isOrd_empty.succ ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; simp)
      fun γ hγ => ⟨∅, by simp, by
        rw [app_lam (by simp)]; exact ((hα.mem hγ).mem_succ_iff hβ).1 hγ⟩
    exact (notMem_empty _ ((isOrd_omega.mem_succ_iff isOrd_empty).1 (h1 _ hc) _
      empty_mem_omega)).elim
  · exact h

/-! ### The beth function -/

theorem beth_eq (α : V) : beth α = (omega : V) ∪ bigU α fun β => card (power (beth β)) := by
  rw [beth, recV_eq]
  exact congrArg _ (bigU_congr fun y hy => by rw [app_lam hy]; rfl)

theorem mem_beth {z : V} :
    z ∈ beth α ↔ z ∈ (omega : V) ∨ ∃ β, β ∈ α ∧ z ∈ card (power (beth β)) := by
  rw [beth_eq, mem_union, mem_bigU]

theorem omega_subset_beth (α : V) : omega ⊆ beth α := fun _ h => mem_beth.2 (.inl h)

theorem isOrd_beth (α : V) : IsOrd (beth α) := by
  rw [beth_eq]
  have h : (omega : V) ∪ bigU α (fun β => card (power (beth β))) =
      sUnion (upair omega (bigU α fun β => card (power (beth β)))) := ext fun z => by
    simp [mem_sUnion, mem_upair, mem_union]
  rw [h]
  refine isOrd_sUnion fun a ha => ?_
  rcases mem_upair.1 ha with rfl | rfl
  · exact isOrd_omega
  · refine isOrd_sUnion fun b hb => ?_
    obtain ⟨c, -, rfl⟩ := (mem_repl).1 hb
    exact isOrd_lst _

theorem beth_mono (h : α ⊆ β) : beth α ⊆ beth β := fun z hz => by
  rcases mem_beth.1 hz with hz | ⟨γ, hγ, hz⟩
  · exact mem_beth.2 (.inl hz)
  · exact mem_beth.2 (.inr ⟨γ, h γ hγ, hz⟩)

theorem beth_empty : beth ∅ = (omega : V) := by
  refine Subset.antisymm (fun z hz => ?_) (omega_subset_beth _)
  rcases mem_beth.1 hz with hz | ⟨γ, hγ, -⟩
  exacts [hz, (notMem_empty γ hγ).elim]

/-- The value of the beth function at a limit ordinal is the supremum of the earlier values. -/
theorem beth_lim (hα : IsLim α) : beth α = bigU α beth := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases mem_beth.1 hz with hz | ⟨γ, hγ, hz⟩
    · obtain ⟨β, hβ⟩ := hα.2.1
      exact (mem_bigU).2 ⟨β, hβ, omega_subset_beth β z hz⟩
    · exact (mem_bigU).2 ⟨_, hα.2.2 γ hγ, mem_beth.2 (.inr ⟨γ, by simp, hz⟩)⟩
  · obtain ⟨β, hβ, hz⟩ := (mem_bigU).1 hz
    exact beth_mono (hα.1.1 β hβ) z hz

/-! ### The ordinals `ω + α` -/

theorem omegaAdd_eq (α : V) : omegaAdd α = (omega : V) ∪ bigU α fun β => succ (omegaAdd β) := by
  rw [omegaAdd, recV_eq]
  exact congrArg _ (bigU_congr fun y hy => by rw [app_lam hy]; rfl)

theorem mem_omegaAdd {z : V} :
    z ∈ omegaAdd α ↔ z ∈ (omega : V) ∨ ∃ β, β ∈ α ∧ z ∈ succ (omegaAdd β) := by
  rw [omegaAdd_eq, mem_union, mem_bigU]

theorem omega_subset_omegaAdd (α : V) : omega ⊆ omegaAdd α := fun _ h => mem_omegaAdd.2 (.inl h)

theorem omegaAdd_mem (h : β ∈ α) : omegaAdd β ∈ omegaAdd α :=
  mem_omegaAdd.2 (.inr ⟨β, h, by simp⟩)

theorem isOrd_omegaAdd (hα : IsOrd α) : IsOrd (omegaAdd α) := by
  refine IsOrd.induction (P := fun α => IsOrd (omegaAdd α)) (fun α _ ih => ?_) hα
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · rcases mem_omegaAdd.1 hy with hy | ⟨β, hβ, hy⟩
    · exact mem_omegaAdd.2 (.inl (isOrd_omega.trans hz hy))
    · exact mem_omegaAdd.2 (.inr ⟨β, hβ, (ih β hβ).succ.trans hz hy⟩)
  · rcases mem_omegaAdd.1 hy with hy | ⟨β, hβ, hy⟩
    · exact (isOrd_omega.mem hy).1
    · exact ((ih β hβ).succ.mem hy).1

theorem omegaAdd_empty : omegaAdd ∅ = (omega : V) := by
  refine Subset.antisymm (fun z hz => ?_) (omega_subset_omegaAdd _)
  rcases mem_omegaAdd.1 hz with hz | ⟨γ, hγ, -⟩
  exacts [hz, (notMem_empty γ hγ).elim]

theorem omegaAdd_mono (h : α ⊆ β) : omegaAdd α ⊆ omegaAdd β := fun z hz => by
  rcases mem_omegaAdd.1 hz with hz | ⟨γ, hγ, hz⟩
  · exact mem_omegaAdd.2 (.inl hz)
  · exact mem_omegaAdd.2 (.inr ⟨γ, h γ hγ, hz⟩)

theorem omegaAdd_succ (hα : IsOrd α) : omegaAdd (succ α) = succ (omegaAdd α) := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => mem_omegaAdd.2 (.inr ⟨α, by simp, hz⟩)⟩
  rcases mem_omegaAdd.1 hz with hz | ⟨β, hβ, hz⟩
  · exact mem_succ.2 (.inl (omega_subset_omegaAdd α z hz))
  · have hβO := hα.succ.mem hβ
    refine ((isOrd_omegaAdd hβO).succ.mem hz).mem_succ_iff (isOrd_omegaAdd hα) |>.2 ?_
    exact Subset.trans (((isOrd_omegaAdd hβO).succ.mem hz).mem_succ_iff (isOrd_omegaAdd hβO) |>.1
      hz) (omegaAdd_mono ((hβO.mem_succ_iff hα).1 hβ))

theorem omegaAdd_lim (hα : IsLim α) : omegaAdd α = bigU α omegaAdd := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases mem_omegaAdd.1 hz with hz | ⟨γ, hγ, hz⟩
    · obtain ⟨β, hβ⟩ := hα.2.1
      exact (mem_bigU).2 ⟨β, hβ, omega_subset_omegaAdd β z hz⟩
    · exact (mem_bigU).2 ⟨_, hα.2.2 γ hγ, mem_omegaAdd.2 (.inr ⟨γ, by simp, hz⟩)⟩
  · obtain ⟨β, hβ, hz⟩ := (mem_bigU).1 hz
    exact omegaAdd_mono (hα.1.1 β hβ) z hz

theorem isLim_omegaAdd (hα : IsLim α) : IsLim (omegaAdd α) := by
  refine ⟨isOrd_omegaAdd hα.1, ⟨∅, omega_subset_omegaAdd α _ empty_mem_omega⟩, fun z hz => ?_⟩
  rw [omegaAdd_lim hα, mem_bigU] at hz
  obtain ⟨β, hβ, hz⟩ := hz
  have hβO := isOrd_omegaAdd (hα.1.mem hβ)
  exact (hβO.mem hz).succ.mem_of_subset_of_mem (isOrd_omegaAdd hα.1)
    (fun y hy => ((hβO.mem hz).succ.mem hy).mem_of_subset_of_mem hβO
      (((hβO.mem hz).succ.mem hy).mem_succ_iff (hβO.mem hz) |>.1 hy) hz) (omegaAdd_mem hβ)

/-- `α ≤ ω + α`. -/
theorem subset_omegaAdd (hα : IsOrd α) : α ⊆ omegaAdd α := by
  refine IsOrd.induction (P := fun α => α ⊆ omegaAdd α) (fun α hα ih β hβ => ?_) hα
  exact (hα.mem hβ).mem_of_subset_of_mem (isOrd_omegaAdd hα) (ih β hβ) (omegaAdd_mem hβ)

/-- Every infinite ordinal is `ω + β` for some `β`. -/
theorem exists_omegaAdd_eq (hα : IsOrd α) (hω : omega ⊆ α) :
    ∃ β, IsOrd β ∧ β ⊆ α ∧ omegaAdd β = α := by
  obtain ⟨β, hβ, h1, h2⟩ := hα.exists_least (P := fun β => α ⊆ omegaAdd β) (subset_omegaAdd hα)
  refine ⟨β, hβ, (hα.mem_or_subset hβ).resolve_left fun h => h2 α h (subset_omegaAdd hα),
    Subset.antisymm (fun z hz => ?_) h1⟩
  rcases mem_omegaAdd.1 hz with hz | ⟨γ, hγ, hz⟩
  · exact hω z hz
  · have hγO := isOrd_omegaAdd (hβ.mem hγ)
    have h3 := (hγO.mem_or_subset hα).resolve_right (h2 γ hγ)
    exact (hγO.succ.mem hz).mem_of_subset_of_mem hα ((hγO.succ.mem hz).mem_succ_iff hγO |>.1 hz) h3

end ZF

section ZFC

variable [IsZFC V] {α β γ κ μ x y S T : V}

/-! ### Cardinalities -/

theorem card_spec (x : V) : IsCard (card x) ∧ x ≼ᶜ card x ∧ card x ≼ᶜ x := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card x
  have h3 : card x = κ :=
    (lst_eq_iff.2 (.inl ⟨hκ.1, h1, fun γ hγ h' => hκ.2 γ hγ (h2.trans h')⟩)).symm
  exact h3 ▸ ⟨hκ, h1, h2⟩

theorem isCard_card (x : V) : IsCard (card x) := (card_spec x).1

theorem leC_card (x : V) : x ≼ᶜ card x := (card_spec x).2.1

theorem card_leC (x : V) : card x ≼ᶜ x := (card_spec x).2.2

theorem IsCard.card_eq_of (hκ : IsCard κ) (h1 : x ≼ᶜ κ) (h2 : κ ≼ᶜ x) : card x = κ :=
  (isCard_card x).eq_of_leC hκ ((card_leC x).trans h1) (h2.trans (leC_card x))

theorem IsCard.card_eq (hκ : IsCard κ) : card κ = κ := hκ.card_eq_of (.refl κ) (.refl κ)

theorem card_subset_iff : card x ⊆ card y ↔ x ≼ᶜ y :=
  ⟨fun h => ((leC_card x).trans (leC_of_subset h)).trans (card_leC y),
    fun h => (isCard_card x).subset_of_leC (isCard_card y).1
      (((card_leC x).trans h).trans (leC_card y))⟩

theorem card_eq_iff : card x = card y ↔ x ≼ᶜ y ∧ y ≼ᶜ x :=
  ⟨fun h => ⟨card_subset_iff.1 (h ▸ Subset.refl _), card_subset_iff.1 (h ▸ Subset.refl _)⟩,
    fun h => Subset.antisymm (card_subset_iff.2 h.1) (card_subset_iff.2 h.2)⟩

/-- The cardinality of a set is contained in every ordinal into which the set injects. -/
theorem card_subset_of_leC (hα : IsOrd α) (h : x ≼ᶜ α) : card x ⊆ α :=
  (isCard_card x).subset_of_leC hα ((card_leC x).trans h)

theorem sizeLt_iff_card_mem (hκ : IsOrd κ) : SizeLt x κ ↔ card x ∈ κ :=
  ⟨fun ⟨_, hα, h⟩ => (isCard_card x).1.mem_of_subset_of_mem hκ
    (card_subset_of_leC (hκ.mem hα) h) hα, fun h => ⟨_, h, leC_card x⟩⟩

theorem omega_subset_card (h : omega ≼ᶜ x) : omega ⊆ card x :=
  isCard_omega.subset_of_leC (isCard_card x).1 (h.trans (leC_card x))

/-! ### The successor cardinal of an infinite set -/

/-- The successor cardinal of an infinite set is regular. -/
theorem smallCard_csucc (h : omega ≼ᶜ x) : SmallCard (csucc x) :=
  smallCard_hartogs h (square_leC h) (isOrd_csucc x) fun _ => mem_csucc

theorem isReg_csucc (h : omega ≼ᶜ x) : IsReg (csucc x) := (smallCard_csucc h).1

theorem isLim_csucc (h : omega ≼ᶜ x) : IsLim (csucc x) := (isReg_csucc h).1

theorem cof_csucc (h : omega ≼ᶜ x) : cof (csucc x) = csucc x := (isReg_csucc h).cof_eq

/-- Having size less than the successor cardinal of `x` is having size at most the size of `x`. -/
theorem sizeLt_csucc_iff : SizeLt y (csucc x) ↔ y ≼ᶜ x :=
  ⟨fun ⟨_, hα, h⟩ => h.trans (mem_csucc.1 hα).2,
    fun h => ⟨card y, mem_csucc.2 ⟨(isCard_card y).1, (card_leC y).trans h⟩, leC_card y⟩⟩

theorem csucc_leC_iff : csucc x ≼ᶜ y ↔ ¬ y ≼ᶜ x := by
  rw [← sizeLt_csucc_iff (y := y), (isCard_csucc x).sizeLt_iff, not_not]

theorem leC_csucc (x : V) : x ≼ᶜ csucc x := (leC_total x _).resolve_right (not_csucc_leC x)

theorem csucc_card (x : V) : csucc (card x) = csucc x := ext fun β => by
  rw [mem_csucc, mem_csucc]
  exact and_congr_right fun _ => ⟨fun h => h.trans (card_leC x), fun h => h.trans (leC_card x)⟩

/-! ### Values of the beth function -/

/-- A set injects into its power set. -/
theorem leC_power_self (x : V) : x ≼ᶜ power x := by
  refine leC_of (F := fun a => upair a a) (fun a ha => mem_power.2 fun z hz => ?_) fun a b _ _ h =>
    ?_
  · rw [mem_upair, or_self] at hz; exact hz ▸ ha
  · have h1 : a ∈ upair a a := by simp
    rw [h, mem_upair, or_self] at h1
    exact h1

/-- The value of the beth function at a successor ordinal. -/
theorem beth_succ (hα : IsOrd α) : beth (succ α) = card (power (beth α)) := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => mem_beth.2 (.inr ⟨α, by simp, hz⟩)
  rcases mem_beth.1 hz with hz | ⟨β, hβ, hz⟩
  · exact omega_subset_card ((leC_of_subset (omega_subset_beth α)).trans (leC_power_self _)) z hz
  · exact card_subset_iff.2 (power_leC (leC_of_subset
      (beth_mono (((hα.succ.mem hβ).mem_succ_iff hα).1 hβ)))) z hz

/-- The union of a set of cardinals is a cardinal. -/
theorem isCard_sUnion {a : V} (h : ∀ κ, κ ∈ a → IsCard κ) : IsCard (sUnion a) := by
  refine ⟨isOrd_sUnion fun κ hκ => (h κ hκ).1, fun β hβ h' => ?_⟩
  obtain ⟨κ, hκ, h1⟩ := mem_sUnion.1 hβ
  exact (h κ hκ).2 β h1 ((leC_of_subset (subset_sUnion hκ)).trans h')

theorem isCard_beth (hα : IsOrd α) : IsCard (beth α) := by
  refine IsOrd.induction (P := fun α => IsCard (beth α)) (fun α hα ih => ?_) hα
  rcases hα.cases with rfl | ⟨β, hβ, rfl⟩ | h
  · rw [beth_empty]; exact isCard_omega
  · rw [beth_succ hβ]; exact isCard_card _
  · rw [beth_lim h, bigU]
    refine isCard_sUnion fun κ hκ => ?_
    obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hκ
    exact ih β hβ

theorem beth_mem_beth (h : β ∈ α) : beth β ∈ beth α :=
  mem_beth.2 (.inr ⟨β, h, ((isCard_card _).mem_iff (isOrd_beth β)).2 fun h' =>
    not_power_leC (beth β) ((leC_card _).trans h')⟩)

theorem subset_beth (hα : IsOrd α) : α ⊆ beth α := by
  refine IsOrd.induction (P := fun α => α ⊆ beth α) (fun α hα ih β hβ => ?_) hα
  exact (hα.mem hβ).mem_of_subset_of_mem (isOrd_beth α) (ih β hβ) (beth_mem_beth hβ)

/-! ### The size of `ω + α` -/

theorem omegaAdd_leC (hγ : IsOrd γ) (hω : omega ⊆ γ) (hα : IsOrd α) (h : α ≼ᶜ γ) :
    omegaAdd α ≼ᶜ γ := by
  revert h
  refine IsOrd.induction (P := fun α => α ≼ᶜ γ → omegaAdd α ≼ᶜ γ) (fun α hα ih h => ?_) hα
  rw [omegaAdd_eq]
  refine union_leC_ord hγ hω (leC_of_subset hω) (bigU_leC_ord hγ hω h (by prove_def) fun β hβ => ?_)
  exact (succ_leC_ord (isOrd_omegaAdd (hα.mem hβ)) (omega_subset_omegaAdd β)).trans
    (ih β hβ ((leC_of_subset (hα.1 β hβ)).trans h))

/-- `ω + κ = κ` for an uncountable cardinal `κ`. -/
theorem IsCard.omegaAdd_eq (hκ : IsCard κ) (hω : omega ∈ κ) : omegaAdd κ = κ := by
  refine Subset.antisymm (fun z hz => ?_) (subset_omegaAdd hκ.1)
  rcases mem_omegaAdd.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hκ.1.1 _ hω z hz
  · have hβO := hκ.1.mem hβ
    have h1 := hκ.1.union_mem hβ hω
    have h2 : omegaAdd β ∈ κ := (hκ.mem_iff (isOrd_omegaAdd hβO)).2 fun h => hκ.2 _ h1 (h.trans
      (omegaAdd_leC (hκ.1.mem h1) (fun z hz => mem_union.2 (.inr hz)) hβO
        (leC_of_subset fun z hz => mem_union.2 (.inl hz))))
    exact hκ.1.trans hz ((hκ.isLim (hκ.1.1 _ hω)).2.2 _ h2)

/-- A strongly inaccessible cardinal is closed under cardinal successors. -/
theorem csucc_mem_of_isInacc {δ : V} (hκ : IsInacc κ) (hδ : δ ∈ κ) : csucc δ ∈ κ := by
  obtain ⟨γ, hγ, h1⟩ := hκ.2.2 δ hδ
  have h2 : csucc δ ∈ csucc γ :=
    mem_csucc.2 ⟨isOrd_csucc δ, (csucc_leC_iff.2 (not_power_leC δ)).trans h1⟩
  exact hκ.1.isCard.csucc_subset hγ _ h2

end ZFC

end SetModel
