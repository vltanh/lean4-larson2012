module

public import Larson2012.Basic.SetTheory.CorrespondenceClosure
public import Larson2012.Sharps.RemarkableIndiscernibles

/-!
# The images of remarkable indiscernibles under elementary correspondences (Section 7)

Let `ρ` be an elementary correspondence between `L_γ(A)` and `L_{γ'}(A')` that is onto the second
model, and that relates every element of `A'` to an element of `A`. The images of remarkable
indiscernibles for `L_γ(A)` are remarkable indiscernibles for `L_{γ'}(A')` (`IsImageOf.isRem`), and
the theories of the two sets of indiscernibles agree on corresponding sentences
(`IsImageOf.opair_mem_emTh_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A A' γ γ' I I' ρ N e e' p p' c x x' : V}

/-- The correspondence `ρ` between `L_γ(A)` and `L_{γ'}(A')` is onto the second model, it relates
the elements of `A'` to elements of `A`, and `I'` is the set of the images of the elements of `I`.
-/
structure IsImageOf (A γ I A' γ' I' ρ : V) : Prop where
  cor : Cor (Lv A γ) (Lv A' γ') ρ
  isOrd : IsOrd γ
  isOrd' : IsOrd γ'
  isZF : IsZFs (Lv A γ)
  isZF' : IsZFs (Lv A' γ')
  onto : ∀ y, y ∈ Lv A' γ' → ∃ x, opair x y ∈ ρ
  base : ∀ y, y ∈ A' → ∃ x, x ∈ A ∧ opair x y ∈ ρ
  notMem : ∀ a, a ∈ A → a ∉ (omega : V)
  notMem' : ∀ a, a ∈ A' → a ∉ (omega : V)
  left : ∀ ι, ι ∈ I → ∃ ι', ι' ∈ I' ∧ opair ι ι' ∈ ρ
  right : ∀ ι', ι' ∈ I' → ∃ ι, ι ∈ I ∧ opair ι ι' ∈ ρ

/-- Two sequences of constants with the same natural numbers and with corresponding elements of `A`
and `A'`. -/
def SameConst (A A' N ρ p p' : V) : Prop := p ∈ FinSeq (A ∪ N) ∧ p' ∈ FinSeq (A' ∪ N) ∧
  dom p = dom p' ∧ ∀ i, i ∈ dom p' → (app p i ∈ N ∧ app p i = app p' i) ∨
    (app p i ∈ A ∧ app p' i ∈ A' ∧ opair (app p i) (app p' i) ∈ ρ)

namespace IsImageOf

variable (h : IsImageOf A γ I A' γ' I' ρ)
include h

theorem mem_iff (hx : opair x x' ∈ ρ) : x' ∈ γ' ↔ x ∈ γ := by
  have h5 := h.cor.isOrd_iff (isTrans_Lv A γ) (isTrans_Lv A' γ') hx
  exact ⟨fun hy => h.isZF.mem_of_isOrd h.isOrd (h5.2 (h.isOrd'.mem hy)) (h.cor.fst_mem hx),
    fun hy => h.isZF'.mem_of_isOrd h.isOrd' (h5.1 (h.isOrd.mem hy)) (h.cor.snd_mem hx)⟩

/-- An increasing sequence of images comes from an increasing sequence. -/
theorem exists_isIncr (hN : N ∈ (omega : V)) (he : IsIncr e' N I') :
    ∃ e, IsIncr e N I ∧ ∀ i, i ∈ N → opair (app e i) (app e' i) ∈ ρ := by
  obtain ⟨e, he1, h1⟩ := exists_fn_of_mem_omega (R := fun i x => x ∈ I ∧ opair x (app e' i) ∈ ρ) hN
    fun i hi => h.right _ (he.1.app_mem hi)
  refine ⟨e, ⟨he1.isFunc fun i hi => (h1 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h1 i hi).2⟩
  exact (h.cor.mem_iff (h1 i ((isOrd_of_mem_omega hN).1 _ hj _ hij)).2 (h1 j hj).2).2
    (he.2 i j hj hij)

/-- An increasing sequence has an increasing sequence of images. -/
theorem exists_isIncr_image (hN : N ∈ (omega : V)) (he : IsIncr e N I) :
    ∃ e', IsIncr e' N I' ∧ ∀ i, i ∈ N → opair (app e i) (app e' i) ∈ ρ := by
  obtain ⟨e', he1, h1⟩ := exists_fn_of_mem_omega (R := fun i x => x ∈ I' ∧ opair (app e i) x ∈ ρ) hN
    fun i hi => h.left _ (he.1.app_mem hi)
  refine ⟨e', ⟨he1.isFunc fun i hi => (h1 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h1 i hi).2⟩
  exact (h.cor.mem_iff (h1 i ((isOrd_of_mem_omega hN).1 _ hj _ hij)).2 (h1 j hj).2).1
    (he.2 i j hj hij)

/-- A finite sequence of constants for the second model comes from one for the first model. -/
theorem exists_sameConst (hp : p' ∈ FinSeq (A' ∪ N)) : ∃ p, SameConst A A' N ρ p p' := by
  obtain ⟨hd, hp1⟩ := mem_FinSeq_dom hp
  obtain ⟨p, hp2, h1⟩ := exists_fn_of_mem_omega (R := fun i x => (x ∈ N ∧ x = app p' i) ∨
    (x ∈ A ∧ app p' i ∈ A' ∧ opair x (app p' i) ∈ ρ)) hd fun i hi => by
      rcases mem_union.1 (hp1.app_mem hi) with h1 | h1
      · obtain ⟨x, hx, h2⟩ := h.base _ h1
        exact ⟨x, .inr ⟨hx, h1, h2⟩⟩
      · exact ⟨_, .inl ⟨h1, rfl⟩⟩
  refine ⟨p, mem_FinSeq_of_isFunc hd (hp2.isFunc fun i hi => ?_), hp, hp2.dom_eq, h1⟩
  exact mem_union.2 ((h1 i hi).elim (fun h => .inr h.1) fun h => .inl h.1)

/-- Corresponding sequences of constants and of indiscernibles give corresponding assignments. -/
theorem exists_pairs (hN : N ∈ (omega : V)) (hp : SameConst A A' N ρ p p')
    (he : ∀ i, i ∈ N → opair (app e i) (app e' i) ∈ ρ) :
    ∃ q, q ∈ FinSeq ρ ∧ fsq q = interp e p ∧ snq q = interp e' p' := by
  obtain ⟨-, hp2, hd, h1⟩ := hp
  obtain ⟨hdω, -⟩ := mem_FinSeq_dom hp2
  obtain ⟨q, hq⟩ : ∃ q, q = lam (dom p') fun i =>
    opair (app (interp e p) i) (app (interp e' p') i) := ⟨_, rfl⟩
  have h2 : IsFn q (dom p') := hq ▸ isFn_lam _
  have h3 : ∀ i, i ∈ dom p' → app q i = opair (app (interp e p) i) (app (interp e' p') i) :=
    fun i hi => hq ▸ app_lam hi
  have h4 := h2.dom_eq
  refine ⟨q, mem_FinSeq_of_isFunc hdω (h2.isFunc fun i hi => ?_),
    (h4 ▸ isFn_fsq q).ext (hd ▸ isFn_interp e p) fun i hi => ?_,
    (h4 ▸ isFn_snq q).ext (isFn_interp e' p') fun i hi => ?_⟩
  · have hi' : i ∈ dom p := hd.symm ▸ hi
    rw [h3 i hi]
    rcases h1 i hi with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
    · have h7 := mem_omega_subset hN _ h5
      rw [app_interp_omega hi' h7, app_interp_omega hi (h6 ▸ h7), ← h6]
      exact he _ h5
    · rwa [app_interp_real hi' (h.notMem _ h5), app_interp_real hi (h.notMem' _ h6)]
  · rw [app_fsq_of_mem (h4.symm ▸ hi), h3 i hi, pfst_opair]
  · rw [app_snq_of_mem (h4.symm ▸ hi), h3 i hi, psnd_opair]

/-- Corresponding assignments satisfy the same formulas. -/
theorem interp_mem_Sat_iff (hN : N ∈ (omega : V)) (hp : SameConst A A' N ρ p p')
    (he : ∀ i, i ∈ N → opair (app e i) (app e' i) ∈ ρ) (hc : c ∈ Vs (omega : V)) :
    interp e' p' ∈ Sat (Lv A' γ') c ↔ interp e p ∈ Sat (Lv A γ) c := by
  obtain ⟨q, hq, h1, h2⟩ := h.exists_pairs hN hp he
  rw [← h1, ← h2]
  exact (h.cor.2 c hc q hq).symm

/-- An element that is defined in the second model is the image of the element that is defined in
the first model. -/
theorem exists_defBy (hN : N ∈ (omega : V)) (hp : SameConst A A' N ρ p p')
    (he : ∀ i, i ∈ N → opair (app e i) (app e' i) ∈ ρ) (hc : c ∈ Vs (omega : V))
    (hx : DefBy (Lv A' γ') c (interp e' p') x') :
    ∃ x, opair x x' ∈ ρ ∧ DefBy (Lv A γ) c (interp e p) x := by
  obtain ⟨q, hq, h1, h2⟩ := h.exists_pairs hN hp he
  obtain ⟨x, hxx⟩ := h.onto _ hx.1
  obtain ⟨z, h3, h4⟩ := exists_preimage_of_defBy h.cor hc hq (h2.symm ▸ hx)
  rw [(h.cor.corCl.eq_iff h4 (h.cor.subset_corCl _ hxx)).2 rfl, h1] at h3
  exact ⟨x, hxx, h3⟩

/-- **The images of remarkable indiscernibles are remarkable indiscernibles.** -/
theorem isRem (hR : IsRem A γ I) : IsRem A' γ' I' where
  subset ι' hι' := by
    obtain ⟨ι, hι, h1⟩ := h.right ι' hι'
    exact (h.mem_iff h1).2 (hR.subset _ hι)
  unbounded ξ' hξ' := by
    obtain ⟨ξ, hξ⟩ := h.onto ξ' (ord_subset_Lv A' h.isOrd' _ hξ')
    obtain ⟨ι, hι, h1⟩ := hR.unbounded ξ ((h.mem_iff hξ).1 hξ')
    obtain ⟨ι', hι', h2⟩ := h.left ι hι
    exact ⟨ι', hι', (h.cor.mem_iff hξ h2).1 h1⟩
  indisc N e₁ e₂ c p' hN he₁ he₂ hc hp' := by
    obtain ⟨p, hp⟩ := h.exists_sameConst hp'
    obtain ⟨f₁, hf₁, h1⟩ := h.exists_isIncr hN he₁
    obtain ⟨f₂, hf₂, h2⟩ := h.exists_isIncr hN he₂
    rw [h.interp_mem_Sat_iff hN hp h1 hc, h.interp_mem_Sat_iff hN hp h2 hc]
    exact hR.indisc N f₁ f₂ c p hN hf₁ hf₂ hc hp.1
  remarkable N m e₁ e₂ c p' x₁ x₂ hN hm he₁ he₂ hee hc hp' hx₁ hx₂ hxm := by
    obtain ⟨p, hp⟩ := h.exists_sameConst hp'
    obtain ⟨f₁, hf₁, h1⟩ := h.exists_isIncr hN he₁
    obtain ⟨f₂, hf₂, h2⟩ := h.exists_isIncr hN he₂
    obtain ⟨y₁, h3, h4⟩ := h.exists_defBy hN hp h1 hc hx₁
    obtain ⟨y₂, h5, h6⟩ := h.exists_defBy hN hp h2 hc hx₂
    refine (h.cor.eq_iff h3 h5).1 (hR.remarkable N m f₁ f₂ c p y₁ y₂ hN hm hf₁ hf₂ (fun i hi => ?_)
      hc hp.1 h4 h6 ((h.cor.mem_iff h3 (h1 m hm)).2 hxm))
    have hi' := (isOrd_of_mem_omega hN).1 _ hm _ hi
    exact (h.cor.eq_iff (h1 i hi') (h2 i hi')).2 (hee i hi)

/-- The theories of the indiscernibles and of their images agree on corresponding sentences. -/
theorem opair_mem_emTh_iff (hR : IsRem A γ I) (hN : N ∈ (omega : V)) (he : IsIncr e N I)
    (hc : c ∈ Vs (omega : V)) (hp : SameConst A A' N ρ p p') :
    opair c p' ∈ emTh A' γ' I' ↔ opair c p ∈ emTh A γ I := by
  obtain ⟨e', he', h1⟩ := h.exists_isIncr_image hN he
  rw [(h.isRem hR).mem_emTh_iff h.notMem' hN he' hc hp.2.1,
    hR.mem_emTh_iff h.notMem hN he hc hp.1, h.interp_mem_Sat_iff hN hp h1 hc]

/-- The set of the images has the same order type. -/
theorem ot_eq (hI : I ⊆ γ) : ot I' = ot I := by
  have hIO : ∀ a, a ∈ I → IsOrd a := fun a ha => h.isOrd.mem (hI a ha)
  have hIO' : ∀ a, a ∈ I' → IsOrd a := fun a ha => by
    obtain ⟨ι, hι, h1⟩ := h.right a ha
    exact h.isOrd'.mem ((h.mem_iff h1).2 (hI _ hι))
  obtain ⟨φ, hφ, h1⟩ := exists_fn_of_unique (R := fun x y => y ∈ I' ∧ opair x y ∈ ρ) I
    (fun ι hι => h.left ι hι) fun x _ y y' h1 h2 => h.cor.right_unique h1.2 h2.2
  refine (ot_eq_ot hIO hIO' (hφ.isFunc fun ι hι => (h1 ι hι).1) (fun ξ η hξ hη =>
    h.cor.mem_iff (h1 ξ hξ).2 (h1 η hη).2) fun ι' hι' => ?_).symm
  obtain ⟨ι, hι, h2⟩ := h.right ι' hι'
  exact ⟨ι, hι, h.cor.right_unique (h1 ι hι).2 h2⟩

end IsImageOf

end Larson2012
