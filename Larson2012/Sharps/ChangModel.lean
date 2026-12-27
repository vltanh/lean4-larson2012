module

public import Larson2012.Sharps.InnerModels
public import Larson2012.ChangModel.Absoluteness
public import Larson2012.Sharps.Stretching

/-!
# The theory of the indiscernibles in inner models (Section 7)

Let `M` be a transitive model of ZF and DC that contains `A`, all ordinals and all countable sets of
ordinals. If a theory `B` with models `Γ(B, α)` for all ordinals `α` exists, then it belongs to `M`,
because it is computed from a model `Γ(B, ω)`, and it is such a theory in the sense of `M`
(`IsEMTheory.exists_inner`). The Chang model is such a model, for `A = ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Inner

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZFC U] (e : EndEmb W U)

/-- **The theory of a model with infinitely many indiscernibles is computed from the model.** -/
theorem IsEM.theory_eq_sep {A B β I : U} (h : IsEM A B β I) (hB : B ⊆ sentences A)
    (hI : ot I = omega) : B = sep (sentences A) fun z => ∃ N f, N ∈ (omega : U) ∧ IsIncr f N I ∧
      psnd z ∈ FinSeq (A ∪ N) ∧ interp f (psnd z) ∈ Sat (Lv A β) (pfst z) := by
  refine ext fun z => ?_
  rw [mem_sep]
  constructor
  · intro hz
    obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 (hB z hz)
    obtain ⟨N, hN, hp⟩ := exists_mem_FinSeq_union hp
    obtain ⟨f, hf, -⟩ := exists_isIncr h.isOrd_mem (isOrd_of_mem_omega hN)
      (hI ▸ mem_omega_subset hN)
    rw [psnd_opair, pfst_opair]
    exact ⟨hB _ hz, N, f, hN, hf, hp, (h.theory N f c p hN hf hc hp).1 hz⟩
  · rintro ⟨hz, N, f, hN, hf, hp, h1⟩
    obtain ⟨c, p, hc, -, rfl⟩ := mem_prod.1 hz
    rw [psnd_opair] at hp h1
    rw [pfst_opair] at h1
    exact (h.theory N f c p hN hf hc hp).2 h1

/-- **The theory of the indiscernibles belongs to every transitive model of ZF and DC that contains
`A`, all ordinals and all countable sets of ordinals, and it is the theory of the indiscernibles
there.** The models `Γ(B, α)` for countable `α` belong to the inner model, and it has the criterion
by countable ordinals. -/
theorem IsEMTheory.exists_inner (hO : ∀ α : U, IsOrd α → ∃ β, e β = α)
    (hC : ∀ S : U, (∀ a, a ∈ S → IsOrd a) → S ≼ᶜ omega → ∃ T, e T = S) (hDC : DC W) {A : W}
    (hA : IsBase A) (hω : omega ≼ᶜ A) {B : U} (hB : IsEMTheory (e A) B) :
    ∃ B₀, e B₀ = B ∧ IsEMTheory A B₀ ∧ ∀ B₁, IsEMTheory A B₁ → B₁ = B₀ := by
  have key : ∀ α : U, IsOrd α → α ≼ᶜ omega → ∃ β I, IsEM (e A) B (e β) (e I) ∧ ot (e I) = α := by
    intro α hα hα'
    obtain ⟨β, I, h, h1⟩ := hB.2 α hα
    obtain ⟨β, rfl⟩ := hO β h.isOrd
    obtain ⟨I, rfl⟩ := hC I h.isOrd_mem ((leC_ot h.isOrd_mem).trans (h1 ▸ hα'))
    exact ⟨β, I, h, h1⟩
  obtain ⟨β, I, h, h1⟩ := key omega isOrd_omega (LeC.refl _)
  have h2 : e (sep (sentences A) fun z => ∃ N f, N ∈ (omega : W) ∧ IsIncr f N I ∧
      psnd z ∈ FinSeq (A ∪ N) ∧ interp f (psnd z) ∈ Sat (Lv A β) (pfst z)) = B := by
    rw [h.theory_eq_sep hB.1 h1, ← e.map_sentences]
    refine e.map_sep fun z _ => ?_
    refine (e.exists_isIncr (P := fun N f => psnd (e z) ∈ FinSeq (e A ∪ N) ∧
      interp f (psnd (e z)) ∈ Sat (Lv (e A) (e β)) (pfst (e z)))).trans ?_
    refine exists_congr fun N => exists_congr fun f => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ ?_
    · rw [← e.map_union, ← e.map_FinSeq, ← e.map_psnd, e.mem_iff]
    · rw [← e.map_psnd, ← e.map_pfst, ← e.map_Lv, e.interp_mem_Sat_iff]
  obtain ⟨B₀, rfl⟩ : ∃ B₀, e B₀ = B := ⟨_, h2⟩
  have h3 : B₀ ⊆ sentences A := e.subset_iff.1 (e.map_sentences A ▸ hB.1)
  refine ⟨B₀, rfl, (isEMTheory_iff_countable hDC hA h3).2 fun α hα hα' => ?_, fun B₁ hB₁ => ?_⟩
  · obtain ⟨β, I, h4, h5⟩ := key (e α) (e.isOrd_iff.2 hα) (e.map_omega ▸ e.leC hα')
    exact ⟨β, I, e.isEM_iff.1 h4, e.inj (by rw [e.map_ot, h5])⟩
  · have h4 : IsEMTheory (e A) (e B₁) := by
      refine ⟨e.map_sentences A ▸ e.subset_iff.2 hB₁.1, fun α hα => ?_⟩
      obtain ⟨α, rfl⟩ := hO α hα
      obtain ⟨β, I, h4, h5⟩ := hB₁.2 α (e.isOrd_iff.1 hα)
      exact ⟨_, _, e.isEM_iff.2 h4, by rw [← e.map_ot, h5]⟩
    refine e.inj (IsEMTheory.unique (e.forall_mem.2 fun a ha h' => hA.notMem a ha ?_)
      (e.map_omega ▸ e.leC hω) h4 hB)
    rwa [← e.map_omega, e.mem_iff] at h'

/-! ### The Chang model -/

variable {V : Type u} [L.Structure V] [IsZFC V]

variable (V) in
/-- The inclusion of the Chang model in the universe. -/
def changEmb : EndEmb (Chang V) V where
  toFun := Subtype.val
  mem_iff' _ _ := SetModel.coe_mem_coe
  inj := Subtype.val_injective
  exists_eq' x u hu := ⟨⟨u, chang_least.1 _ _ x.2 hu⟩, rfl⟩

/-- A countable set of ordinals belongs to the Chang model: it is the range of a sequence of
ordinals of length `ω`. -/
theorem inChang_of_countable {S : V} (hS : ∀ a, a ∈ S → IsOrd a) (h : S ≼ᶜ omega) :
    InChang S := by
  by_cases h0 : S = ∅
  · exact h0 ▸ chang_least.2.1 _ isOrd_empty
  obtain ⟨a, ha⟩ := nonempty_iff.1 h0
  obtain ⟨g, hg, h1⟩ := exists_isEnumOf h ⟨a, ha⟩
  have hO : IsOrd (sUnion (repl S succ)) := isOrd_sUnion fun x hx => by
    obtain ⟨b, hb, rfl⟩ := (mem_repl (by prove_def)).1 hx; exact (hS b hb).succ
  have hg' : IsFunc g omega (sUnion (repl S succ)) := hg.isFn.isFunc fun i hi =>
    mem_sUnion.2 ⟨_, mem_repl_of_mem (hg.app_mem hi) (by prove_def), mem_succ.2 (.inr rfl)⟩
  let g' : Chang V := ⟨g, chang_least.2.2.1 _ g hO hg'⟩
  have h2 : changEmb V (repl omega fun i => app g' i) = S := by
    rw [(changEmb V).map_repl (F' := fun i => app g i) fun i _ => (changEmb V).map_app g' i,
      (changEmb V).map_omega]
    refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (mem_repl (by prove_def)).1 hx; exact hg.app_mem hi
    · obtain ⟨i, hi, rfl⟩ := h1 x hx; exact mem_repl_of_mem hi (by prove_def)
  exact h2 ▸ (repl omega fun i => app g' i).property

/-- The set of the reals of the universe belongs to the Chang model. -/
theorem changEmb_Rl : changEmb V (Rl (Chang V)) = Rl V := by
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (changEmb V).mem_map.1 hx
    exact (changEmb V).mem_Rl_iff.2 hw
  · obtain ⟨w, rfl⟩ : ∃ w, changEmb V w = x :=
      ⟨⟨x, chang_least.2.2.1 _ x isOrd_omega (mem_Rl.1 hx)⟩, rfl⟩
    exact (changEmb V).mem_iff.2 ((changEmb V).mem_Rl_iff.1 hx)

end Inner

end Larson2012
