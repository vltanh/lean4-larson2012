module

public import Larson2012.Sharps.InnerModels
public import Larson2012.Sharps.TheoryOfReals

/-!
# `A^#` in larger models

One formula defines `A^#` in all models of ZF (`UP.isSharp`), and the notion is absolute between a
model of ZF and a larger model in which it is a transitive class.

* `EndEmb.isSharp_map`: if the two models have the same ordinals, then `A^#` in the smaller model is
  `A^#` in the larger one.
* `EndEmb.mem_codeSet_iff`: the coding of sentences by reals is absolute.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u v

namespace Larson2012

section Uniform

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isIncr (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsIncr (f A c) (g A c) (h A c) := by unfold Larson2012.IsIncr; prove_up

@[defnu] protected theorem UT.cases {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P)
    (hf : UT f) (hg : UT g) : UT fun A c => cases (P A c) (f A c) (g A c) := by
  unfold Larson2012.cases; prove_up

@[defnu] protected theorem UT.interp (hf : UT f) (hg : UT g) :
    UT fun A c => interp (f A c) (g A c) := by unfold Larson2012.interp; prove_up

@[defnu] protected theorem UT.sentences (hf : UT f) : UT fun A c => sentences (f A c) := by
  unfold Larson2012.sentences; prove_up

@[defnu] protected theorem UP.isEM (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => IsEM (f A c) (g A c) (h A c) (k A c) :=
  UP.congr (by prove_up) fun _ _ => isEM_iff

@[defnu] protected theorem UP.isRealsOf (hf : UT f) : UP fun A c => IsRealsOf (f A c) := by
  unfold Larson2012.IsRealsOf; prove_up

@[defnu] protected theorem UP.isSharp (hf : UT f) (hg : UT g) :
    UP fun A c => IsSharp (f A c) (g A c) := by unfold Larson2012.IsSharp; prove_up

@[defnu] protected theorem UP.isEnumHF (hf : UT f) : UP fun A c => IsEnumHF (f A c) := by
  unfold Larson2012.IsEnumHF; prove_up

@[defnu] protected theorem UT.decode (hf : UT f) (hg : UT g) :
    UT fun A c => decode (f A c) (g A c) := by unfold Larson2012.decode; prove_up

@[defnu] protected theorem UT.codeSet (hf : UT f) (hg : UT g) :
    UT fun A c => codeSet (f A c) (g A c) := by unfold Larson2012.codeSet; prove_up

end Uniform

/-- There is an enumeration of `V_ω`. -/
theorem exists_isEnumHF {V : Type u} [L.Structure V] [IsZFC V] : ∃ u : V, IsEnumHF u := by
  obtain ⟨u, h1, h2, h3⟩ := exists_enum_omega ∅ (Vs_omega_leC (V := V))
  exact ⟨u, h1.isFunc fun k hk => (h2 k hk).elim id fun h =>
    h ▸ ord_mem_Vs isLim_omega empty_mem_omega, h3⟩

theorem sentences_mono {V : Type u} [L.Structure V] [IsZF V] {A A' : V} (h : A ⊆ A') :
    sentences A ⊆ sentences A' := fun z hz => by
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  exact opair_mem_prod.2 ⟨hc, FinSeq_mono (fun a ha => mem_union.2 ((mem_union.1 ha).imp (h a) id))
    p hp⟩

end Larson2012

namespace SetModel.EndEmb

open Larson2012

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem isRealsOf_iff (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {A : W} :
    IsRealsOf (e A) ↔ IsRealsOf A := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr => e.mem_Rl_iff.1 (h1 _ (e.mem_iff.2 hr)), fun r hr h =>
      e.mem_iff.1 (h2 _ (e.mem_Rl_iff.2 hr) ((e.inL_iff he).2 h))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨e.forall_mem.2 fun r hr => e.mem_Rl_iff.2 (h1 r hr), fun r hr h => ?_⟩
    obtain ⟨r, rfl⟩ := e.exists_of_inL he h
    exact e.mem_iff.2 (h2 r (e.mem_Rl_iff.1 hr) ((e.inL_iff he).1 h))

/-- **`A^#` is `A^#` in every larger model with the same ordinals.** -/
theorem isSharp_map (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {A B : W} (h : IsSharp A B) :
    IsSharp (e A) (e B) := by
  refine ⟨(e.isRealsOf_iff he).2 h.1, e.map_sentences A ▸ e.subset_iff.2 h.2.1, fun α hα => ?_⟩
  obtain ⟨α, rfl⟩ := he α hα
  obtain ⟨β, I, h1, h2⟩ := h.2.2 α (e.isOrd_iff.1 hα)
  exact ⟨e β, e I, e.isEM_iff.2 h1, by rw [← e.map_ot, h2]⟩

/-- An isomorphism maps the sharp of the reals to the sharp of the reals. -/
theorem isSharp_Rl_of_surjective (he : Function.Surjective e) {B : W} (h : IsSharp (Rl W) B) :
    IsSharp (Rl U) (e B) :=
  e.map_Rl_eq (fun x _ => he x) ▸ e.isSharp_map (fun x _ => he x) h

/-- An enumeration of `V_ω` is one in every larger model. -/
theorem isEnumHF_map {u : W} (h : IsEnumHF u) : IsEnumHF (e u) := by
  refine ⟨by have := e.isFunc_iff.2 h.1; rwa [e.map_omega, e.map_Vs_omega] at this,
    fun c hc => ?_⟩
  rw [← e.map_Vs_omega] at hc
  obtain ⟨c, hc', rfl⟩ := e.mem_map.1 hc
  obtain ⟨k, hk, rfl⟩ := h.2 c hc'
  exact ⟨e k, e.mem_omega_iff.2 hk, (e.map_app u k).symm⟩

/-- An enumeration of `V_ω` of a larger model that belongs to the smaller model is one there. -/
theorem isEnumHF_of_map {u : W} (h : IsEnumHF (e u)) : IsEnumHF u := by
  refine ⟨e.isFunc_iff.1 (by rw [e.map_omega, e.map_Vs_omega]; exact h.1), fun c hc => ?_⟩
  obtain ⟨k, hk, h1⟩ := h.2 (e c) (by rw [← e.map_Vs_omega]; exact e.mem_iff.2 hc)
  rw [← e.map_omega] at hk
  obtain ⟨m, hm, rfl⟩ := e.mem_map.1 hk
  exact ⟨m, hm, e.inj (by rw [e.map_app, h1])⟩

@[simp] theorem map_decode (u x : W) : e (decode u x) = decode (e u) (e x) := by
  unfold decode
  rw [e.map_opair, e.map_app, e.map_tg, e.map_lam (F' := fun i =>
    cases (tg (row i (odd (odd (e x)))) = ∅) (tg (odd (row i (odd (odd (e x))))))
      (odd (row i (odd (odd (e x)))))) fun w _ => ?_, e.map_tg, e.map_odd]
  rw [e.map_cases]
  simp only [← e.map_odd, ← e.map_row, ← e.map_tg, ← e.map_empty, e.eq_iff]

/-- The coding of sentences by reals is absolute. -/
@[simp] theorem mem_codeSet_iff {u B x : W} : e x ∈ codeSet (e u) (e B) ↔ x ∈ codeSet u B := by
  unfold codeSet
  rw [mem_sep (by prove_def), mem_sep (by prove_def), ← e.map_decode, e.mem_iff]
  exact and_congr_left fun _ => e.mem_Rl_iff

end SetModel.EndEmb
