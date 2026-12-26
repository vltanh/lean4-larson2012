module

public import Larson2012.Sharps.TheoryOfReals

/-!
# `A^#` in larger models

The notions in the definition of `A^#` are absolute between a model of ZF and a larger model in
which it is a transitive class.

* `EndEmb.isEM_iff`: the models `Γ(B, α)` are absolute.
* `EndEmb.isSharp_map`: if the two models have the same ordinals, then `A^#` in the smaller model is
  `A^#` in the larger one.
* `EndEmb.map_codeSet_iff`: the coding of sentences by reals is absolute.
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

end Larson2012

namespace SetModel.EndEmb

open Larson2012

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem isIncr_iff {f N I : W} : IsIncr (e f) (e N) (e I) ↔ IsIncr f N I := by
  unfold IsIncr
  rw [e.isFunc_iff]
  refine and_congr_right fun _ => ⟨fun h i j hj hi => ?_, fun h i j hj hi => ?_⟩
  · have := h (e i) (e j) (e.mem_iff.2 hj) (e.mem_iff.2 hi)
    rwa [← e.map_app, ← e.map_app, e.mem_iff] at this
  · obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    rw [← e.map_app, ← e.map_app, e.mem_iff]
    exact h i j hj' hi'

@[simp] theorem map_cases (P : Prop) (x y : W) : e (cases P x y) = cases P (e x) (e y) := by
  by_cases h : P
  · rw [cases_pos h, cases_pos h]
  · rw [cases_neg h, cases_neg h]

@[simp] theorem map_interp (f p : W) : e (interp f p) = interp (e f) (e p) := by
  unfold interp
  rw [e.map_lam (F' := fun i => cases (app (e p) i ∈ (omega : U)) (app (e f) (app (e p) i))
    (app (e p) i)) fun w _ => ?_, e.map_dom]
  rw [e.map_cases, ← e.map_app p w, ← e.map_app f, ← e.map_omega, e.mem_iff]

@[simp] theorem map_ot (x : W) : e (ot x) = ot (e x) := by
  unfold ot; simp

@[simp] theorem map_sentences (A : W) : e (sentences A) = sentences (e A) := by
  unfold sentences; simp

/-- The finite increasing sequences of elements of a set of a transitive submodel belong to it. -/
theorem isIncr_iff_exists {f : U} {N I : W} (hN : N ∈ (omega : W)) :
    IsIncr f (e N) (e I) ↔ ∃ f', f = e f' ∧ IsIncr f' N I := by
  refine ⟨fun h => ?_, fun ⟨f', h1, h2⟩ => h1 ▸ e.isIncr_iff.2 h2⟩
  have h1 : f ∈ FinSeq (e I) := mem_FinSeq.2 ⟨_, e.map_omega ▸ e.mem_iff.2 hN, h.1⟩
  rw [← e.map_FinSeq] at h1
  obtain ⟨f', -, rfl⟩ := e.mem_map.1 h1
  exact ⟨f', rfl, e.isIncr_iff.1 h⟩

/-- The theory of the increasing sequences of indiscernibles is absolute. -/
theorem forall_theory_iff {A B β I : W} :
    (∀ N f c p, N ∈ (omega : U) → IsIncr f N (e I) → c ∈ Vs (omega : U) → p ∈ FinSeq (e A ∪ N) →
      (opair c p ∈ e B ↔ interp f p ∈ Sat (Lv (e A) (e β)) c)) ↔
    ∀ N f c p, N ∈ (omega : W) → IsIncr f N I → c ∈ Vs (omega : W) → p ∈ FinSeq (A ∪ N) →
      (opair c p ∈ B ↔ interp f p ∈ Sat (Lv A β) c) := by
  constructor
  · intro h N f c p hN hf hc hp
    have := h (e N) (e f) (e c) (e p) (e.map_omega ▸ e.mem_iff.2 hN) (e.isIncr_iff.2 hf)
      (e.map_Vs_omega ▸ e.mem_iff.2 hc) (by rwa [← e.map_union, ← e.map_FinSeq, e.mem_iff])
    rwa [← e.map_opair, ← e.map_interp, ← e.map_Lv, ← e.map_Sat, e.mem_iff, e.mem_iff] at this
  · intro h N f c p hN hf hc hp
    obtain ⟨N, hN', rfl⟩ := e.mem_map.1 (e.map_omega.symm ▸ hN)
    obtain ⟨c, hc', rfl⟩ := e.mem_map.1 (e.map_Vs_omega.symm ▸ hc)
    rw [← e.map_union, ← e.map_FinSeq] at hp; obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
    obtain ⟨f, rfl, hf'⟩ := (e.isIncr_iff_exists hN').1 hf
    rw [← e.map_opair, ← e.map_interp, ← e.map_Lv, ← e.map_Sat, e.mem_iff, e.mem_iff]
    exact h N f c p hN' hf' hc' hp'

/-- Definability from finitely many elements of `A` and `I` is absolute. -/
theorem exists_definable_iff {A β I x : W} :
    (∃ N f c p, N ∈ (omega : U) ∧ IsIncr f N (e I) ∧ c ∈ Vs (omega : U) ∧
      p ∈ FinSeq (e A ∪ N) ∧ ∀ z, z ∈ Lv (e A) (e β) →
        (snoc (interp f p) z ∈ Sat (Lv (e A) (e β)) c ↔ z = e x)) ↔
    ∃ N f c p, N ∈ (omega : W) ∧ IsIncr f N I ∧ c ∈ Vs (omega : W) ∧
      p ∈ FinSeq (A ∪ N) ∧ ∀ z, z ∈ Lv A β →
        (snoc (interp f p) z ∈ Sat (Lv A β) c ↔ z = x) := by
  have key : ∀ f c p : W, (∀ z, z ∈ Lv (e A) (e β) →
      (snoc (interp (e f) (e p)) z ∈ Sat (Lv (e A) (e β)) (e c) ↔ z = e x)) ↔
      ∀ z, z ∈ Lv A β → (snoc (interp f p) z ∈ Sat (Lv A β) c ↔ z = x) := fun f c p => by
    rw [← e.map_Lv, e.forall_mem]
    refine forall₂_congr fun z _ => ?_
    rw [← e.map_interp, ← e.map_snoc, ← e.map_Sat, e.mem_iff, e.eq_iff]
  constructor
  · rintro ⟨N, f, c, p, hN, hf, hc, hp, h⟩
    obtain ⟨N, hN', rfl⟩ := e.mem_map.1 (e.map_omega.symm ▸ hN)
    obtain ⟨c, hc', rfl⟩ := e.mem_map.1 (e.map_Vs_omega.symm ▸ hc)
    rw [← e.map_union, ← e.map_FinSeq] at hp; obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
    obtain ⟨f, rfl, hf'⟩ := (e.isIncr_iff_exists hN').1 hf
    exact ⟨N, f, c, p, hN', hf', hc', hp', (key f c p).1 h⟩
  · rintro ⟨N, f, c, p, hN, hf, hc, hp, h⟩
    exact ⟨e N, e f, e c, e p, e.map_omega ▸ e.mem_iff.2 hN, e.isIncr_iff.2 hf,
      e.map_Vs_omega ▸ e.mem_iff.2 hc, by rwa [← e.map_union, ← e.map_FinSeq, e.mem_iff],
      (key f c p).2 h⟩

/-- **The models `Γ(B, α)` are absolute.** -/
theorem isEM_iff {A B β I : W} : IsEM (e A) (e B) (e β) (e I) ↔ IsEM A B β I := by
  rw [Larson2012.isEM_iff, Larson2012.isEM_iff, e.forall_theory_iff, e.isOrd_iff, ← e.map_Lv,
    e.isZFs_iff, e.subset_iff, ← e.map_ot, e.isLim_iff, e.map_Lv]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ (and_congr ?_ (and_congr_right fun _ => and_congr ?_ ?_))
  · rw [e.forall_mem]
    refine forall₂_congr fun γ _ => ?_
    rw [e.isLim_iff, e.forall_mem, e.mem_iff]
    refine imp_congr_right fun _ => imp_congr_left (forall₂_congr fun ξ _ => ?_)
    rw [e.exists_mem (P := fun ι => ι ∈ e γ ∧ e ξ ∈ ι)]
    simp only [e.mem_iff]
  · rw [e.forall_mem]
    refine imp_congr_right fun _ => forall₂_congr fun γ _ => ?_
    rw [e.exists_mem (P := fun ι => e γ ∈ ι)]
    simp only [e.mem_iff]
  · refine ⟨fun h x hx => e.exists_definable_iff.1 (h (e x) (e.map_Lv A β ▸ e.mem_iff.2 hx)),
      fun h y hy => ?_⟩
    rw [← e.map_Lv] at hy
    obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hy
    exact e.exists_definable_iff.2 (h x hx)
  · rw [e.forall_mem]
    refine forall₂_congr fun ι _ => ?_
    rw [← e.map_inter, ← e.map_ot, e.isLim_iff, e.forall_mem]
    exact imp_congr_right fun _ => forall₂_congr fun x _ => e.exists_definable_iff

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
