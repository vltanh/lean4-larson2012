module

public import Larson2012.Sharps.Stretching

/-!
# The models of a theory of indiscernibles in transitive models of ZF (Section 7)

The relation `IsEM A B β I` is absolute between transitive models of ZF (`EndEmb.isEM_iff`), because
all its quantifiers are bounded by sets that are computed absolutely from `A`, `β` and `I`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u v

namespace SetModel.EndEmb

open Larson2012

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U) {A B β I N f p : W}

theorem map_ot (S : W) : e (ot S) = ot (e S) := e.map_col S S

theorem map_cases {P : Prop} (x y : W) : e (cases P x y) = cases P (e x) (e y) := by
  by_cases h : P
  · rw [cases_pos h, cases_pos h]
  · rw [cases_neg h, cases_neg h]

@[simp] theorem map_decode (u x : W) : e (decode u x) = decode (e u) (e x) := by
  unfold decode
  rw [e.map_opair, e.map_app, e.map_tg, e.map_lam (F' := fun i =>
    cases (tg (row i (odd (odd (e x)))) = ∅) (tg (odd (row i (odd (odd (e x))))))
      (odd (row i (odd (odd (e x)))))) fun w _ => ?_, e.map_tg, e.map_odd]
  rw [e.map_cases]
  simp only [← e.map_odd, ← e.map_row, ← e.map_tg, ← e.map_empty, e.eq_iff]

theorem map_interp (f p : W) : e (interp f p) = interp (e f) (e p) := by
  rw [interp, interp, ← e.map_dom]
  refine e.map_lam fun i _ => ?_
  rw [e.map_cases, e.map_app f, e.map_app p, ← e.map_app p, ← e.map_omega, e.mem_iff]

theorem map_sentences (A : W) : e (sentences A) = sentences (e A) := by
  rw [sentences, sentences, e.map_prod, e.map_Vs_omega, e.map_FinSeq, e.map_union, e.map_omega]

theorem isIncr_iff : IsIncr (e f) (e N) (e I) ↔ IsIncr f N I := by
  unfold IsIncr
  refine and_congr e.isFunc_iff ⟨fun h i j hj hi => ?_, fun h i j hj hi => ?_⟩
  · have := h (e i) (e j) (e.mem_iff.2 hj) (e.mem_iff.2 hi)
    rwa [← e.map_app, ← e.map_app, e.mem_iff] at this
  · obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    rw [← e.map_app, ← e.map_app, e.mem_iff]
    exact h i j hj' hi'

/-- The finite increasing sequences of elements of a set of the smaller model belong to it. -/
theorem forall_isIncr {P : U → U → Prop} :
    (∀ N f, N ∈ (omega : U) → IsIncr f N (e I) → P N f) ↔
      ∀ N f, N ∈ (omega : W) → IsIncr f N I → P (e N) (e f) := by
  refine ⟨fun h N f hN hf => h _ _ (e.map_omega ▸ e.mem_iff.2 hN) (e.isIncr_iff.2 hf),
    fun h N f hN hf => ?_⟩
  rw [← e.map_omega] at hN
  obtain ⟨N, hN', rfl⟩ := e.mem_map.1 hN
  have h1 : f ∈ FinSeq (e I) := mem_FinSeq.2 ⟨_, e.map_omega ▸ hN, hf.1⟩
  rw [← e.map_FinSeq] at h1
  obtain ⟨f, -, rfl⟩ := e.mem_map.1 h1
  exact h N f hN' (e.isIncr_iff.1 hf)

theorem exists_isIncr {P : U → U → Prop} :
    (∃ N f, N ∈ (omega : U) ∧ IsIncr f N (e I) ∧ P N f) ↔
      ∃ N f, N ∈ (omega : W) ∧ IsIncr f N I ∧ P (e N) (e f) := by
  have h := e.forall_isIncr (I := I) (P := fun N f => ¬ P N f)
  constructor
  · rintro ⟨N, f, h1, h2, h3⟩
    by_contra h'
    push Not at h'
    exact h.2 h' N f h1 h2 h3
  · rintro ⟨N, f, h1, h2, h3⟩
    exact ⟨_, _, e.map_omega ▸ e.mem_iff.2 h1, e.isIncr_iff.2 h2, h3⟩

theorem interp_mem_Sat_iff {M c : W} :
    interp (e f) (e p) ∈ Sat (e M) (e c) ↔ interp f p ∈ Sat M c := by
  rw [← e.map_interp, ← e.map_Sat, e.mem_iff]

/-- Definability by a formula with constants is absolute. -/
theorem exists_interp_iff {M x : W} :
    (∃ N f c p, N ∈ (omega : U) ∧ IsIncr f N (e I) ∧ c ∈ Vs (omega : U) ∧ p ∈ FinSeq (e A ∪ N) ∧
      ∀ z, z ∈ e M → (snoc (interp f p) z ∈ Sat (e M) c ↔ z = e x)) ↔
    ∃ N f c p, N ∈ (omega : W) ∧ IsIncr f N I ∧ c ∈ Vs (omega : W) ∧ p ∈ FinSeq (A ∪ N) ∧
      ∀ z, z ∈ M → (snoc (interp f p) z ∈ Sat M c ↔ z = x) := by
  have h : ∀ {N f : U}, (∃ c p, N ∈ (omega : U) ∧ IsIncr f N (e I) ∧ c ∈ Vs (omega : U) ∧
      p ∈ FinSeq (e A ∪ N) ∧ ∀ z, z ∈ e M → (snoc (interp f p) z ∈ Sat (e M) c ↔ z = e x)) ↔
      N ∈ (omega : U) ∧ IsIncr f N (e I) ∧ ∃ c, c ∈ Vs (omega : U) ∧ ∃ p, p ∈ FinSeq (e A ∪ N) ∧
        ∀ z, z ∈ e M → (snoc (interp f p) z ∈ Sat (e M) c ↔ z = e x) := by
    intro N f
    exact ⟨fun ⟨c, p, h1, h2, h3, h4, h5⟩ => ⟨h1, h2, c, h3, p, h4, h5⟩,
      fun ⟨h1, h2, c, h3, p, h4, h5⟩ => ⟨c, p, h1, h2, h3, h4, h5⟩⟩
  simp only [h]
  rw [e.exists_isIncr]
  refine exists_congr fun N => exists_congr fun f => ?_
  rw [← e.map_Vs_omega, e.exists_mem, ← e.map_union, ← e.map_FinSeq]
  constructor
  · rintro ⟨h1, h2, c, h3, p, h4, h5⟩
    obtain ⟨p, h4', rfl⟩ := e.mem_map.1 h4
    refine ⟨c, p, h1, h2, h3, h4', fun z hz => ?_⟩
    rw [← e.eq_iff (x := z), ← h5 _ (e.mem_iff.2 hz), ← e.map_interp, ← e.map_snoc, ← e.map_Sat,
      e.mem_iff]
  · rintro ⟨c, p, h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, c, h3, e p, e.mem_iff.2 h4, e.forall_mem.2 fun z hz => ?_⟩
    rw [e.eq_iff (x := z), ← h5 _ hz, ← e.map_interp, ← e.map_snoc, ← e.map_Sat, e.mem_iff]

/-- **The models `Γ(B, α)` are absolute between transitive models of ZF.** -/
theorem isEM_iff : IsEM (e A) (e B) (e β) (e I) ↔ IsEM A B β I := by
  rw [Larson2012.isEM_iff, Larson2012.isEM_iff, ← e.map_Lv]
  refine and_congr e.isOrd_iff (and_congr e.isZFs_iff (and_congr e.subset_iff (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_)))))
  · rw [← e.map_ot, e.isLim_iff, e.forall_mem]
    refine imp_congr_right fun _ => forall_congr' fun ξ => imp_congr_right fun _ => ?_
    rw [e.exists_mem]
    simp only [e.mem_iff]
  · have h : ∀ {N f : U}, (∀ c p, N ∈ (omega : U) → IsIncr f N (e I) → c ∈ Vs (omega : U) →
        p ∈ FinSeq (e A ∪ N) → (opair c p ∈ e B ↔ interp f p ∈ Sat (e (Lv A β)) c)) ↔
        (N ∈ (omega : U) → IsIncr f N (e I) → ∀ c, c ∈ Vs (omega : U) → ∀ p, p ∈ FinSeq (e A ∪ N) →
          (opair c p ∈ e B ↔ interp f p ∈ Sat (e (Lv A β)) c)) := by
      intro N f
      exact ⟨fun h h1 h2 c h3 p h4 => h c p h1 h2 h3 h4, fun h c p h1 h2 h3 h4 => h h1 h2 c h3 p h4⟩
    simp only [h]
    rw [e.forall_isIncr]
    refine forall_congr' fun N => forall_congr' fun f => ?_
    rw [← e.map_Vs_omega, e.forall_mem, ← e.map_union, ← e.map_FinSeq]
    have h1 : ∀ c p, (opair (e c) (e p) ∈ e B ↔
        interp (e f) (e p) ∈ Sat (e (Lv A β)) (e c)) ↔
          (opair c p ∈ B ↔ interp f p ∈ Sat (Lv A β) c) := fun c p => by
      rw [← e.map_opair, e.mem_iff, e.interp_mem_Sat_iff]
    exact ⟨fun h c p h2 h3 h4 h5 => (h1 c p).1 (h h2 h3 c h4 _ (e.mem_iff.2 h5)),
      fun h h2 h3 c h4 => e.forall_mem.2 fun p h5 => (h1 c p).2 (h c p h2 h3 h4 h5)⟩
  · rw [e.forall_mem]
    exact forall_congr' fun x => imp_congr_right fun _ => e.exists_interp_iff
  · rw [e.forall_mem]
    refine forall_congr' fun ι => imp_congr_right fun _ => ?_
    rw [← e.map_inter, ← e.map_ot, e.isLim_iff, e.forall_mem]
    exact imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      e.exists_interp_iff

end SetModel.EndEmb

end
