module

public import Larson2012.Basic.StationarySets.Clubs
public import Larson2012.Basic.SetTheory.SeqHull

/-!
# Functions on finite sequences with given closed sets

A set is closed under `f : X^{<ω} → X` if it contains `f(s)` for all finite sequences `s` of its
elements. This module gives functions `f` whose closed sets have a given property.

* `exists_closedSeq_const`, `exists_closedSeq_mem`: they contain a given element.
* `exists_closedSeq_op`, `exists_closedSeq_app`, `exists_seq_of_app`: they are closed under a given
  binary operation, or under a given function of one variable.
* `exists_closedSeq_omega`: they contain `ω`.
* `exists_not_closedSeq_of_sizeLt`: they do not have size less than `κ`, for `κ ≤ ω`.
* `exists_closedSeq_inter`, `exists_extend_seq`: their traces on a smaller set are closed under a
  given function.
* `exists_closedSeq_lift`: they are the traces of sets that are closed under a given function on the
  finite sequences of elements of a larger set.
* `exists_closedSeq_sub`: closed sets of small size inside a closed set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

section

variable {X Y κ : V}

theorem isFunc_empty_empty (X : V) : IsFunc ∅ ∅ X :=
  ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩

theorem eq_empty_of_isFunc_empty {f X : V} (h : IsFunc f ∅ X) : f = ∅ :=
  h.ext (isFunc_empty_empty X) fun z hz => (notMem_empty z hz).elim

theorem ne_empty_of_subset (hX : X ≠ ∅) (h : X ⊆ Y) : Y ≠ ∅ :=
  let ⟨x, hx⟩ := nonempty_iff.1 hX; nonempty_iff.2 ⟨x, h x hx⟩

/-! ### Closure under given elements and operations -/

/-- Every set that is closed under a constant function contains its value. -/
theorem exists_closedSeq_const {x : V} (hx : x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, ClosedSeq f A → x ∈ A := by
  refine ⟨lam (FinSeq X) fun _ => x, (isFn_lam _).isFunc fun s hs => by rwa [app_lam hs],
    fun A hcl => ?_⟩
  have h := app_empty_mem hcl
  rwa [app_lam (empty_mem_FinSeq X)] at h

/-- Some function has only closed sets that contain a given element. -/
theorem exists_closedSeq_mem {X x : V} (hx : x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, ClosedSeq f A → x ∈ A :=
  ⟨lam (FinSeq X) fun _ => x, (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hx,
    fun A hA => by
      have h := app_empty_mem hA
      rwa [app_lam (F := fun _ => x) (empty_mem_FinSeq X)] at h⟩

/-- For a definable binary operation on `X` there is a function `f : X^{<ω} → X` such that all sets
that are closed under `f` are closed under the operation. -/
theorem exists_closedSeq_op (hX : X ≠ ∅) {H : V → V → V}
    (h : ∀ x y, x ∈ X → y ∈ X → H x y ∈ X)
    (hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def) :
    ∃ f, IsFunc f (FinSeq X) X ∧
      ∀ A, A ⊆ X → ClosedSeq f A → ∀ x y, x ∈ A → y ∈ A → H x y ∈ A := by
  classical
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  refine ⟨lam (FinSeq X) fun s =>
      if dom s = succ (succ ∅) then H (app s ∅) (app s (succ ∅)) else x₀,
    (isFn_lam _).isFunc fun s hs => ?_, fun A hA hcl x y hx hy => ?_⟩
  · rw [app_lam hs]
    split_ifs with h1
    · obtain ⟨k, -, hs⟩ := mem_FinSeq.1 hs
      rw [hs.dom_eq] at h1
      subst h1
      exact h _ _ (hs.app_mem (by simp)) (hs.app_mem (by simp))
    · exact hx₀
  · have h1 := isFunc_snoc (isFunc_empty_empty A) hx
    have h2 := isFunc_snoc h1 hy
    have h3 : snoc (snoc ∅ x) y ∈ FinSeq A := snoc_mem_FinSeq
      (snoc_mem_FinSeq (empty_mem_FinSeq A) hx) hy
    have h4 := hcl _ h3
    rwa [app_lam (FinSeq_subset hA _ h3), ite_eq_left h2.dom_eq, app_snoc_last h1 hy,
      app_snoc_of_mem h1 hy (by simp), app_snoc_last (isFunc_empty_empty A) hx] at h4

/-- Some function has only closed sets that contain `ω`. -/
theorem exists_closedSeq_omega (hω : omega ⊆ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq f A → omega ⊆ A := by
  classical
  obtain ⟨f, hf, h1⟩ := exists_closedSeq_const (hω _ empty_mem_omega)
  obtain ⟨g, hg, h2⟩ := exists_closedSeq_op (nonempty_iff.2 ⟨_, hω _ empty_mem_omega⟩)
    (H := fun x _ => if x ∈ (omega : V) then succ x else x) fun x _ hx _ => by
      split_ifs with h
      exacts [hω _ (succ_mem_omega h), hx]
  obtain ⟨k, hk, h3⟩ := exists_closedSeq_and hf hg
  refine ⟨k, hk, fun A hA hcl n hn => ?_⟩
  obtain ⟨h4, h5⟩ := h3 A hA hcl
  refine omega_induction (P := fun n => n ∈ A) (by prove_def) (h1 A h4) (fun n hn ih => ?_) hn
  have h6 := h2 A hA h5 n n ih ih
  rwa [ite_eq_left hn] at h6

/-- For a function `f` with values in `X` there is one on the finite sequences of elements of `X`
whose closed sets are closed under `f`. -/
theorem exists_closedSeq_app {X W f : V} (hX : X ≠ ∅) (hf : IsFunc f W X) :
    ∃ g, IsFunc g (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq g A → ∀ x, x ∈ A → x ∈ W → app f x ∈ A := by
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨g, hg, h⟩ := exists_fn (R := fun s y => y ∈ X ∧ (app s ∅ ∈ W → y = app f (app s ∅)))
    (FinSeq X) fun s _ => by
      by_cases hs : app s ∅ ∈ W
      · exact ⟨_, hf.app_mem hs, fun _ => rfl⟩
      · exact ⟨x₀, hx₀, fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => (h s hs).1, fun A hA hcl x hx hxW => ?_⟩
  have h0 : IsFunc (∅ : V) ∅ A :=
    ⟨fun p hp => (notMem_empty p hp).elim, fun a ha => (notMem_empty a ha).elim⟩
  have h1 : snoc ∅ x ∈ FinSeq A := snoc_mem_FinSeq (empty_mem_FinSeq A) hx
  have h2 : app (snoc ∅ x) ∅ = x := app_snoc_last h0 hx
  have h3 := (h _ (FinSeq_subset hA _ h1)).2 (h2.symm ▸ hxW)
  rw [h2] at h3
  exact h3 ▸ hcl _ h1

/-- For `κ ≤ ω` and `κ ≤ |X|`, some function on the finite sequences of elements of `X` has no
closed set of size less than `κ`: its values are `κ` elements of `X`, listed by the length of the
sequence. -/
theorem exists_not_closedSeq_of_sizeLt (h0 : X ≠ ∅) (hκ : IsCard κ) (hω : κ ⊆ omega)
    (hX : κ ≼ᶜ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq f A → ¬ SizeLt A κ := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 h0
  rcases isOrd_empty.mem_or_subset hκ.1 with h0 | h0
  swap
  · exact ⟨lam (FinSeq X) fun _ => x₀, (isFn_lam _).isFunc fun s hs => by rwa [app_lam hs],
      fun A _ _ ⟨α, hα, _⟩ => notMem_empty α (h0 α hα)⟩
  obtain ⟨i, hi, hinj⟩ := hX
  refine ⟨lam (FinSeq X) fun s => if dom s ∈ κ then app i (dom s) else app i ∅,
    (isFn_lam _).isFunc fun s hs => ?_, fun A hAX hcl hA => ?_⟩
  · rw [app_lam hs]
    split_ifs with h
    exacts [hi.app_mem h, hi.app_mem h0]
  · obtain ⟨α, hα, h1⟩ := hA
    refine hκ.2 α hα (LeC.trans (leC_of (F := app i) (fun n hn => ?_) hinj) h1)
    -- the values at the sequences of length `n` are `i n`
    have h4 : app i ∅ ∈ A := by
      have h5 := app_empty_mem hcl
      rwa [app_lam (empty_mem_FinSeq X), dom_empty, ite_self] at h5
    have h2 : lam n (fun _ => app i ∅) ∈ FinSeq A := mem_FinSeq.2 ⟨n, hω n hn,
      (isFn_lam _).isFunc fun m hm => by rw [app_lam hm]; exact h4⟩
    have h3 := hcl _ h2
    rwa [app_lam (FinSeq_subset hAX _ h2), (isFn_lam _).dom_eq, ite_eq_left hn] at h3

/-! ### Closed subsets and traces of closed sets -/

/-- The closure of a subset `A` of a closed set `X` under a function: it is contained in `X`. -/
theorem exists_closedSeq_sub {f X Y A κ : V} (hf : IsFunc f (FinSeq Y) Y) (hXY : X ⊆ Y)
    (hX : ClosedSeq f X) (hA : A ⊆ X) (hκ : IsOrd κ) (hω : omega ⊆ κ) (h : A ≼ᶜ κ) :
    ∃ B, A ⊆ B ∧ B ⊆ X ∧ ClosedSeq f B ∧ B ≼ᶜ κ := by
  have h1 : FinSeq X ⊆ FinSeq Y := FinSeq_subset hXY
  have h2 : ∀ {s}, s ∈ FinSeq X → app (rst f (FinSeq X)) s = app f s := fun hs =>
    hf.app_rst h1 hs
  obtain ⟨B, h3, h4, h5, h6⟩ := exists_closedSeq (f := rst f (FinSeq X)) (X := X)
    ((hf.rst h1).isFn.isFunc fun s hs => by rw [h2 hs]; exact hX s hs) hA hκ hω h
  exact ⟨B, h3, h4, fun s hs => by
    have := h5 s hs
    rwa [h2 (FinSeq_subset h4 s hs)] at this, h6⟩

/-- For a function on the finite sequences of elements of `X ⊆ Y` there is one on the finite
sequences of elements of `Y` such that the traces on `X` of its closed sets are closed. -/
theorem exists_closedSeq_inter {X Y f : V} (hXY : X ⊆ Y) (hf : IsFunc f (FinSeq X) X) :
    ∃ g, IsFunc g (FinSeq Y) Y ∧ ∀ A, ClosedSeq g A → ClosedSeq f (A ∩ X) := by
  obtain ⟨g, hg, h⟩ := exists_fn (R := fun s y => y ∈ X ∧ (s ∈ FinSeq X → y = app f s)) (FinSeq Y)
    fun s _ => by
      by_cases hs : s ∈ FinSeq X
      · exact ⟨app f s, hf.app_mem hs, fun _ => rfl⟩
      · exact ⟨app f ∅, hf.app_mem (empty_mem_FinSeq X), fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => hXY _ (h s hs).1, fun A hA s hs => ?_⟩
  have h1 : s ∈ FinSeq X := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
  have h2 := h s (FinSeq_subset hXY s h1)
  rw [← h2.2 h1]
  exact mem_inter.2 ⟨hA s (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs), h2.1⟩

/-- Closed sets with a given trace, for the upward projection of stationary sets. For `X ⊆ Y` and
`f : Y^{<ω} → Y` there is `g : X^{<ω} → X` such that every `A ⊆ X` that is closed under `g` is the
trace on `X` of a set `B ⊆ Y` that is closed under `f`. The set `B` is the image of `A^{<ω}` under
countably many functions, so that it injects into every infinite ordinal into which `A` injects. -/
theorem exists_closedSeq_lift {f : V} (hX : X ≠ ∅) (hXY : X ⊆ Y)
    (hf : IsFunc f (FinSeq Y) Y) : ∃ g, IsFunc g (FinSeq X) X ∧ ∀ A, A ⊆ X → ClosedSeq g A →
      ∃ B, B ⊆ Y ∧ ClosedSeq f B ∧ A ⊆ B ∧ B ∩ X = A ∧
        ∀ κ, IsOrd κ → omega ⊆ κ → A ≼ᶜ κ → B ≼ᶜ κ := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  -- an enumeration of the hull of the range of each finite sequence
  obtain ⟨e, -, he⟩ := exists_fn (R := fun s e => ∀ y, y ∈ seqHull f Y (ran s) →
      ∃ k, k ∈ (omega : V) ∧ app e k = y) (FinSeq X) fun s hs => by
    have h1 : ran s ≼ᶜ omega := by
      obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
      refine (leC_of_surj (x := k) (F := app s) fun y hy => ?_).trans
        (leC_of_subset (isOrd_omega.1 k hk))
      obtain ⟨i, hi⟩ := mem_ran.1 hy
      have hik := (opair_mem_prod.1 (hs.1 _ hi)).1
      exact ⟨i, hik, ((hs.opair_mem_iff hik).1 hi).symm⟩
    obtain ⟨e, -, -, h2⟩ := exists_enum_omega ∅ (seqHull_leC hf
      (Subset.trans (ran_subset_of_mem_FinSeq hs) hXY) isOrd_omega (Subset.refl _) h1)
    exact ⟨e, h2⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_all (X := X)
    (F := fun k => lam (FinSeq X) fun s => if app (app e s) k ∈ X then app (app e s) k else x₀)
    (by prove_def) fun k _ => (isFn_lam _).isFunc fun s hs => by
      rw [app_lam hs]
      split_ifs with h
      exacts [h, hx₀]
  refine ⟨g, hg, fun A hA hcl => ?_⟩
  have hAY := Subset.trans hA hXY
  refine ⟨seqHull f Y A, seqHull_subset, closedSeq_seqHull hf, subset_seqHull hAY,
    ext fun z => ?_, fun κ hκ hω h => seqHull_leC hf hAY hκ hω h⟩
  rw [mem_inter]
  refine ⟨fun ⟨hz, hzX⟩ => ?_, fun hz => ⟨subset_seqHull hAY z hz, hA z hz⟩⟩
  obtain ⟨s, hs, hz⟩ := exists_mem_seqHull_ran hf hAY hz
  have hsX := FinSeq_subset hA s hs
  obtain ⟨k, hk, rfl⟩ := he s hsX z hz
  have h2 := h1 A hA hcl k hk s hs
  rwa [app_lam hsX, ite_eq_left hzX] at h2

end

section

variable {f g X Y Z : V}

/-- A function on the finite sequences of elements of `X ⊆ Y` extends to `Y`: the traces on `X` of
the closed sets of the extension are closed. -/
theorem exists_extend_seq (hf : IsFunc f (FinSeq X) X) (hXY : X ⊆ Y) :
    ∃ g, IsFunc g (FinSeq Y) Y ∧ ∀ A, ClosedSeq g A → A ⊆ Y → ClosedSeq f (A ∩ X) := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun s y => y ∈ Y ∧ (s ∈ FinSeq X → y = app f s)) (FinSeq Y)
    fun s _ => by
      by_cases hs : s ∈ FinSeq X
      · exact ⟨app f s, hXY _ (hf.app_mem hs), fun _ => rfl⟩
      · exact ⟨app f ∅, hXY _ (hf.app_mem (empty_mem_FinSeq X)), fun h => (hs h).elim⟩
  refine ⟨g, hg.isFunc fun s hs => (h1 s hs).1, fun A hcl hA s hs => ?_⟩
  have h2 := FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs
  have h3 := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
  have h4 := (h1 s (FinSeq_subset hA s h2)).2 h3
  exact mem_inter.2 ⟨h4 ▸ hcl s h2, hf.app_mem h3⟩

/-- Closure under a function of one variable is closure under a function on finite sequences. -/
theorem exists_seq_of_app (hX : X ≠ ∅) (h : ∀ x, x ∈ Z → x ∈ X → app g x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧
      ∀ A, A ⊆ X → ClosedSeq f A → ∀ x, x ∈ A → x ∈ Z → app g x ∈ A := by
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨f, hf, h1⟩ := exists_fn (R := fun s y => y ∈ X ∧ (app s ∅ ∈ Z → app s ∅ ∈ X →
    y = app g (app s ∅))) (FinSeq X) fun s _ => by
      by_cases hs : app s ∅ ∈ Z ∧ app s ∅ ∈ X
      · exact ⟨_, h _ hs.1 hs.2, fun _ _ => rfl⟩
      · exact ⟨x₀, hx₀, fun h h' => (hs ⟨h, h'⟩).elim⟩
  refine ⟨f, hf.isFunc fun s hs => (h1 s hs).1, fun A hA hcl x hx hxZ => ?_⟩
  have h2 : (∅ : V) ∈ succ (∅ : V) := by simp
  have h3 : lam (succ ∅) (fun _ => x) ∈ FinSeq A := mem_FinSeq.2 ⟨succ ∅,
    succ_mem_omega empty_mem_omega, (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]⟩
  have h4 := (h1 _ (FinSeq_subset hA _ h3)).2
  rw [app_lam h2] at h4
  exact h4 hxZ (hA x hx) ▸ hcl _ h3

/-- If `S` injects into `T`, then some function on `T` has all elements of `S` as values. -/
theorem exists_onto_of_leC {S T : V} (hX : X ≠ ∅) (hS : S ⊆ X) (hST : S ≼ᶜ T) :
    ∃ g, (∀ t, t ∈ T → app g t ∈ X) ∧ ∀ s, s ∈ S → ∃ t, t ∈ T ∧ app g t = s := by
  obtain ⟨i, hi, hinj⟩ := hST
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  obtain ⟨g, -, h1⟩ := exists_fn (R := fun t y => y ∈ X ∧ ∀ s, s ∈ S → app i s = t → y = s) T
    fun t _ => by
      by_cases ht : ∃ s, s ∈ S ∧ app i s = t
      · obtain ⟨s, hs, rfl⟩ := ht
        exact ⟨s, hS s hs, fun s' hs' h' => hinj _ _ hs hs' h'.symm⟩
      · exact ⟨x₀, hx₀, fun s hs h' => (ht ⟨s, hs, h'⟩).elim⟩
  exact ⟨g, fun t ht => (h1 t ht).1, fun s hs =>
    ⟨_, hi.app_mem hs, (h1 _ (hi.app_mem hs)).2 s hs rfl⟩⟩

end

end Larson2012
