module

public import Larson2012.Clubs
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.SetTheory.SeqHull
public import Larson2012.Basic.SetTheory.SkolemFunctions

/-!
# Clubs and stationary sets (Section 1, 1.1 to 1.5)

The paper refers to the first set of notes for the proofs of 1.2 and 1.3. For the upward parts of
Lemma 1.3, a function `f` on the finite sequences of elements of `Y` is replaced by a function on
the finite sequences of elements of `X ⊆ Y` whose closed sets are the traces on `X` of sets that are
closed under `f` (`exists_closedSeq_lift`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {X Y a b c κ : V}

/-- **After Definition 1.1** (`rem:club-union`). If `c` is club in `P(X)`, then `⋃ c = X`. -/
theorem club_sUnion (h : IsClubIn (power X) X c) : sUnion c = X := by
  obtain ⟨f, hf, h⟩ := h
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 ((h A).1 hA).1 z hz
  · exact mem_sUnion.2 ⟨X, (h X).2 ⟨mem_power.2 (Subset.refl X), closedSeq_self hf⟩, hz⟩

/-- **After Definition 1.1** (`rem:stat-union`). If `a` is stationary in `P(X)`, then `⋃ a = X`. -/
theorem stat_sUnion (h : IsStatIn (power X) X a) : sUnion a = X := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨A, hA, hz⟩ := mem_sUnion.1 hz
    exact mem_power.1 (h.2.1 A hA) z hz
  · obtain ⟨A, hA, -, hcl⟩ := (isStatIn_iff.1 h).2.2 (lam (FinSeq X) fun _ => z)
      ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hz)
    have h1 := app_empty_mem hcl
    rw [app_lam (empty_mem_FinSeq X)] at h1
    exact mem_sUnion.2 ⟨A, hA, h1⟩

/-- **Remark 1.2** (`rem:1.2`). For any first order structure on a nonempty set `X`, in a countable
language, Skolem functions induce a club of elementary substructures. The Skolem functions choose
counterexamples to universal formulas, and the criterion of Tarski and Vaught applies. -/
theorem remark1_2 (hX : X ≠ ∅) {R : V} (hR : R ⊆ prod omega (FinSeq X)) :
    ∃ c, IsClubIn (power X) X c ∧ ∀ A, A ∈ c → IsElemSubR A X R := by
  obtain ⟨F, hF, h1⟩ := exists_skolem hX (S := SatR X R) (by prove_def)
  obtain ⟨g, hg, h2⟩ := exists_closedSeq_all (F := app F) (by prove_def) hF
  refine ⟨_, isClubIn_clubOf hg, fun A hA => ?_⟩
  obtain ⟨hA, hcl⟩ := mem_clubOf.1 hA
  have hA := mem_power.1 hA
  exact ⟨hA, nonempty_iff.2 ⟨_, app_empty_mem hcl⟩,
    mem_SatR_iff_of_witness hA (h1 A hA (h2 A hA hcl))⟩

/-- **Remark 1.2** (`rem:1.2`) for the structure `(M, ∈)`: the sets that are closed under some
function are elementary submodels. -/
theorem remark1_2_mem {M : V} (hM : M ≠ ∅) :
    ∃ f, IsFunc f (FinSeq M) M ∧ ∀ A, A ⊆ M → ClosedSeq f A → IsElemSub A M := by
  obtain ⟨F, hF, h1⟩ := exists_skolem hM (S := Sat M) (by prove_def)
  obtain ⟨g, hg, h2⟩ := exists_closedSeq_all (F := app F) (by prove_def) hF
  exact ⟨g, hg, fun A hA hcl => ⟨hA, nonempty_iff.2 ⟨_, app_empty_mem hcl⟩,
    mem_Sat_iff_of_witness hA (h1 A hA (h2 A hA hcl))⟩⟩

/-! ### Functions with given closure properties -/

private theorem isFunc_empty_empty (X : V) : IsFunc ∅ ∅ X :=
  ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩

private theorem eq_empty_of_isFunc_empty {f X : V} (h : IsFunc f ∅ X) : f = ∅ :=
  h.ext (isFunc_empty_empty X) fun z hz => (notMem_empty z hz).elim

/-- Every set that is closed under a constant function contains its value. -/
theorem exists_closedSeq_const {x : V} (hx : x ∈ X) :
    ∃ f, IsFunc f (FinSeq X) X ∧ ∀ A, ClosedSeq f A → x ∈ A := by
  refine ⟨lam (FinSeq X) fun _ => x, (isFn_lam _).isFunc fun s hs => by rwa [app_lam hs],
    fun A hcl => ?_⟩
  have h := app_empty_mem hcl
  rwa [app_lam (empty_mem_FinSeq X)] at h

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

/-! ### The projection lemma -/

private theorem ne_empty_of_subset (hX : X ≠ ∅) (h : X ⊆ Y) : Y ≠ ∅ :=
  let ⟨x, hx⟩ := nonempty_iff.1 hX; nonempty_iff.2 ⟨x, h x hx⟩

/-- **The argument of the upward parts of Lemma 1.3** (`lem:1.3.4`): closed sets with a given trace.
For `X ⊆ Y` and `f : Y^{<ω} → Y` there is `g : X^{<ω} → X` such that every `A ⊆ X` that is closed
under `g` is the trace on `X` of a set `B ⊆ Y` that is closed under `f`. The set `B` is the image of
`A^{<ω}` under countably many functions, so that it injects into every infinite ordinal into which
`A` injects. -/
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

/-- **Lemma 1.3(1)** (`lem:1.3.1`), the projection lemma for stationary sets, downward. A function
on the finite sequences of elements of `X` is extended to those of `Y`. -/
theorem lemma1_3_1 (hX : X ≠ ∅) (hXY : X ⊆ Y) (ha : IsStatIn (power Y) Y a) :
    IsStatIn (power X) X (repl a fun B => B ∩ X) := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_iff.1 hX
  refine isStatIn_iff.2 ⟨hX, fun A hA => ?_, fun f hf => ?_⟩
  · obtain ⟨B, -, rfl⟩ := (mem_repl).1 hA
    exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  · -- an extension of `f` to the finite sequences of elements of `Y`
    obtain ⟨B, hB, -, hcl⟩ := (isStatIn_iff.1 ha).2.2
      (lam (FinSeq Y) fun s => if s ∈ FinSeq X then app f s else x₀)
      ((isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]
        split_ifs with h
        exacts [hXY _ (hf.app_mem h), hXY _ hx₀])
    refine ⟨B ∩ X, (mem_repl).2 ⟨B, hB, rfl⟩,
      mem_power.2 fun z hz => (mem_inter.1 hz).2, fun s hs => ?_⟩
    have h1 : s ∈ FinSeq X := FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs
    have h2 := hcl s (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    rw [app_lam (FinSeq_subset hXY s h1), ite_eq_left h1] at h2
    exact mem_inter.2 ⟨h2, hf.app_mem h1⟩

/-- **Lemma 1.3(2)** (`lem:1.3.2`), the projection lemma for stationary sets, upward. -/
theorem lemma1_3_2 (hXY : X ⊆ Y) (ha : IsStatIn (power X) X a) :
    IsStatIn (power Y) Y (sep (power Y) fun B => B ∩ X ∈ a) := by
  obtain ⟨hX, -, ha⟩ := isStatIn_iff.1 ha
  refine isStatIn_iff.2 ⟨ne_empty_of_subset hX hXY, fun B hB => ((mem_sep).1 hB).1, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_lift hX hXY hf
  obtain ⟨A, hA, hAX, hcl⟩ := ha g hg
  obtain ⟨B, hB, h2, -, h3, -⟩ := h1 A (mem_power.1 hAX) hcl
  exact ⟨B, (mem_sep).2 ⟨mem_power.2 hB, h3 ▸ hA⟩, mem_power.2 hB, h2⟩

/-- **Lemma 1.3(3)** (`lem:1.3.3`), upward for `[X]^κ`. The cardinal `κ` is infinite: for `κ = 1`,
`X = {0}` and `Y = {0, 1}` the set `a = {X}` is stationary in `[X]^1`, and `{X}` is not stationary
in `[Y]^1`, since `Y` is the only nonempty set closed under the exchange of `0` and `1`
(`lemma1_3_3_false_of_finite`). -/
theorem lemma1_3_3 (hκ : IsCard κ) (hω : omega ⊆ κ) (hκX : κ ≼ᶜ X) (hXY : X ⊆ Y)
    (ha : IsStatIn (pkEq X κ) X a) :
    IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) := by
  obtain ⟨hX, -, ha⟩ := isStatIn_iff.1 ha
  refine isStatIn_iff.2 ⟨ne_empty_of_subset hX hXY,
    fun B hB => mem_power.2 (mem_pkEq.1 ((mem_sep).1 hB).1).1, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_lift hX hXY hf
  obtain ⟨A, hA, hAX, hcl⟩ := ha g hg
  obtain ⟨hAX, h2, h3⟩ := mem_pkEq.1 hAX
  obtain ⟨B, hB, h4, h5, h6, h7⟩ := h1 A hAX hcl
  have h8 : B ∈ pkEq Y κ := mem_pkEq.2 ⟨hB, h7 κ hκ.1 hω h2, h3.trans (leC_of_subset h5)⟩
  exact ⟨B, (mem_sep).2 ⟨h8, h6 ▸ hA⟩, h8, h4⟩

/-- **Lemma 1.3(3)** (`lem:1.3.3`) is false for finite cardinals. -/
theorem lemma1_3_3_false_of_finite : ∃ κ X Y a : V, IsCard κ ∧ κ ≼ᶜ X ∧ X ⊆ Y ∧
    IsStatIn (pkEq X κ) X a ∧ ¬ IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) := by
  classical
  have h01 : (∅ : V) ∈ (succ ∅ : V) := by simp
  have h1 : IsCard (succ ∅ : V) := by
    refine ⟨isOrd_empty.succ, fun α hα ⟨f, hf, _⟩ => ?_⟩
    have h2 := hf.app_mem h01
    rcases mem_succ.1 hα with hα | rfl
    exacts [notMem_empty _ hα, notMem_empty _ h2]
  refine ⟨succ (∅ : V), succ ∅, succ (succ ∅), upair (succ ∅) (succ ∅), h1, .refl _,
    fun z hz => mem_succ.2 (.inl hz), isStatIn_iff.2 ⟨succ_ne_empty _, fun A hA => ?_,
      fun f hf => ⟨succ ∅, by simp, mem_pkEq.2 ⟨Subset.refl _, .refl _, .refl _⟩,
        closedSeq_self hf⟩⟩, fun h => ?_⟩
  · rw [mem_upair, or_self] at hA
    exact hA ▸ mem_power.2 (Subset.refl _)
  · -- the exchange of `0` and `1`
    obtain ⟨B, -, hB, hcl⟩ := (isStatIn_iff.1 h).2.2 (lam (FinSeq (succ (succ ∅))) fun s =>
      if app s ∅ = ∅ then succ ∅ else ∅) ((isFn_lam _).isFunc fun s hs => by
        rw [app_lam hs]; split_ifs <;> simp)
    obtain ⟨hB, ⟨g, hg, hinj⟩, -⟩ := mem_pkEq.1 hB
    have h8 : app (∅ : V) ∅ = ∅ := eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_sUnion.1 hz
      exact notMem_empty _ ((mem_sep).1 hy).2
    have h2 : succ ∅ ∈ B := by
      have h3 := app_empty_mem hcl
      rwa [app_lam (empty_mem_FinSeq _), ite_eq_left h8] at h3
    have h3 := snoc_mem_FinSeq (empty_mem_FinSeq B) h2
    have h4 : ∅ ∈ B := by
      have h5 := hcl _ h3
      have h6 : app (snoc ∅ (succ ∅)) ∅ = (succ ∅ : V) :=
        app_snoc_last (isFunc_empty_empty B) h2
      rwa [app_lam (FinSeq_subset hB _ h3), h6, ite_eq_right (succ_ne_empty _)] at h5
    have h7 : ∀ x, x ∈ B → app g x = ∅ := fun x hx => by
      have h8 := hg.app_mem hx
      rcases mem_succ.1 h8 with h8 | h8
      exacts [(notMem_empty _ h8).elim, h8]
    exact succ_ne_empty _ (hinj _ _ h2 h4 ((h7 _ h2).trans (h7 _ h4).symm))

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

/-- **Lemma 1.3(4)** (`lem:1.3.4`), upward for `[X]^{<κ}`. The paper prints the conclusion as
"stationary in `[Y]^κ`"; it is about `[Y]^{<κ}`. -/
theorem lemma1_3_4 (hκ : IsCard κ) (hκX : κ ≼ᶜ X) (hXY : X ⊆ Y) (ha : IsStatIn (Pk κ X) X a) :
    IsStatIn (Pk κ Y) Y (sep (Pk κ Y) fun B => B ∩ X ∈ a) := by
  obtain ⟨hX, -, ha⟩ := isStatIn_iff.1 ha
  -- there is no stationary subset of `[X]^{<κ}` for `κ ≤ ω`
  have hω : omega ∈ κ := (isOrd_omega.mem_or_subset hκ.1).resolve_right fun h => by
    obtain ⟨f, hf, h1⟩ := exists_not_closedSeq_of_sizeLt hX hκ h hκX
    obtain ⟨A, -, hA, hcl⟩ := ha f hf
    exact h1 A (mem_Pk.1 hA).1 hcl (mem_Pk.1 hA).2
  refine isStatIn_iff.2 ⟨ne_empty_of_subset hX hXY,
    fun B hB => mem_power.2 (mem_Pk.1 ((mem_sep).1 hB).1).1, fun f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_closedSeq_lift hX hXY hf
  obtain ⟨A, hA, hAX, hcl⟩ := ha g hg
  obtain ⟨hAX, α, hα, h2⟩ := mem_Pk.1 hAX
  obtain ⟨B, hB, h4, -, h6, h7⟩ := h1 A hAX hcl
  have h3 := hκ.1.union_mem hα hω
  have h9 : A ≼ᶜ α ∪ omega := h2.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))
  have h8 : B ∈ Pk κ Y :=
    mem_Pk.2 ⟨hB, _, h3, h7 _ (hκ.1.mem h3) (fun z hz => mem_union.2 (.inr hz)) h9⟩
  exact ⟨B, (mem_sep).2 ⟨h8, h6 ▸ hA⟩, h8, h4⟩

/-- **Lemma 1.4** (`lem:1.4`), normality for stationary sets: a function `f` on a stationary set `a`
with `f(X) ∈ X` for all `X ∈ a` is constant on a stationary set. -/
theorem lemma1_4 {f : V} (ha : Stat a) (hf : IsFn f a) (h : ∀ A, A ∈ a → app f A ∈ A) :
    ∃ z, z ∈ sUnion a ∧ IsStatIn (power (sUnion a)) (sUnion a) (sep a fun A => app f A = z) := by
  classical
  obtain ⟨h0, ha⟩ := stat_iff.1 ha
  obtain ⟨z₀, hz₀⟩ := nonempty_iff.1 h0
  by_contra hcon
  push Not at hcon
  -- the functions `g z`, and the function `h` with `h(z, y) = g z (y)`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun z g => IsFunc g (FinSeq (sUnion a)) (sUnion a) ∧
      ∀ A, A ∈ a → app f A = z → ¬ ClosedSeq g A) (sUnion a) fun z hz => by
    have h1 := hcon z hz
    rw [isStatIn_iff] at h1
    push Not at h1
    obtain ⟨g, hg, h1⟩ := h1 h0 fun A hA => mem_power.2 (subset_sUnion ((mem_sep).1 hA).1)
    exact ⟨g, hg, fun A hA hAz => h1 A ((mem_sep).2 ⟨hA, hAz⟩) (mem_power.2 (subset_sUnion hA))⟩
  obtain ⟨A, hA, hcl⟩ := ha (lam (FinSeq (sUnion a)) fun t => if t = ∅ then z₀ else
    app (app g (app t (sUnion (dom t)))) (rst t (sUnion (dom t))))
    ((isFn_lam _).isFunc fun t ht => by
      rw [app_lam ht]
      split_ifs with h1
      · exact hz₀
      · obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
        rcases omega_cases hk with rfl | ⟨m, hm, rfl⟩
        · exact (h1 (eq_empty_of_isFunc_empty ht)).elim
        · have hm' : m ∈ succ m := by simp
          rw [ht.dom_eq, sUnion_succ (isOrd_of_mem_omega hm).1]
          exact (hg _ (ht.app_mem hm')).1.app_mem
            (mem_FinSeq.2 ⟨m, hm, ht.rst fun z hz => mem_succ.2 (.inl hz)⟩))
  -- a contradiction for `z = f(A)`
  have hAU := subset_sUnion hA
  refine (hg _ (hAU _ (h A hA))).2 A hA rfl fun s hs => ?_
  have h2 := snoc_mem_FinSeq hs (h A hA)
  have h3 := hcl _ h2
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have h4 := isFunc_snoc hs (h A hA)
  have h5 : snoc s (app f A) ≠ ∅ :=
    nonempty_iff.2 ⟨_, (opair_mem_snoc hs).2 (.inr ⟨rfl, rfl⟩)⟩
  rwa [app_lam (FinSeq_subset hAU _ h2), ite_eq_right h5, h4.dom_eq,
    sUnion_succ (isOrd_of_mem_omega hk).1, app_snoc_last hs (h A hA), hs.rst_snoc (h A hA)] at h3

/-- The set of the `X ⊆ ⋃ a ∪ ⋃ b` with `X ∩ ⋃ a ∈ a` and `X ∩ ⋃ b ∈ b`. -/
noncomputable def meet (a b : V) : V :=
  sep (power (sUnion a ∪ sUnion b)) fun X => X ∩ sUnion a ∈ a ∧ X ∩ sUnion b ∈ b

/-- **Definition 1.5** (`def:1.5`). The relation `a ≤ b` is a partial order on the stationary sets:
it is reflexive, transitive, and antisymmetric. -/
theorem definition1_5_order : (∀ a : V, Pr a a) ∧ (∀ a b c : V, Pr a b → Pr b c → Pr a c) ∧
    ∀ a b : V, Pr a b → Pr b a → a = b := by
  have key : ∀ {a b : V}, Pr a b → Pr b a → a ⊆ b := fun {a b} h1 h2 x hx => by
    have h3 := h1.2 x hx
    rwa [inter_eq_left_of (Subset.trans (subset_sUnion hx) h2.1)] at h3
  refine ⟨fun a => ⟨Subset.refl _, fun x hx => ?_⟩, fun a b c h1 h2 => ?_,
    fun a b h1 h2 => Subset.antisymm (key h1 h2) (key h2 h1)⟩
  · rwa [inter_eq_left_of (subset_sUnion hx)]
  · refine ⟨Subset.trans h2.1 h1.1, fun x hx => ?_⟩
    rw [← inter_inter_of h2.1]
    exact h2.2 _ (h1.2 x hx)

/-- **After Definition 1.5** (`rem:1.5-glb`). Compatible stationary sets `a` and `b` have the
greatest lower bound `meet a b`. -/
theorem definition1_5_glb (ha : Stat a) (hb : Stat b) (h : ∃ c, Stat c ∧ Pr c a ∧ Pr c b) :
    Stat (meet a b) ∧ Pr (meet a b) a ∧ Pr (meet a b) b ∧
      ∀ c, Stat c → Pr c a → Pr c b → Pr c (meet a b) := by
  have hmem : ∀ {x}, x ∈ meet a b ↔ x ⊆ sUnion a ∪ sUnion b ∧ x ∩ sUnion a ∈ a ∧
      x ∩ sUnion b ∈ b := fun {x} => by rw [meet, mem_sep, mem_power]
  have hUa : sUnion a ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inl hz)
  have hUb : sUnion b ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inr hz)
  have hsub : ∀ {c}, Pr c a → Pr c b → sUnion a ∪ sUnion b ⊆ sUnion c := fun h1 h2 z hz =>
    (mem_union.1 hz).elim (h1.1 z) (h2.1 z)
  have key : ∀ {c}, Pr c a → Pr c b → ∀ x, x ∈ c → x ∩ (sUnion a ∪ sUnion b) ∈ meet a b :=
    fun h1 h2 x hx => hmem.2 ⟨fun z hz => (mem_inter.1 hz).2, by
      rw [inter_inter_of hUa]; exact h1.2 x hx, by
      rw [inter_inter_of hUb]; exact h2.2 x hx⟩
  obtain ⟨c, hc, h1, h2⟩ := h
  have h3 : IsStatIn (power (sUnion a ∪ sUnion b)) (sUnion a ∪ sUnion b) (meet a b) := by
    have h4 := isStatIn_iff.1
      (lemma1_3_1 (ne_empty_of_subset (stat_iff.1 ha).1 hUa) (hsub h1 h2) hc)
    refine isStatIn_iff.2 ⟨h4.1, fun x hx => mem_power.2 (hmem.1 hx).1, fun f hf => ?_⟩
    obtain ⟨A, hA, h5⟩ := h4.2.2 f hf
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hA
    exact ⟨_, key h1 h2 x hx, h5⟩
  have hU := stat_sUnion h3
  refine ⟨by rw [Stat, hU]; exact h3, ⟨hU ▸ hUa, fun x hx => (hmem.1 hx).2.1⟩,
    ⟨hU ▸ hUb, fun x hx => (hmem.1 hx).2.2⟩, fun c _ h1 h2 => ⟨hU ▸ hsub h1 h2, fun x hx => ?_⟩⟩
  rw [hU]; exact key h1 h2 x hx

end Larson2012
