module

public import Larson2012.Basic.StationarySets.Clubs
public import Larson2012.Basic.SetTheory.SkolemFunctions
public import Larson2012.Basic.SetTheory.ElementarySubmodelDefs
public import Larson2012.Basic.StationarySets.StationarySets
public import SetModel.SetTheory.LeastLevel

/-!
# Clubs and stationary sets (Section 1, 1.1 to 1.5)

The paper refers to the first set of notes for the proofs of 1.2 and 1.3. For the upward parts of
Lemma 1.3, a function `f` on the finite sequences of elements of `Y` is replaced by a function on
the finite sequences of elements of `X ⊆ Y` whose closed sets are the traces on `X` of sets that are
closed under `f` (`exists_closedSeq_lift`). The proofs of Lemma 1.3(1) to (3) and of Lemma 1.4 are
in `Larson2012.Basic.StationarySets.StationarySets`.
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
theorem stat_sUnion (h : IsStatIn (power X) X a) : sUnion a = X := h.sUnion_eq

/-- **Remark 1.2** (`rem:1.2`). For any first order structure on a nonempty set `X`, in a countable
language, Skolem functions induce a club of elementary substructures. The Skolem functions choose
counterexamples to universal formulas, and the criterion of Tarski and Vaught applies. -/
theorem remark1_2 (hX : X ≠ ∅) {R : V} :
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

/-! ### The projection lemma and normality -/

/-- **Lemma 1.3(1)** (`lem:1.3.1`), the projection lemma for stationary sets, downward. A function
on the finite sequences of elements of `X` is extended to those of `Y`. -/
theorem lemma1_3_1 (hX : X ≠ ∅) (hXY : X ⊆ Y) (ha : IsStatIn (power Y) Y a) :
    IsStatIn (power X) X (repl a fun B => B ∩ X) :=
  ha.proj hX hXY

/-- **Lemma 1.3(2)** (`lem:1.3.2`), the projection lemma for stationary sets, upward. -/
theorem lemma1_3_2 (hXY : X ⊆ Y) (ha : IsStatIn (power X) X a) :
    IsStatIn (power Y) Y (sep (power Y) fun B => B ∩ X ∈ a) :=
  ha.lift hXY

/-- **Lemma 1.3(3)** (`lem:1.3.3`), upward for `[X]^κ`. The cardinal `κ` is infinite: for `κ = 1`,
`X = {0}` and `Y = {0, 1}` the set `a = {X}` is stationary in `[X]^1`, and `{X}` is not stationary
in `[Y]^1`, since `Y` is the only nonempty set closed under the exchange of `0` and `1`
(`lemma1_3_3_false_of_finite`). -/
theorem lemma1_3_3 (hκ : IsCard κ) (hω : omega ⊆ κ) (hXY : X ⊆ Y)
    (ha : IsStatIn (pkEq X κ) X a) :
    IsStatIn (pkEq Y κ) Y (sep (pkEq Y κ) fun B => B ∩ X ∈ a) :=
  ha.lift_pkEq hκ hω hXY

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
theorem lemma1_4 {f : V} (ha : Stat a) (h : ∀ A, A ∈ a → app f A ∈ A) :
    ∃ z, z ∈ sUnion a ∧ IsStatIn (power (sUnion a)) (sUnion a) (sep a fun A => app f A = z) :=
  ha.fodor h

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
theorem definition1_5_glb (ha : Stat a) (h : ∃ c, Stat c ∧ Pr c a ∧ Pr c b) :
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
