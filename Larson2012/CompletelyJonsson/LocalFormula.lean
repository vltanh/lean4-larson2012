module

public import Larson2012.CompletelyJonsson.ElementaryTraces
public import SetModel.SetTheory.SetModels

/-!
# Complete Jónssonness is computed in `V_{κ+1}`

-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### Formulas whose quantifiers are restricted to a set -/

/-- One formula `φ`, the same for all structures, defines the relation `P` in each set `M`: the
relation `P M c` holds if and only if `φ` is true of `c` when its quantifiers are restricted
to `M`. -/
def IsRel {n : ℕ} (P : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, ∀ (V : Type u) [L.Structure V] (M : V) (c : Fin n → V),
    RIn M φ c ↔ P V M c

namespace IsRel

variable {n : ℕ} {P Q : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → Prop}

theorem imp : IsRel P → IsRel Q → IsRel fun V _ M c => P V M c → Q V M c :=
  fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨φ.imp ψ, fun V _ M c => imp_congr (hφ V M c) (hψ V M c)⟩

theorem false : IsRel.{u} fun (V : Type u) [L.Structure V] (_ : V) (_ : Fin n → V) => False :=
  ⟨.falsum, fun _ _ _ _ => Iff.rfl⟩

theorem congr (h : IsRel P) (h' : ∀ (V : Type u) [L.Structure V] (M : V) (c : Fin n → V),
    P V M c ↔ Q V M c) : IsRel Q :=
  let ⟨φ, hφ⟩ := h; ⟨φ, fun V _ M c => (hφ V M c).trans (h' V M c)⟩

theorem not (h : IsRel P) : IsRel fun V _ M c => ¬ P V M c := h.imp false

theorem and (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => P V M c ∧ Q V M c :=
  (hP.imp hQ.not).not.congr fun V _ M c => by tauto

theorem or (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => P V M c ∨ Q V M c :=
  (hP.not.imp hQ).congr fun V _ M c => by tauto

theorem iff (hP : IsRel P) (hQ : IsRel Q) : IsRel fun V _ M c => (P V M c ↔ Q V M c) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun V _ M c => by tauto

theorem all {R : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → V → Prop}
    (h : IsRel fun V _ M (d : Fin (n + 1) → V) => R V M (Fin.init d) (d (Fin.last n))) :
    IsRel fun V _ M c => ∀ x, x ∈ M → R V M c x :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.all, fun V _ M c => forall_congr' fun x => imp_congr_right fun _ => (hφ V M _).trans (by simp)⟩

theorem ex {R : ∀ (V : Type u) [L.Structure V], V → (Fin n → V) → V → Prop}
    (h : IsRel fun V _ M (d : Fin (n + 1) → V) => R V M (Fin.init d) (d (Fin.last n))) :
    IsRel fun V _ M c => ∃ x, x ∈ M ∧ R V M c x :=
  (all (R := fun V _ M c x => ¬ R V M c x) h.not).not.congr fun V _ M c => by push Not; rfl

theorem mem (i j : Fin n) : IsRel fun V _ _ (c : Fin n → V) => c i ∈ c j :=
  ⟨memF (.var (.inr i)) (.var (.inr j)), fun _ _ _ _ => Iff.rfl⟩

theorem eq (i j : Fin n) : IsRel fun V _ _ (c : Fin n → V) => c i = c j :=
  ⟨.equal (.var (.inr i)) (.var (.inr j)), fun _ _ _ _ => Iff.rfl⟩

end IsRel

/-- Proves that a relation is defined by one formula with quantifiers restricted to a set. -/
macro "prove_rel" : tactic => `(tactic| repeat' first
  | exact IsRel.mem _ _ | exact IsRel.eq _ _ | exact IsRel.false
  | refine IsRel.all ?_ | refine IsRel.ex ?_ | refine IsRel.and ?_ ?_ | refine IsRel.or ?_ ?_
  | refine IsRel.iff ?_ ?_ | refine IsRel.imp ?_ ?_ | refine IsRel.not ?_)

/-! ### The relational form of complete Jónssonness -/

section Defs

variable {V : Type u} [L.Structure V] (M : V)

/-- In a transitive set `M`: the element `p` is the ordered pair `(x, y)`. -/
def RPair (p x y : V) : Prop := ∃ s, s ∈ M ∧ ∃ d, d ∈ M ∧ (∀ z, z ∈ M → (z ∈ p ↔ z = s ∨ z = d)) ∧
  (∀ z, z ∈ M → (z ∈ s ↔ z = x)) ∧ ∀ z, z ∈ M → (z ∈ d ↔ z = x ∨ z = y)

/-- In a transitive set `M`: the ordered pair `(x, y)` belongs to `r`. -/
def RMem (x y r : V) : Prop := ∃ p, p ∈ M ∧ (p ∈ r ∧ RPair M p x y)

/-- In `M`: the limit ordinal `κ` is a strongly inaccessible cardinal. -/
def RInacc (κ : V) : Prop :=
  ((∃ β, β ∈ M ∧ β ∈ κ) ∧ ∀ β, β ∈ M → β ∈ κ → ∃ γ, γ ∈ M ∧ (γ ∈ κ ∧ β ∈ γ)) ∧
  (∃ ξ, ξ ∈ M ∧ (ξ ∈ κ ∧ (∃ z, z ∈ M ∧ z ∈ ξ) ∧
    ∀ z, z ∈ M → z ∈ ξ → ∃ y, y ∈ M ∧ (y ∈ ξ ∧ z ∈ y))) ∧
  (∀ r, r ∈ M → ∀ α, α ∈ M → α ∈ κ →
    (∀ ξ, ξ ∈ M → ξ ∈ α → ∃ η, η ∈ M ∧ (η ∈ κ ∧ RMem M ξ η r)) →
      ∃ β, β ∈ M ∧ (β ∈ κ ∧ ∀ ξ, ξ ∈ M → ξ ∈ α → ∃ η, η ∈ M ∧ (η ∈ β ∧ RMem M ξ η r))) ∧
  ∀ α, α ∈ M → α ∈ κ → ∃ β, β ∈ M ∧ (β ∈ κ ∧ ∃ r, r ∈ M ∧
    ((∀ x, x ∈ M → (∀ z, z ∈ M → z ∈ x → z ∈ α) → ∃ ξ, ξ ∈ M ∧ (ξ ∈ β ∧ RMem M x ξ r)) ∧
      ∀ x, x ∈ M → ∀ y, y ∈ M → ∀ ξ, ξ ∈ M → RMem M x ξ r → RMem M y ξ r → x = y))

/-- In `M`: the set `v` is `V_κ`, and `w` is the set of the pairs `(β, x)` with `β < κ` and
`x ∈ V_β`. -/
def RRank (κ v w : V) : Prop :=
  (∀ β, β ∈ M → β ∈ κ → ∀ x, x ∈ M → (RMem M β x w ↔
    ∃ γ, γ ∈ M ∧ (γ ∈ β ∧ ∀ y, y ∈ M → y ∈ x → RMem M γ y w))) ∧
  ∀ x, x ∈ M → (x ∈ v ↔ ∃ β, β ∈ M ∧ (β ∈ κ ∧ RMem M β x w))

/-- In `M`: the set `X ⊆ v` is nonempty and closed under pairing and under the relation `u`, and
`X ∩ ⋃ a ∈ a`. -/
def RClosed (v a u X : V) : Prop :=
  (∀ x, x ∈ M → x ∈ X → x ∈ v) ∧ (∃ x, x ∈ M ∧ x ∈ X) ∧
  (∀ x, x ∈ M → x ∈ X → ∃ y, y ∈ M ∧ (y ∈ X ∧ RMem M x y u)) ∧
  (∀ x, x ∈ M → x ∈ X → ∀ y, y ∈ M → y ∈ X → ∃ p, p ∈ M ∧ (p ∈ X ∧ RPair M p x y)) ∧
  ∃ A, A ∈ M ∧ (A ∈ a ∧ ∀ z, z ∈ M → (z ∈ A ↔ z ∈ X ∧ ∃ B, B ∈ M ∧ (B ∈ a ∧ z ∈ B)))

/-- In `M`: the relation `u` is total on `v`. -/
def RTotal (v u : V) : Prop :=
  ∀ x, x ∈ M → x ∈ v → ∃ y, y ∈ M ∧ (y ∈ v ∧ RMem M x y u)

/-- In `M`: the cardinal `κ` is completely Jónsson. -/
def RJonsson (κ : V) : Prop :=
  RInacc M κ ∧ ∃ v, v ∈ M ∧ ∃ w, w ∈ M ∧ (RRank M κ v w ∧ ∀ a, a ∈ M → a ∈ v →
    ((∃ A, A ∈ M ∧ (A ∈ a ∧ ∃ z, z ∈ M ∧ z ∈ A)) ∧
      ∀ u, u ∈ M → RTotal M v u → ∃ X, X ∈ M ∧ RClosed M v a u X) →
    ∀ u, u ∈ M → RTotal M v u → ∃ X, X ∈ M ∧ (RClosed M v a u X ∧
      ∀ β, β ∈ M → β ∈ κ → ∃ η, η ∈ M ∧ (η ∈ κ ∧ β ∈ η ∧ η ∈ X)))

end Defs

theorem isRel_RJonsson : IsRel.{u} fun V _ M (c : Fin 1 → V) => RJonsson M (c 0) := by
  unfold RJonsson RInacc RRank RClosed RTotal RMem RPair
  prove_rel

/-! ### The meaning of the relational form in `V_θ` -/

section Meaning

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {M p x y r : V}

theorem rPair_iff (hM : IsTrans M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    RPair M p x y ↔ p = opair x y := by
  constructor
  · rintro ⟨s, hs, d, hd, h1, h2, h3⟩
    have h4 : s = upair x x := ext fun z => ⟨fun hz => by simpa using (h2 z (hM s hs z hz)).1 hz,
      fun hz => (h2 z (by simp at hz; exact hz ▸ hx)).2 (by simpa using hz)⟩
    have h5 : d = upair x y := ext fun z => ⟨fun hz => by simpa using (h3 z (hM d hd z hz)).1 hz,
      fun hz => (h3 z (by simp at hz; rcases hz with rfl | rfl <;> assumption)).2
        (by simpa using hz)⟩
    rw [opair, ← h4, ← h5]
    exact ext fun z => ⟨fun hz => by simpa using (h1 z (hM p hp z hz)).1 hz,
      fun hz => (h1 z (by simp at hz; rcases hz with rfl | rfl <;> assumption)).2
        (by simpa using hz)⟩
  · rintro rfl
    exact ⟨upair x x, hM _ hp _ (by simp [opair]), upair x y, hM _ hp _ (by simp [opair]),
      fun z _ => by simp [opair], fun z _ => by simp, fun z _ => by simp⟩

theorem rMem_iff (hM : IsTrans M) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    RMem M x y r ↔ opair x y ∈ r :=
  ⟨fun ⟨_, hp, h1, h2⟩ => (rPair_iff hM hp hx hy).1 h2 ▸ h1, fun h =>
    ⟨_, hM r hr _ h, h, (rPair_iff hM (hM r hr _ h) hx hy).2 rfl⟩⟩

variable {κ θ : V}

/-- The subsets of `V_κ` belong to `V_θ`, for `κ < θ`. -/
theorem mem_Vs_of_subset_Vs (hκθ : κ ∈ θ) (hx : x ⊆ Vs κ) : x ∈ Vs θ := mem_Vs'.2 ⟨κ, hκθ, hx⟩

end ZF

variable [IsZFC V] {κ θ : V}

theorem rInacc_iff (hθ : IsOrd θ) (hκ : IsOrd κ) (hκθ : κ ∈ θ) :
    RInacc (Vs θ) κ ↔ IsInacc κ := by
  have hM := isTrans_Vs hθ
  have hκM : κ ∈ Vs θ := mem_Vs_of_subset_Vs hκθ (ord_subset_Vs_self hκ)
  have hκM' : ∀ β, β ∈ κ → β ∈ Vs θ := fun β hβ => hM κ hκM β hβ
  have hlim : ∀ {ξ : V}, IsOrd ξ → (∃ z, z ∈ ξ) → (∀ z, z ∈ ξ → ∃ y, y ∈ ξ ∧ z ∈ y) → IsLim ξ :=
    fun {ξ} hξ h1 h2 => ⟨hξ, h1, fun z hz => by
      obtain ⟨y, hy, hzy⟩ := h2 z hz
      refine (hξ.mem hz).succ.mem_of_subset_of_mem hξ (fun t ht => ?_) hy
      rcases mem_succ.1 ht with ht | rfl
      exacts [(hξ.mem hy).trans ht hzy, hzy]⟩
  have hrel : ∀ {α β r : V}, IsLim κ → α ∈ κ → β ⊆ κ → r ⊆ prod (power α) β → r ∈ Vs θ :=
    fun {α β r} hl hα hβ hr => mem_Vs_of_subset_Vs hκθ fun q hq => by
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hr q hq)
      exact opair_mem_Vs hl (isTrans_mem_Vs hl (mem_power.1 hx) (ord_mem_Vs hl hα))
        (ord_mem_Vs hl (hβ y hy))
  constructor
  · rintro ⟨⟨⟨β₀, -, h0⟩, h1⟩, ⟨ξ, -, hξ, ⟨z, -, hz⟩, h2⟩, h3, h4⟩
    have hl : IsLim κ := hlim hκ ⟨β₀, h0⟩ fun β hβ =>
      let ⟨γ, _, h⟩ := h1 β (hκM' β hβ) hβ; ⟨γ, h⟩
    have hξM := fun z hz => hM ξ (hκM' ξ hξ) z hz
    have hlξ : IsLim ξ := hlim (hκ.mem hξ) ⟨z, hz⟩ fun z hz =>
      let ⟨y, _, h⟩ := h2 z (hξM z hz) hz; ⟨y, h⟩
    refine ⟨⟨hl, fun α hα f hf => ?_⟩,
      isOrd_omega.mem_of_subset_of_mem hκ (omega_subset_of_isLim hlξ) hξ, fun α hα => ?_⟩
    · have hαM := hκM' α hα
      have hfM : f ∈ Vs θ := hrel hl hα (Subset.refl κ) fun q hq => by
        obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf.1 q hq)
        exact opair_mem_prod.2 ⟨mem_power.2 ((hκ.mem hα).1 x hx), hy⟩
      obtain ⟨β, -, hβ, h5⟩ := h3 f hfM α hαM hα fun ξ hξ hξα =>
        ⟨_, hκM' _ (hf.app_mem hξα), hf.app_mem hξα,
          (rMem_iff hM hfM hξ (hκM' _ (hf.app_mem hξα))).2 ((hf.opair_mem_iff hξα).2 rfl)⟩
      refine ⟨β, hβ, fun ξ hξ => ?_⟩
      obtain ⟨η, hη, hηβ, h6⟩ := h5 ξ (hM α hαM ξ hξ) hξ
      exact (hf.opair_mem_iff hξ).1 ((rMem_iff hM hfM (hM α hαM ξ hξ) hη).1 h6) ▸ hηβ
    · have hαM := hκM' α hα
      obtain ⟨β, hβM, hβ, r, hr, h5, h6⟩ := h4 α hαM hα
      have hxM : ∀ x, x ∈ power α → x ∈ Vs θ := fun x hx => mem_Vs_of_subset_Vs hκθ
        (Subset.trans (mem_power.1 hx) (Subset.trans (hκ.1 α hα) (ord_subset_Vs_self hκ)))
      obtain ⟨F, -, hF⟩ := exists_fn (R := fun x ξ => ξ ∈ β ∧ opair x ξ ∈ r) (power α)
        fun x hx => by
          obtain ⟨ξ, hξ, h7, h8⟩ := h5 x (hxM x hx) fun z _ hz => mem_power.1 hx z hz
          exact ⟨ξ, h7, (rMem_iff hM hr (hxM x hx) hξ).1 h8⟩
      refine ⟨β, hβ, leC_of (F := app F) (fun x hx => (hF x hx).1) fun x y hx hy hxy => ?_⟩
      have h7 := hM β hβM _ (hF x hx).1
      exact h6 x (hxM x hx) y (hxM y hy) _ h7 ((rMem_iff hM hr (hxM x hx) h7).2 (hF x hx).2)
        ((rMem_iff hM hr (hxM y hy) h7).2 (hxy ▸ (hF y hy).2))
  · intro hI
    have hl := hI.1.1
    refine ⟨⟨⟨∅, hκM' _ (empty_mem_lim hl), empty_mem_lim hl⟩, fun β _ hβ =>
      ⟨succ β, hκM' _ (hl.2.2 β hβ), hl.2.2 β hβ, by simp⟩⟩, ⟨omega, hκM' _ hI.2.1, hI.2.1,
      ⟨∅, hκM' _ (empty_mem_lim hl), empty_mem_omega⟩, fun z _ hz => ⟨succ z,
        hκM' _ (hκ.trans (succ_mem_omega hz) hI.2.1), succ_mem_omega hz, by simp⟩⟩,
      fun r hr α hαM hα h1 => ?_, fun α hαM hα => ?_⟩
    · obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun ξ η => η ∈ κ ∧ opair ξ η ∈ r) α fun ξ hξ => by
        obtain ⟨η, hη, h2, h3⟩ := h1 ξ (hM α hαM ξ hξ) hξ
        exact ⟨η, h2, (rMem_iff hM hr (hM α hαM ξ hξ) hη).1 h3⟩
      obtain ⟨β, hβ, h2⟩ := hI.1.2 α hα F (hF.isFunc fun ξ hξ => (hF' ξ hξ).1)
      refine ⟨β, hκM' β hβ, hβ, fun ξ hξ hξα => ⟨app F ξ, hκM' _ (hF' ξ hξα).1, h2 ξ hξα, ?_⟩⟩
      exact (rMem_iff hM hr hξ (hκM' _ (hF' ξ hξα).1)).2 (hF' ξ hξα).2
    · obtain ⟨β, hβ, i, hi, hinj⟩ := hI.2.2 α hα
      have hiM : i ∈ Vs θ := hrel hl hα (hκ.1 β hβ) hi.1
      refine ⟨β, hκM' β hβ, hβ, i, hiM, fun x hx hxα => ?_, fun x hx y hy ξ hξ h1 h2 => ?_⟩
      · have hx' : x ∈ power α := mem_power.2 fun z hz => hxα z (hM x hx z hz) hz
        have h1 := hi.app_mem hx'
        have h2 := hκM' _ (hκ.trans h1 hβ)
        exact ⟨_, h2, h1, (rMem_iff hM hiM hx h2).2 ((hi.opair_mem_iff hx').2 rfl)⟩
      · rw [rMem_iff hM hiM hx hξ] at h1
        rw [rMem_iff hM hiM hy hξ] at h2
        have h3 := (opair_mem_prod.1 (hi.1 _ h1)).1
        have h4 := (opair_mem_prod.1 (hi.1 _ h2)).1
        exact hinj x y h3 h4 (((hi.opair_mem_iff h3).1 h1).symm.trans ((hi.opair_mem_iff h4).1 h2))

end Meaning

end Larson2012
