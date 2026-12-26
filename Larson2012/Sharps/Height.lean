module

public import Larson2012.Sharps.Defs
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import SetModel.Determinacy.PartitionMeasures
public import SetModel.Suslin.OrdinalDeterminacy

/-!
# The height of `Γ(A^#, κ)` (Section 7)

Let `L_β(A)` with the set `I` of indiscernibles be a model `Γ(B, α)`.

* `exists_isIncr`: a set of ordinals has an increasing sequence of each finite length that its order
  type allows.
* `IsEM.leC`: if `ι ∈ I` has a limit index, then `ι` injects into every infinite ordinal into which
  `A` and the index of `ι` inject, because the ordinals below `ι` are definable from `A` and the
  indiscernibles below `ι`.
* `IsEM.height_eq`, `IsEM.isClub`, `IsEM.card_mem`: for a cardinal `κ > |A|`, the height of
  `Γ(B, κ)` is `κ`, its indiscernibles are closed and unbounded in `κ`, and `κ` is an indiscernible
  of `Γ(B, α)` for `α > κ`.
* `IsEM.theory_eq`: two theories with models `Γ(B, κ)` for `κ = |A|⁺` agree.
* `IsEMTheory.unique`: there is at most one theory `B` with models `Γ(B, α)` for all `α`.

The set `A` is any infinite set that has no natural number as an element, so that a constant for an
element of `A` differs from the constants for the indiscernibles. For the general case `IsEMTheory A
B` states that `B` has the models `Γ(B, α)`, and `IsSharp A B` adds that `A` is the set of the reals
of `L(A)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {A B β I N S T e p ι : V}

/-- `B` is a set of sentences of the language of `A^#`, and for every ordinal `α` there is a
transitive model `Γ(B, α)`. -/
def IsEMTheory (A B : V) : Prop :=
  B ⊆ sentences A ∧ ∀ α, IsOrd α → ∃ β I, IsEM A B β I ∧ ot I = α

theorem isSharp_iff {A B : V} : IsSharp A B ↔ IsRealsOf A ∧ IsEMTheory A B := Iff.rfl

/-! ### Increasing sequences and assignments -/

theorem IsIncr.mono (h : IsIncr e N S) (hST : S ⊆ T) : IsIncr e N T :=
  ⟨h.1.isFn.isFunc fun _ ha => hST _ (h.1.app_mem ha), h.2⟩

/-- The increasing enumeration of an initial segment of a set of ordinals. -/
theorem exists_isIncr (hS : ∀ a, a ∈ S → IsOrd a) (hNO : IsOrd N) (hN : N ⊆ ot S) :
    ∃ e, IsIncr e N S ∧ ∀ i, i ∈ N → col S (app e i) = i := by
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun ξ a => a ∈ S ∧ col S a = ξ) N
    (fun ξ hξ => by
      obtain ⟨a, ha, h1⟩ := mem_ot.1 (hN ξ hξ)
      exact ⟨a, ha, h1.symm⟩)
    fun _ _ a b h1 h2 => col_inj_ot hS h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine ⟨g, ⟨hg.isFunc fun i hi => (h1 i hi).1, fun i j hj hij => ?_⟩, fun i hi => (h1 i hi).2⟩
  have hi : i ∈ N := hNO.1 _ hj _ hij
  rw [← col_mem_col_iff_ot hS (h1 i hi).1, (h1 i hi).2, (h1 j hj).2]
  exact hij

/-- A real is not an ordinal. -/
theorem not_isOrd_of_mem_Rl {x : V} (hx : x ∈ Rl V) : ¬ IsOrd x := fun h => by
  have h0 := (mem_Rl.1 hx).opair_app_mem empty_mem_omega
  have h1 : (∅ : V) ∈ x := by
    rcases (isOrd_empty (V := V)).trichotomy h with h' | h' | h'
    · exact h'
    · rw [← h'] at h0; exact (notMem_empty _ h0).elim
    · exact (notMem_empty _ h').elim
  obtain ⟨a, b, -, -, h2⟩ := mem_prod.1 ((mem_Rl.1 hx).1 _ h1)
  exact notMem_empty (upair a a) (h2 ▸ mem_upair.2 (.inl rfl))

theorem notMem_omega_of_mem_Rl {x : V} (hx : x ∈ Rl V) : x ∉ (omega : V) := fun h =>
  not_isOrd_of_mem_Rl hx (isOrd_of_mem_omega h)

theorem IsRealsOf.notMem_omega (hA : IsRealsOf A) : ∀ a, a ∈ A → a ∉ (omega : V) := fun _ ha =>
  notMem_omega_of_mem_Rl (hA.1 _ ha)

/-- The set of the reals of `L(A)` is infinite. -/
theorem IsRealsOf.omega_leC (hA : IsRealsOf A) : omega ≼ᶜ A := by
  refine leC_of (F := cstR) (fun n hn => ?_) fun m n _ _ h => ?_
  · obtain ⟨m, hm, rfl⟩ := (InL.emb A).exists_omega hn
    rw [← EndEmb.map_cstR]
    exact hA.2 _ ((InL.emb A).mem_Rl_iff.2 (cstR_mem hm)) (cstR m).property
  · have h1 := congrArg (fun x => app x ∅) h
    simp only [cstR] at h1
    rwa [app_lam empty_mem_omega, app_lam empty_mem_omega] at h1

theorem app_interp_omega {i : V} (hi : i ∈ dom p) (h : app p i ∈ (omega : V)) :
    app (interp e p) i = app e (app p i) := by rw [interp, app_lam hi, cases_pos h]

theorem app_interp_real {i : V} (hi : i ∈ dom p) (h : app p i ∉ (omega : V)) :
    app (interp e p) i = app p i := by rw [interp, app_lam hi, cases_neg h]

theorem isFn_interp (e p : V) : IsFn (interp e p) (dom p) := isFn_lam _

/-- The values of the assignment are elements of `A` and of `S`. -/
theorem interp_mem (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hN : N ∈ (omega : V)) (he : IsFunc e N S)
    (hp : p ∈ FinSeq (A ∪ N)) : interp e p ∈ FinSeq (A ∪ S) := by
  obtain ⟨k, hk, hp⟩ := mem_FinSeq.1 hp
  have hd := hp.dom_eq
  refine mem_FinSeq.2 ⟨k, hk, (hd ▸ isFn_interp e p).isFunc fun i hi => ?_⟩
  have hi' : i ∈ dom p := hd ▸ hi
  have h1 := mem_union.1 (hp.app_mem hi)
  by_cases h : app p i ∈ (omega : V)
  · rw [app_interp_omega hi' h]
    exact mem_union.2 (.inr (he.app_mem
      (h1.resolve_left fun h2 => hA _ h2 h)))
  · rw [app_interp_real hi' h]
    exact mem_union.2 (.inl (h1.resolve_right fun h2 => h (mem_omega_subset hN _ h2)))

/-! ### Closed unbounded sets of indiscernibles -/

theorem IsEM.isOrd_mem (h : IsEM A B β I) : ∀ a, a ∈ I → IsOrd a := fun a ha =>
  h.isOrd.mem (h.subset a ha)

/-- An element of a set of ordinals whose order type is a limit is below another element. -/
theorem exists_mem_above (hS : ∀ a, a ∈ S → IsOrd a) (hl : IsLim (ot S)) (hι : ι ∈ S) :
    ∃ ι', ι' ∈ S ∧ ι ∈ ι' ∧ col S ι' = succ (col S ι) := by
  obtain ⟨ι', h1, h2⟩ := mem_ot.1 (hl.2.2 _ (col_mem_ot hι))
  exact ⟨ι', h1, (col_mem_col_iff_ot hS hι).1 (h2 ▸ mem_succ.2 (.inr rfl)), h2.symm⟩

/-- A finite sequence of elements of `A` and natural numbers has entries in `A ∪ N` for some
`N < ω`. -/
theorem exists_mem_FinSeq_union (hp : p ∈ FinSeq (A ∪ omega)) :
    ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N) := by
  refine FinSeq_induction (Q := fun p => ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N))
    ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s x hx ⟨N, hN, hs⟩ => ?_) hp
  rcases mem_union.1 hx with hx | hx
  · exact ⟨N, hN, snoc_mem_FinSeq hs (mem_union.2 (.inl hx))⟩
  · have hO := isOrd_omega (V := V)
    refine ⟨N ∪ succ x, hO.union_mem hN (succ_mem_omega hx), snoc_mem_FinSeq
      (FinSeq_mono (fun z hz => ?_) _ hs) (by simp)⟩
    rcases mem_union.1 hz with hz | hz <;> simp [hz]

/-- If the order type of the set `I` of indiscernibles is a limit, then `I` is closed and unbounded
in the height of the model. -/
theorem IsEM.isClub (h : IsEM A B β I) (hl : IsLim (ot I)) : IsClub β I := by
  refine ⟨h.subset, h.unbounded hl, fun γ hγ h0 h1 => h.closed γ hγ ⟨h.isOrd.mem hγ, h0, ?_⟩ h1⟩
  intro ξ hξ
  obtain ⟨ι, h2, h3, h4⟩ := h1 ξ hξ
  have hι := h.isOrd_mem ι h2
  refine (hι.mem h4).succ.mem_of_subset_of_mem (h.isOrd.mem hγ) (fun z hz => ?_) h3
  rcases mem_succ.1 hz with hz | rfl
  exacts [hι.1 _ h4 _ hz, h4]

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {A B β I κ μ ι : V}

/-- If the index of the indiscernible `ι` is a limit ordinal, then `ι` injects into each infinite
ordinal into which `A` and the index of `ι` inject: every ordinal below `ι` is defined by a formula
and a finite sequence of elements of `A` and of indiscernibles below `ι`. -/
theorem IsEM.leC (h : IsEM A B β I)
    (hAω : ∀ a, a ∈ A → a ∉ (omega : V)) (hι : ι ∈ I) (hl : IsLim (ot (I ∩ ι)))
    (hμ : IsOrd μ) (hω : omega ⊆ μ) (hA : A ≼ᶜ μ) (hI : ot (I ∩ ι) ≼ᶜ μ) : ι ≼ᶜ μ := by
  have hιβ : ι ⊆ Lv A β := fun x hx => ord_subset_Lv A h.isOrd _ (h.isOrd.1 _ (h.subset _ hι) _ hx)
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun x w => w ∈ prod (Vs omega) (FinSeq (A ∪ (I ∩ ι))) ∧
    ∀ z, z ∈ Lv A β → (snoc (psnd w) z ∈ Sat (Lv A β) (pfst w) ↔ z = x)) ι fun x hx => by
      obtain ⟨N, e, c, p, hN, he, hc, hp, h1⟩ := h.remarkable ι hι hl x hx
      exact ⟨opair c (interp e p), opair_mem_prod.2 ⟨hc, interp_mem hAω hN he.1 hp⟩, by
        simpa using h1⟩
  have hO : ∀ a, a ∈ I ∩ ι → IsOrd a := fun a ha => h.isOrd_mem a (mem_inter.1 ha).1
  have h2 : FinSeq (A ∪ (I ∩ ι)) ≼ᶜ μ :=
    FinSeq_leC_of_leC (union_leC_ord hμ hω hA ((leC_ot hO).trans hI)) hμ hω
  refine .trans (leC_of (F := app g) (fun x hx => (hg x hx).1) fun x y hx hy hxy => ?_)
    ((prod_leC (Vs_omega_leC.trans (leC_of_subset hω)) h2).trans (square_leC_ord hμ hω))
  exact ((hg y hy).2 x (hιβ _ hx)).1 (hxy ▸ ((hg x hx).2 x (hιβ _ hx)).2 rfl)

/-- Above each ordinal below an uncountable cardinal `κ` there is a limit ordinal below `κ`. -/
theorem exists_isLim_above {ξ : V} (hκ : IsCard κ) (hω : omega ∈ κ) (hξ : ξ ∈ κ) :
    ∃ l, IsLim l ∧ ξ ∈ l ∧ l ∈ κ := by
  have hO := hκ.1.mem hξ
  obtain ⟨F, hF⟩ : ∃ F : V → V, F = natRec ξ fun _ r => succ r := ⟨_, rfl⟩
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by subst hF; prove_def
  have h0 : F ∅ = ξ := by subst hF; exact natRec_empty (by prove_def)
  have h1 : ∀ n, n ∈ (omega : V) → F (succ n) = succ (F n) := fun n hn => by
    subst hF; exact natRec_succ (H := fun _ r => succ r) (by prove_def) hn
  have hFκ : ∀ n, n ∈ (omega : V) → F n ∈ κ := fun n hn =>
    omega_induction (P := fun n => F n ∈ κ) (by prove_def) (h0 ▸ hξ)
      (fun n hn h => h1 n hn ▸ (hκ.isLim (hκ.1.1 _ hω)).2.2 _ h) hn
  have hμ : ξ ∪ omega ∈ κ := hκ.1.union_mem hξ hω
  have hμO := hκ.1.mem hμ
  have hωμ : omega ⊆ ξ ∪ omega := fun z hz => mem_union.2 (.inr hz)
  have hFl : ∀ n, n ∈ (omega : V) → F n ≼ᶜ ξ ∪ omega := fun n hn =>
    omega_induction (P := fun n => F n ≼ᶜ ξ ∪ omega) (by prove_def)
      (h0 ▸ leC_of_subset fun z hz => mem_union.2 (.inl hz)) (fun n hn h => by
        rw [h1 n hn]
        refine union_leC_ord hμO hωμ h ((leC_of (y := omega) (F := fun _ => ∅)
          (fun _ _ => empty_mem_omega) fun a b ha hb _ => ?_).trans (leC_of_subset hωμ))
        simp only [mem_upair, or_self] at ha hb
        rw [ha, hb]) hn
  have hl : IsOrd (bigU omega F) := isOrd_sUnion fun a ha => by
    obtain ⟨n, hn, rfl⟩ := (mem_repl hFd).1 ha
    exact hκ.1.mem (hFκ n hn)
  have h2 : ∀ n, n ∈ (omega : V) → F n ∈ bigU omega F := fun n hn =>
    (mem_bigU hFd).2 ⟨_, succ_mem_omega hn, h1 n hn ▸ mem_succ.2 (.inr rfl)⟩
  refine ⟨bigU omega F, ⟨hl, ⟨_, h2 ∅ empty_mem_omega⟩, fun ζ hζ => ?_⟩,
    h0 ▸ h2 ∅ empty_mem_omega, (hκ.mem_iff hl).2 fun h =>
      hκ.2 _ hμ (h.trans (bigU_leC_ord hμO hωμ (leC_of_subset hωμ) hFd hFl))⟩
  obtain ⟨n, hn, h3⟩ := (mem_bigU hFd).1 hζ
  refine (hl.mem hζ).succ.mem_of_subset_of_mem hl (β := F n) (fun z hz => ?_) (h2 n hn)
  rcases mem_succ.1 hz with hz | rfl
  exacts [(hκ.1.mem (hFκ n hn)).1 _ h3 _ hz, h3]

/-- All indiscernibles with an index below the cardinal `κ > |A|` are below `κ`. -/
theorem IsEM.mem_card (h : IsEM A B β I)
    (hAω : ∀ a, a ∈ A → a ∉ (omega : V)) (hκ : IsCard κ) (hA : SizeLt A κ)
    (hω : omega ∈ κ) (hκI : κ ⊆ ot I) (hι : ι ∈ I) (h1 : col I ι ∈ κ) : ι ∈ κ := by
  obtain ⟨l, hl, h2, h3⟩ := exists_isLim_above hκ hω h1
  obtain ⟨ι', h4, h5⟩ := mem_ot.1 (hκI l h3)
  obtain ⟨α, hα, hA⟩ := hA
  have h6 : ot (I ∩ ι') = l := by rw [← col_eq_ot (h.isOrd_mem _ h4), h5]
  have hμ := hκ.1.union_mem (hκ.1.union_mem hα h3) hω
  have h7 : ι' ≼ᶜ α ∪ l ∪ omega := h.leC hAω h4 (h6 ▸ hl) (hκ.1.mem hμ)
    (fun z hz => mem_union.2 (.inr hz))
    (hA.trans (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))))
    (h6 ▸ leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))
  have h8 : ι' ∈ κ := (hκ.mem_iff (h.isOrd_mem _ h4)).2 fun h9 => hκ.2 _ hμ (h9.trans h7)
  exact hκ.1.1 _ h8 _ ((col_mem_col_iff_ot h.isOrd_mem hι).1 (h5 ▸ h2))

/-- For a cardinal `κ > |A|`, the height of `Γ(B, κ)` is `κ`. -/
theorem IsEM.height_eq (h : IsEM A B β I)
    (hAω : ∀ a, a ∈ A → a ∉ (omega : V)) (hκ : IsCard κ) (hA : SizeLt A κ)
    (hω : omega ∈ κ) (hI : ot I = κ) : β = κ := by
  refine Subset.antisymm (fun γ hγ => ?_) (hI ▸ ot_subset_ord h.isOrd h.subset)
  obtain ⟨ι, h1, h2⟩ := h.unbounded (hI ▸ hκ.isLim (hκ.1.1 _ hω)) γ hγ
  exact hκ.1.1 _ (h.mem_card hAω hκ hA hω (hI ▸ Subset.refl _) h1 (hI ▸ col_mem_ot h1)) _ h2

/-- A cardinal `κ > |A|` is an indiscernible of `Γ(B, α)` for all `α > κ`. -/
theorem IsEM.card_mem (h : IsEM A B β I)
    (hAω : ∀ a, a ∈ A → a ∉ (omega : V)) (hκ : IsCard κ) (hA : SizeLt A κ)
    (hω : omega ∈ κ) (hI : κ ∈ ot I) : κ ∈ I := by
  have hκl := hκ.isLim (hκ.1.1 _ hω)
  have hκI := (isOrd_ot h.isOrd_mem).1 _ hI
  obtain ⟨ι, h1, h2⟩ := mem_ot.1 hI
  have h3 : κ ⊆ ι := h2 ▸ (IsOrd.col (h.isOrd_mem ι h1)).2
  refine h.closed κ (hκ.1.mem_of_subset_of_mem h.isOrd h3 (h.subset _ h1)) hκl fun ξ hξ => ?_
  obtain ⟨ι', h4, h5⟩ := mem_ot.1 (hκI _ (hκl.2.2 ξ hξ))
  refine ⟨ι', h4, h.mem_card hAω hκ hA hω hκI h4 (h5 ▸ hκl.2.2 ξ hξ), ?_⟩
  exact (IsOrd.col (h.isOrd_mem ι' h4)).2 _ (h5 ▸ mem_succ.2 (.inr rfl))

theorem omega_mem_of_sizeLt (hA : omega ≼ᶜ A) (hκ : IsCard κ) (h : SizeLt A κ) : omega ∈ κ := by
  obtain ⟨α, hα, h⟩ := h
  exact (hκ.mem_iff isOrd_omega).2 fun h' => hκ.2 α hα (h'.trans (hA.trans h))

theorem sizeLt_csucc_self (x : V) : SizeLt x (csucc x) := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_card x
  exact ⟨μ, mem_csucc.2 ⟨h1.1, h3⟩, h2⟩

/-- Two theories with models `Γ(B, κ)` and `Γ(B', κ)` for `κ = |A|⁺` agree on the sentences of the
language of `A^#`: the two sets of indiscernibles are closed and unbounded in `κ`, so they have
increasing sequences of each finite length in common. -/
theorem IsEM.theory_eq {B' β' I' z : V} (hA : ∀ a, a ∈ A → a ∉ (omega : V))
    (hω : omega ≼ᶜ A) (h : IsEM A B β I)
    (h' : IsEM A B' β' I') (hI : ot I = csucc A) (hI' : ot I' = csucc A) (hz : z ∈ sentences A) :
    z ∈ B ↔ z ∈ B' := by
  have hs := smallCard_csucc hω
  have hκ := isCard_csucc A
  have hAκ := sizeLt_csucc_self A
  have hl := hs.1.1
  obtain rfl := h.height_eq hA hκ hAκ hs.2.1 hI
  obtain rfl := h'.height_eq hA hκ hAκ hs.2.1 hI'
  have hC := (h.isClub (hI ▸ hl)).inter hs (h'.isClub (hI' ▸ hl))
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  obtain ⟨N, hN, hp⟩ := exists_mem_FinSeq_union hp
  obtain ⟨e, he, -⟩ := exists_isIncr (S := I ∩ I') (N := N)
    (fun a ha => h.isOrd_mem a (mem_inter.1 ha).1) (isOrd_of_mem_omega hN) fun i hi => by
      refine cof_subset_ot hl.1 hC.1 (fun γ hγ => ?_) i (hs.1.cof_eq.symm ▸ hs.1.1.1.1 _ hs.2.1 _
        (mem_omega_subset hN _ hi))
      obtain ⟨ξ, h1, h2⟩ := hC.2.1 γ hγ
      exact ⟨ξ, h1, (hl.1.mem (hC.1 _ h1)).1 _ h2⟩
  rw [h.theory N e c p hN (he.mono fun _ h => (mem_inter.1 h).1) hc hp,
    h'.theory N e c p hN (he.mono fun _ h => (mem_inter.1 h).2) hc hp]

/-- **Uniqueness.** For `κ = |A|⁺` the models `Γ(B, κ)` and `Γ(B', κ)` are both `L_κ(A)`, and their
sets of indiscernibles are closed and unbounded in `κ`. The increasing sequences from the
intersection decide both theories. -/
theorem IsEMTheory.unique {B' : V} (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hω : omega ≼ᶜ A)
    (h : IsEMTheory A B) (h' : IsEMTheory A B') : B = B' := by
  refine ext fun z => ?_
  obtain ⟨β, I, h1, h2⟩ := h.2 _ (isOrd_csucc A)
  obtain ⟨β', I', h1', h2'⟩ := h'.2 _ (isOrd_csucc A)
  exact ⟨fun hz => (h1.theory_eq hA hω h1' h2 h2' (h.1 _ hz)).1 hz,
    fun hz => (h1.theory_eq hA hω h1' h2 h2' (h'.1 _ hz)).2 hz⟩

end ZFC

end Larson2012
