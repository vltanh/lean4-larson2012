module

public import Larson2012.Sharps.IncreasingSequences
public import SetModel.SetTheory.ConstructibleChoice
public import SetModel.Suslin.OrdinalDeterminacy

/-!
# The height of `Γ(A^#, κ)` (Section 7)

Let `L_β(A)` with the set `I` of indiscernibles be a model `Γ(B, α)`.

* `IsEM.leC`: if `ι ∈ I` has a limit index, then `ι` injects into every infinite ordinal into which
  `A` and the index of `ι` inject, because the ordinals below `ι` are definable from `A` and the
  indiscernibles below `ι`.
* `IsEM.closed`: the indiscernibles are closed in the height of the model.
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

/-! ### Closed unbounded sets of indiscernibles -/

theorem IsEM.isOrd_mem (h : IsEM A B β I) : ∀ a, a ∈ I → IsOrd a := fun a ha =>
  h.isOrd.mem (h.subset a ha)

/-- **The indiscernibles are closed.** Let `γ < β` be a limit of indiscernibles, and suppose that
the least indiscernible `ι` that is not below `γ` is greater than `γ`. The order type of `I ∩ ι` is
a limit ordinal, so by remarkability `γ` is defined by a formula from elements of `A` and a finite
set of indiscernibles below `ι`. The theory `B` says that the ordinal that this formula defines is
below the indiscernibles with a larger index. One of them is below `γ`, a contradiction. -/
theorem IsEM.closed (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) {γ : V} (hγ : γ ∈ β)
    (hγl : IsLim γ) (hcof : ∀ ξ, ξ ∈ γ → ∃ ι, ι ∈ I ∧ ι ∈ γ ∧ ξ ∈ ι) : γ ∈ I := by
  have hO := h.isOrd_mem
  -- the set of the indiscernibles below `γ` has a limit order type
  have hlim : ∀ S, (∀ a, a ∈ S ↔ a ∈ I ∧ a ∈ γ) → IsLim (ot S) := fun S hS => by
    obtain ⟨ξ, hξ⟩ := hγl.2.1
    obtain ⟨ι, h1, h2, -⟩ := hcof ξ hξ
    refine isLim_ot (fun a ha => hO a ((hS a).1 ha).1) ⟨ι, (hS ι).2 ⟨h1, h2⟩⟩ fun a ha => ?_
    obtain ⟨b, h3, h4, h5⟩ := hcof a ((hS a).1 ha).2
    exact ⟨b, (hS b).2 ⟨h3, h4⟩, h5⟩
  by_cases hex : ∃ ι, ι ∈ I ∧ ι ∉ γ
  · obtain ⟨ι₀, h1, h2⟩ := hex
    obtain ⟨ι, hιO, ⟨hι, hιγ⟩, hmin⟩ := (hO ι₀ h1).exists_least (P := fun ι => ι ∈ I ∧ ι ∉ γ)
      ⟨h1, h2⟩
    rcases hιO.trichotomy hγl.1 with h' | rfl | hlt
    · exact (hιγ h').elim
    · exact hι
    have hS : ∀ a, a ∈ I ∩ ι ↔ a ∈ I ∧ a ∈ γ := fun a => by
      rw [mem_inter]
      exact ⟨fun h => ⟨h.1, by_contra fun h' => hmin a h.2 ⟨h.1, h'⟩⟩,
        fun h => ⟨h.1, hιO.1 _ hlt _ h.2⟩⟩
    have hSI : I ∩ ι ⊆ I := fun a ha => (mem_inter.1 ha).1
    -- the definition of `γ`
    obtain ⟨N, e, c, p, hN, he, hc, hp, h3⟩ := h.remarkable ι hι (hlim _ hS) γ hlt
    obtain ⟨ι', hι', h4⟩ := he.exists_above (fun a ha => hO a (hSI a ha)) (hlim _ hS) hN
    have he' := he.mono hSI
    have hNs : N ∈ succ N := mem_succ.2 (.inr rfl)
    obtain ⟨d, hd, h5⟩ := exists_defBy_mem_code hc (mem_FinSeq_dom hp).1
    have hp1 : p ∈ FinSeq (A ∪ succ N) := FinSeq_mono (fun z hz => mem_union.2
      ((mem_union.1 hz).imp id fun h => mem_succ.2 (.inl h))) _ hp
    have hNA : N ∈ A ∪ succ N := mem_union.2 (.inr hNs)
    have hM : A ∪ I ⊆ Lv A β := fun z hz => (mem_union.1 hz).elim
      (isTrans_Lv A β _ (self_mem_Lv A β) z) fun h' => ord_subset_Lv A h.isOrd _ (h.subset _ h')
    -- the sentence that says that the defined ordinal is below the next indiscernible
    have key : ∀ κ, κ ∈ I → (∀ i, i ∈ N → app e i ∈ κ) → (opair d (snoc p N) ∈ B ↔ γ ∈ κ) :=
      fun κ hκ hκ' => by
        have h6 := he'.snoc_of hN hκ hκ'
        have h7 : interp (snoc e κ) p = interp e p := interp_congr hN hA hp fun i hi =>
          app_snoc_of_mem he'.1 hκ hi
        have h8 : app (snoc e κ) N = κ := app_snoc_last he'.1 hκ
        have h9 := FinSeq_mono hM _ (interp_mem hA hN he'.1 hp)
        have h10 : κ ∈ Lv A β := hM _ (mem_union.2 (.inr hκ))
        rw [h.theory _ _ d _ (succ_mem_omega hN) h6 hd (snoc_mem_FinSeq hp1 hNA),
          interp_snoc_num hp1 hNA (by rw [h7]; exact h9) (by rw [h8]; exact h10) hN, h7, h8]
        exact h5 _ _ _ γ h9 h10 (isFn_interp e p).dom_eq ⟨ord_subset_Lv A h.isOrd _ hγ, h3⟩
    have h11 := (key ι' (hSI _ hι') h4).1 ((key ι hι fun i hi =>
      (mem_inter.1 (he.1.app_mem hi)).2).2 hlt)
    exact (mem_asymm h11 ((hS ι').1 hι').2).elim
  · push Not at hex
    obtain ⟨ι, h1, h2⟩ := h.unbounded (hlim I fun a => ⟨fun h => ⟨h, hex a h⟩, And.left⟩) γ hγ
    exact (mem_asymm h2 (hex ι h1)).elim

/-- If the order type of the set `I` of indiscernibles is a limit, then `I` is closed and unbounded
in the height of the model. -/
theorem IsEM.isClub (h : IsEM A B β I) (hA : ∀ a, a ∈ A → a ∉ (omega : V)) (hl : IsLim (ot I)) :
    IsClub β I := by
  refine ⟨h.subset, h.unbounded hl, fun γ hγ h0 h1 => h.closed hA hγ ⟨h.isOrd.mem hγ, h0, ?_⟩ h1⟩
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
  refine h.closed hAω (hκ.1.mem_of_subset_of_mem h.isOrd h3 (h.subset _ h1)) hκl fun ξ hξ => ?_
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
  have hC := (h.isClub hA (hI ▸ hl)).inter hs (h'.isClub hA (hI' ▸ hl))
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
