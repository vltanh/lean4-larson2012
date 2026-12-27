module

public import Larson2012.Basic.SetTheory.SeqHull
public import Larson2012.Basic.SetTheory.CardinalArithmetic
public import Larson2012.Basic.StationarySets.ClosedSequences
public import SetModel.Reflection.SectionTrees
public import SetModel.Determinacy.SequenceRecursion

/-!
# Mutually stationary sets of ordinals of countable cofinality

`exists_closedSeq_mutuallyStat` is the theorem, due to Foreman and Magidor (*Mutually stationary
sequences of sets and the non-saturation of the non-stationary ideal on `P_κ(λ)`*, Acta Math. 186,
2001), that stationary sets `S k ⊆ k ∩ cof(ω)`, for regular uncountable cardinals `k ∈ K`, are
mutually stationary: each algebra on a set `Y ⊇ K ∪ ⋃ K` has a countable subalgebra `X` with
`sup (X ∩ k) ∈ S k` for all `k ∈ K ∩ X`.

The argument used here is the following. The set `X` is the closure of a sequence of ordinals that
is built in `ω` steps. The finite initial segments `s` are *positions*, and a set `G` of positions
is *winning* for bounds `π k ≤ k` if for each position `s ∈ G` and each `k ∈ K` in its closure the
elements of `k` in the closure are below `π k`, and `s` has extensions `s ⌢ γ` in `G` with `γ < π k`
arbitrarily large (`IsWin`). The main step is `exists_commit`: a bound `π κ = κ` can be replaced by
some `δ ∈ S κ`. Otherwise for each `δ ∈ S κ` the position `s` is removed at some stage of the
process that removes the positions without the required extensions (`exists_removal`), and a set `N`
that is closed under functions that choose the extensions, with `N ∩ κ = δ ∈ S κ`, contains a
position whose stage is minimal, which is a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {f Y K π G : V}

private theorem isOrd_bigU' {x : V} {F : V → V} (h : ∀ a, a ∈ x → IsOrd (F a))
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsOrd (bigU x F) :=
  isOrd_sUnion fun α hα => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl hF).1 hα
    exact h a ha

/-- **Removal of losing positions.** `L s m` says that the challenge `m ∈ M` is allowed at the
position `s`, and `E s m t` that the position `t` answers it. The set `B` consists of the positions
that have an allowed challenge with all answers in `B`, and the ranks `ρ` of the answers are
smaller. Each allowed challenge at a position outside `B` has an answer outside `B`. -/
theorem exists_removal (G M : V) {L : V → V → Prop} {E : V → V → V → Prop}
    (hL : DP fun c : Fin 2 → V => L (c 0) (c 1))
    (hE : DP fun c : Fin 3 → V => E (c 0) (c 1) (c 2)) :
    ∃ B ρ, B ⊆ G ∧ (∀ s, s ∈ B → IsOrd (app ρ s)) ∧
      (∀ s, s ∈ B → ∃ m, m ∈ M ∧ L s m ∧ ∀ t, t ∈ G → E s m t → t ∈ B ∧ app ρ t ∈ app ρ s) ∧
      ∀ s, s ∈ G → s ∉ B → ∀ m, m ∈ M → L s m → ∃ t, t ∈ G ∧ t ∉ B ∧ E s m t := by
  have hL' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => L (f c) (g c) :=
    fun hf hg => DP.comp₂ hL hf hg
  have hE' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => E (f c) (g c) (h c) :=
    fun hf hg hh => (hE.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  -- a certificate that the positions in `W` are lost
  let Cert : V → V → Prop := fun W r => W ⊆ G ∧ ∀ u, u ∈ W → IsOrd (app r u) ∧
    ∃ m, m ∈ M ∧ L u m ∧ ∀ t, t ∈ G → E u m t → t ∈ W ∧ app r t ∈ app r u
  let R : V → V → Prop := fun s ξ => ∃ W r, Cert W r ∧ s ∈ W ∧ app r s = ξ
  have hR : ∀ {s W r}, Cert W r → s ∈ W → IsOrd (lst (R s)) ∧ R s (lst (R s)) ∧
      lst (R s) ⊆ app r s := fun {s W r} h1 h2 => by
    have h3 : R s (app r s) := ⟨W, r, h1, h2, rfl⟩
    have h4 := lst_spec (h1.2 s h2).1 h3
    exact ⟨h4.1, h4.2.1, lst_subset (h1.2 s h2).1 h3⟩
  let B : V := sep G fun s => ∃ W r, Cert W r ∧ s ∈ W
  have hB : ∀ {s}, s ∈ B ↔ s ∈ G ∧ ∃ W r, Cert W r ∧ s ∈ W := fun {s} => by
    simp only [B]; exact mem_sep
  let ρ : V := lam B fun s => lst (R s)
  have hρ : ∀ {s}, s ∈ B → app ρ s = lst (R s) := fun hs => by simp only [ρ]; exact app_lam hs
  have h1 : ∀ s, s ∈ B → ∃ m, m ∈ M ∧ L s m ∧
      ∀ t, t ∈ G → E s m t → t ∈ B ∧ app ρ t ∈ app ρ s := fun s hs => by
    obtain ⟨-, W, r, h1, h2⟩ := hB.1 hs
    obtain ⟨h3, ⟨W', r', h4, h5, h6⟩, -⟩ := hR h1 h2
    obtain ⟨h7, m, hm, h8, h9⟩ := h4.2 s h5
    refine ⟨m, hm, h8, fun t ht h => ?_⟩
    obtain ⟨h10, h11⟩ := h9 t ht h
    have h12 := hB.2 ⟨ht, W', r', h4, h10⟩
    obtain ⟨h13, -, h14⟩ := hR h4 h10
    refine ⟨h12, ?_⟩
    rw [hρ h12, hρ hs, ← h6]
    exact h13.mem_of_subset_of_mem h7 h14 h11
  have h2 : ∀ s, s ∈ B → IsOrd (app ρ s) := fun s hs => by
    obtain ⟨-, W, r, h1, h2⟩ := hB.1 hs
    rw [hρ hs]; exact (hR h1 h2).1
  refine ⟨B, ρ, fun s hs => (hB.1 hs).1, h2, h1, fun s hs hsB m hm h => ?_⟩
  by_contra hcon
  push Not at hcon
  -- otherwise `s` can be added to the certificate `B`
  have hcon' : ∀ t, t ∈ G → E s m t → t ∈ B := fun t ht h3 => by
    by_contra h4; exact hcon t ht h4 h3
  let θ : V := bigU B fun t => succ (app ρ t)
  have hθ : IsOrd θ := isOrd_bigU' fun t ht => (h2 t ht).succ
  obtain ⟨r, -, hr⟩ := exists_fn (R := fun u ξ => (u ∈ B → ξ = app ρ u) ∧ (u ∉ B → ξ = θ))
    (B ∪ upair s s) fun u _ => by
      by_cases hu : u ∈ B
      · exact ⟨_, fun _ => rfl, fun h => (h hu).elim⟩
      · exact ⟨_, fun h => (hu h).elim, fun _ => rfl⟩
  have h3 : ∀ {u}, u ∈ B → app r u = app ρ u := fun hu =>
    (hr _ (mem_union.2 (.inl hu))).1 hu
  have h4 : app r s = θ := (hr s (by simp)).2 hsB
  refine hsB (hB.2 ⟨hs, B ∪ upair s s, r, ⟨fun u hu => ?_, fun u hu => ?_⟩, by simp⟩)
  · rcases mem_union.1 hu with hu | hu
    · exact (hB.1 hu).1
    · rw [mem_upair, or_self] at hu; exact hu ▸ hs
  · rcases mem_union.1 hu with hu | hu
    · obtain ⟨m', hm', h5, h6⟩ := h1 u hu
      rw [h3 hu]
      refine ⟨h2 u hu, m', hm', h5, fun t ht h => ?_⟩
      obtain ⟨h7, h8⟩ := h6 t ht h
      exact ⟨mem_union.2 (.inl h7), by rwa [h3 h7]⟩
    · rw [mem_upair, or_self] at hu
      subst hu
      rw [h4]
      refine ⟨hθ, m, hm, h, fun t ht h5 => ?_⟩
      have h6 := hcon' t ht h5
      refine ⟨mem_union.2 (.inl h6), ?_⟩
      rw [h3 h6]
      exact (mem_bigU (by prove_def)).2 ⟨t, h6, mem_succ.2 (.inr rfl)⟩

/-- The closure under `f : Y^{<ω} → Y` of the set of the values of the finite sequence `s`. -/
noncomputable def seqSpan (f Y s : V) : V := seqHull f Y (ran s)

@[defn] protected theorem DT.seqSpan {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => seqSpan (f c) (g c) (h c) := by unfold Larson2012.seqSpan; prove_def

/-- `G` is a set of **winning positions** for the bounds `π k`, `k ∈ K`: for each position `s ∈ G`
and each `k ∈ K` in its closure, the elements of `k` in this closure are below `π k`, and there are
arbitrarily large `γ < π k` such that the position `s ⌢ γ` is in `G`. -/
def IsWin (f Y K π G : V) : Prop :=
  G ⊆ FinSeq Y ∧ ∀ s, s ∈ G → ∀ k, k ∈ K → k ∈ seqSpan f Y s →
    seqSpan f Y s ∩ k ⊆ app π k ∧
      ∀ β, β ∈ app π k → ∃ γ, γ ∈ app π k ∧ β ⊆ γ ∧ snoc s γ ∈ G

@[defn] protected theorem DP.isWin {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hl : DT l) : DP fun c => IsWin (f c) (g c) (h c) (k c) (l c) := by
  unfold IsWin; prove_def

/-- The function `π'` agrees with `π` on `K`, except that its value at `κ` is `δ`. -/
def IsUpd (K π κ δ π' : V) : Prop :=
  IsFn π' K ∧ app π' κ = δ ∧ ∀ k, k ∈ K → k ≠ κ → app π' k = app π k

@[defn] protected theorem DP.isUpd {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hl : DT l) : DP fun c => IsUpd (f c) (g c) (h c) (k c) (l c) := by
  unfold IsUpd; prove_def

theorem exists_isUpd {κ : V} (hκ : κ ∈ K) (δ : V) : ∃ π', IsUpd K π κ δ π' := by
  obtain ⟨p, hp, h⟩ := exists_fn (R := fun k v => (k = κ → v = δ) ∧ (k ≠ κ → v = app π k)) K
    fun k _ => by
      by_cases hk : k = κ
      · exact ⟨δ, fun _ => rfl, fun h => (h hk).elim⟩
      · exact ⟨app π k, fun h => (hk h).elim, fun _ => rfl⟩
  exact ⟨p, hp, (h κ hκ).1 rfl, fun k hk hne => (h k hk).2 hne⟩

/-- A function on finite sequences that gives, for each `s ∈ G` and `x, z ∈ Y`, an element `y` with
`R s x z y` as its value at `s ⌢ x ⌢ z`. -/
theorem exists_fn_snoc (h0 : Y ≠ ∅) {G : V} (hG : G ⊆ FinSeq Y) {R : V → V → V → V → Prop}
    (hR : DP fun c : Fin 4 → V => R (c 0) (c 1) (c 2) (c 3))
    (h : ∀ s, s ∈ G → ∀ x, x ∈ Y → ∀ z, z ∈ Y → ∃ y, y ∈ Y ∧ R s x z y) :
    ∃ g, IsFunc g (FinSeq Y) Y ∧
      ∀ s, s ∈ G → ∀ x, x ∈ Y → ∀ z, z ∈ Y → R s x z (app g (snoc (snoc s x) z)) := by
  have hR' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V}, DT f → DT g → DT h → DT k →
      DP fun c => R (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => (hR.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun t y => y ∈ Y ∧ ∀ s, s ∈ G → ∀ x, x ∈ Y → ∀ z, z ∈ Y →
    t = snoc (snoc s x) z → R s x z y) (FinSeq Y) fun t _ => by
      by_cases h1 : ∃ s, s ∈ G ∧ ∃ x, x ∈ Y ∧ ∃ z, z ∈ Y ∧ t = snoc (snoc s x) z
      · obtain ⟨s, hs, x, hx, z, hz, rfl⟩ := h1
        obtain ⟨y, hy, h2⟩ := h s hs x hx z hz
        refine ⟨y, hy, fun s' hs' x' hx' z' hz' h3 => ?_⟩
        obtain ⟨h4, rfl⟩ := snoc_inj (snoc_mem_FinSeq (hG s hs) hx)
          (snoc_mem_FinSeq (hG s' hs') hx') hz hz' h3
        obtain ⟨rfl, rfl⟩ := snoc_inj (hG s hs) (hG s' hs') hx hx' h4
        exact h2
      · obtain ⟨y, hy⟩ := nonempty_iff.1 h0
        exact ⟨y, hy, fun s hs x hx z hz h2 => (h1 ⟨s, hs, x, hx, z, hz, h2⟩).elim⟩
  exact ⟨g, hg.isFunc fun t ht => (h1 t ht).1, fun s hs x hx z hz =>
    (h1 _ (snoc_mem_FinSeq (snoc_mem_FinSeq (hG s hs) hx) hz)).2 s hs x hx z hz rfl⟩

/-- Below a regular uncountable cardinal `κ`, a stationary set contains an ordinal that is closed
under a given function on finite sequences. -/
theorem exists_closedSeq_statO {κ S g : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hS : StatO κ S)
    (hg : IsFunc g (FinSeq κ) κ) : ∃ δ, δ ∈ S ∧ δ ∈ κ ∧ ClosedSeq g δ := by
  have hκO := hκ.1.1
  obtain ⟨e, he, h1⟩ := exists_fn (R := fun β γ => γ ∈ κ ∧
    ∀ s, s ∈ FinSeq (succ β) → app g s ∈ γ) κ fun β hβ => by
      have hβ' := hκ.1.2.2 β hβ
      refine exists_bound_of_sizeLt_cof hκ.1 (a := FinSeq (succ β)) (F := app g) ?_
        fun s hs => hg.app_mem (FinSeq_subset (hκO.1 _ hβ') s hs)
      rw [hκ.cof_eq]
      obtain ⟨μ, hμ, hμO, hμω, h2⟩ : ∃ μ, μ ∈ κ ∧ IsOrd μ ∧ omega ⊆ μ ∧ succ β ⊆ μ := by
        rcases (hκO.mem hβ').mem_or_subset isOrd_omega with h | h
        · exact ⟨omega, hω, isOrd_omega, Subset.refl _, isOrd_omega.1 _ h⟩
        · exact ⟨_, hβ', hκO.mem hβ', h, Subset.refl _⟩
      exact ⟨μ, hμ, FinSeq_leC_of_leC_ord (leC_of_subset h2) hμO hμω⟩
  obtain ⟨δ, hδS, hδ, ⟨β₀, hβ₀⟩, h2⟩ := hS e (he.isFunc fun β hβ => (h1 β hβ).1)
  have hδO := hκO.mem hδ
  refine ⟨δ, hδS, hδ, fun s hs => ?_⟩
  -- a finite sequence of elements of `δ` is bounded in `δ`
  have key : ∀ k, k ∈ (omega : V) → ∀ s, IsFunc s k δ → ∃ β, β ∈ δ ∧ IsFunc s k (succ β) := by
    intro k hk
    refine omega_induction (P := fun k => ∀ s, IsFunc s k δ → ∃ β, β ∈ δ ∧ IsFunc s k (succ β))
      (by prove_def) (fun s hs => ⟨β₀, hβ₀, hs.isFn.isFunc fun a ha =>
        (notMem_empty a ha).elim⟩) (fun k _ ih s hs => ?_) hk
    have h3 : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
    obtain ⟨β, hβ, h4⟩ := ih _ (hs.rst h3)
    have h5 := hs.app_mem (mem_succ.2 (.inr rfl) : k ∈ succ k)
    have hsk : ∀ {β'}, β' ∈ δ → β ⊆ β' → app s k ⊆ β' → IsFunc s (succ k) (succ β') :=
      fun {β'} hβ' h6 h7 => hs.isFn.isFunc fun a ha => by
        rcases mem_succ.1 ha with ha' | rfl
        · have h8 := h4.app_mem ha'
          rw [hs.app_rst h3 ha'] at h8
          have h9 := hδO.mem (hs.app_mem ha)
          exact (h9.mem_succ_iff (hδO.mem hβ')).2
            (Subset.trans ((h9.mem_succ_iff (hδO.mem hβ)).1 h8) h6)
        · exact ((hδO.mem h5).mem_succ_iff (hδO.mem hβ')).2 h7
    rcases (hδO.mem h5).mem_or_subset (hδO.mem hβ) with h | h
    · exact ⟨β, hβ, hsk hβ (Subset.refl _) ((hδO.mem hβ).1 _ h)⟩
    · exact ⟨_, h5, hsk h5 h (Subset.refl _)⟩
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  obtain ⟨β, hβ, h3⟩ := key k hk s hs
  exact hδO.trans ((h1 β (hκO.trans hβ hδ)).2 s (mem_FinSeq.2 ⟨k, hk, h3⟩)) (h2 β hβ)

/-- The position `s` loses with `k` for the bounds `π`: if its closure is below `π k` at `k`, then
there is `β < π k` such that all positions `s ⌢ γ` in `G` with `β ≤ γ < π k` are in `B` and have
smaller rank. -/
def LosesAt (f Y G π B ρ s k : V) : Prop :=
  seqSpan f Y s ∩ k ⊆ app π k → ∃ β, β ∈ app π k ∧ ∀ γ, γ ∈ app π k → β ⊆ γ → snoc s γ ∈ G →
    snoc s γ ∈ B ∧ app ρ (snoc s γ) ∈ app ρ s

@[defn] protected theorem DP.losesAt {f g h k l a b d : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (ha : DT a) (hb : DT b) (hd : DT d) :
    DP fun c => LosesAt (f c) (g c) (h c) (k c) (l c) (a c) (b c) (d c) := by
  unfold LosesAt; prove_def

/-- Either the position `s₀` belongs to a set `G' ⊆ G` of winning positions for the bounds `π`, or
it belongs to a set `B ⊆ G` of positions with ranks at which `G` loses. -/
theorem isWin_or_loses (hG : G ⊆ FinSeq Y) (s₀ : V) (hs₀ : s₀ ∈ G) :
    (∃ G', G' ⊆ G ∧ s₀ ∈ G' ∧ IsWin f Y K π G') ∨
      ∃ B ρ, B ⊆ G ∧ s₀ ∈ B ∧ (∀ s, s ∈ B → IsOrd (app ρ s)) ∧
        ∀ s, s ∈ B → ∃ k, k ∈ K ∧ k ∈ seqSpan f Y s ∧ LosesAt f Y G π B ρ s k := by
  obtain ⟨B, ρ, h1, h2, h3, h4⟩ := exists_removal G (prod K (upair ∅ ∅ ∪ bigU K (app π)))
    (L := fun s m => ∃ k β, m = opair k β ∧ k ∈ seqSpan f Y s ∧
      (seqSpan f Y s ∩ k ⊆ app π k → β ∈ app π k))
    (E := fun s m t => ∃ k β, m = opair k β ∧ seqSpan f Y s ∩ k ⊆ app π k ∧
      ∃ γ, γ ∈ app π k ∧ β ⊆ γ ∧ t = snoc s γ) (by prove_def) (by prove_def)
  have h0 : ∀ {k}, k ∈ K → opair k ∅ ∈ prod K (upair ∅ ∅ ∪ bigU K (app π)) := fun hk =>
    opair_mem_prod.2 ⟨hk, mem_union.2 (.inl (by simp))⟩
  by_cases h5 : s₀ ∈ B
  · refine .inr ⟨B, ρ, h1, h5, h2, fun s hs => ?_⟩
    obtain ⟨m, hm, ⟨k, β, rfl, h6, h7⟩, h8⟩ := h3 s hs
    refine ⟨k, (opair_mem_prod.1 hm).1, h6, fun h9 => ⟨β, h7 h9, fun γ hγ hβγ h10 => ?_⟩⟩
    exact h8 _ h10 ⟨k, β, rfl, h9, γ, hγ, hβγ, rfl⟩
  · refine .inl ⟨G \ B, fun s hs => (mem_sdiff.1 hs).1, mem_sdiff.2 ⟨hs₀, h5⟩,
      fun s hs => hG s (mem_sdiff.1 hs).1, fun s hs k hk h6 => ?_⟩
    obtain ⟨hs, hsB⟩ := mem_sdiff.1 hs
    have h7 : seqSpan f Y s ∩ k ⊆ app π k := by
      by_contra h7
      obtain ⟨t, -, -, k', β, h8, h9, -⟩ := h4 s hs hsB _ (h0 hk)
        ⟨k, ∅, rfl, h6, fun h => (h7 h).elim⟩
      obtain ⟨rfl, -⟩ := opair_inj.1 h8
      exact h7 h9
    refine ⟨h7, fun β hβ => ?_⟩
    obtain ⟨t, h8, h9, k', β', h10, -, γ, hγ, h11, rfl⟩ := h4 s hs hsB (opair k β)
      (opair_mem_prod.2 ⟨hk, mem_union.2 (.inr ((mem_bigU (by prove_def)).2 ⟨k, hk, hβ⟩))⟩)
      ⟨k, β, rfl, h6, fun _ => hβ⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h10
    exact ⟨γ, hγ, h11, mem_sdiff.2 ⟨h8, h9⟩⟩

/-- The bounds `π k`, `k ∈ K`: the bound `π k` is `k`, or it is an element of `k` with a cofinal
sequence of length `ω`. -/
def IsBds (K π : V) : Prop :=
  ∀ k, k ∈ K → app π k = k ∨ (app π k ∈ k ∧ ∃ e, IsFunc e omega (app π k) ∧
    ∀ β, β ∈ app π k → ∃ n, n ∈ (omega : V) ∧ β ⊆ app e n)

/-- **Fixing one supremum.** Let `G` be a set of winning positions for the bounds `π`, let `κ ∈ K`
have the bound `π κ = κ`, and let `S ⊆ κ` be stationary. For some `δ ∈ S` a subset of `G` that
contains the given position `s₀` is a set of winning positions for the bounds that are obtained from
`π` with the value `δ` at `κ`. -/
theorem exists_commit (hf : IsFunc f (FinSeq Y) Y)
    (hK : ∀ k, k ∈ K → IsReg k ∧ omega ∈ k ∧ k ⊆ Y) (hπ : IsBds K π) (hG : IsWin f Y K π G)
    {s₀ κ S : V} (hs₀ : s₀ ∈ G) (hκ : κ ∈ K) (hπκ : app π κ = κ) (hS : StatO κ S) :
    ∃ δ π' G', δ ∈ S ∧ δ ∈ κ ∧ IsUpd K π κ δ π' ∧ G' ⊆ G ∧ s₀ ∈ G' ∧ IsWin f Y K π' G' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hκr, hωκ, hκY⟩ := hK κ hκ
  have hκO := hκr.1.1
  have h0κ : (∅ : V) ∈ κ := hκO.trans empty_mem_omega hωκ
  -- the losing positions for the bound `δ` at `κ`
  obtain ⟨P, -, hP⟩ := exists_fn (R := fun δ π' => IsUpd K π κ δ π') κ fun δ _ => exists_isUpd hκ δ
  obtain ⟨Q, -, hQ⟩ := exists_fn (R := fun δ q => ∃ B ρ, q = opair B ρ ∧ B ⊆ G ∧ s₀ ∈ B ∧
    (∀ s, s ∈ B → IsOrd (app ρ s)) ∧
      ∀ s, s ∈ B → ∃ k, k ∈ K ∧ k ∈ seqSpan f Y s ∧ LosesAt f Y G (app P δ) B ρ s k) (S ∩ κ)
    fun δ hδ => by
      obtain ⟨hδS, hδ⟩ := mem_inter.1 hδ
      rcases isWin_or_loses (f := f) (K := K) (π := app P δ) hG.1 s₀ hs₀ with ⟨G', h1, h2, h3⟩ | h
      · exact (hcon δ _ G' hδS hδ (hP δ hδ) h1 h2 h3).elim
      · obtain ⟨B, ρ, h⟩ := h
        exact ⟨_, B, ρ, rfl, h⟩
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun δ B => ∃ ρ, app Q δ = opair B ρ) (S ∩ κ) fun δ hδ => by
    obtain ⟨B, ρ, h, -⟩ := hQ δ hδ; exact ⟨B, ρ, h⟩
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun δ ρ => app Q δ = opair (app B δ) ρ) (S ∩ κ)
    fun δ hδ => hB δ hδ
  have hQ' : ∀ δ, δ ∈ S → δ ∈ κ → app B δ ⊆ G ∧ s₀ ∈ app B δ ∧
      (∀ s, s ∈ app B δ → IsOrd (app (app ρ δ) s)) ∧ ∀ s, s ∈ app B δ → ∃ k, k ∈ K ∧
        k ∈ seqSpan f Y s ∧ LosesAt f Y G (app P δ) (app B δ) (app ρ δ) s k := fun δ hδS hδ => by
    have h1 := mem_inter.2 ⟨hδS, hδ⟩
    obtain ⟨B', ρ', h2, h3⟩ := hQ δ h1
    obtain ⟨h4, h5⟩ := opair_inj.1 ((hρ δ h1).symm.trans h2)
    rw [h4, h5]; exact h3
  -- cofinal sequences in the bounds
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun k e => app π k ≠ k → IsFunc e omega (app π k) ∧
    ∀ β, β ∈ app π k → ∃ n, n ∈ (omega : V) ∧ β ⊆ app e n) K fun k hk => by
      rcases hπ k hk with h | ⟨-, e, h⟩
      · exact ⟨∅, fun h' => (h' h).elim⟩
      · exact ⟨e, fun _ => h⟩
  -- the answers
  obtain ⟨g, hg, hgR⟩ := exists_fn_snoc (nonempty_iff.2 ⟨_, hκY _ h0κ⟩) hG.1
    (R := fun s k z y => k ∈ K → k ∈ seqSpan f Y s →
      (k = κ → z ∈ κ → y ∈ κ ∧ z ⊆ y ∧ snoc s y ∈ G) ∧
      (κ ∈ k → app π k = k → y ∈ k ∧ snoc s y ∈ G ∧ ∀ δ, δ ∈ S → δ ∈ κ →
        LosesAt f Y G (app P δ) (app B δ) (app ρ δ) s k →
          snoc s y ∈ app B δ ∧ app (app ρ δ) (snoc s y) ∈ app (app ρ δ) s) ∧
      (κ ∈ k → app π k ≠ k → z ∈ (omega : V) →
        y ∈ app π k ∧ app (app C k) z ⊆ y ∧ snoc s y ∈ G)) (by prove_def)
    fun s hs k hkY z hzY => by
      by_cases hk : k ∈ K ∧ k ∈ seqSpan f Y s
      swap
      · exact ⟨z, hzY, fun h1 h2 => (hk ⟨h1, h2⟩).elim⟩
      obtain ⟨hk, hks⟩ := hk
      obtain ⟨hkr, hωk, hkY⟩ := hK k hk
      have hkO := hkr.1.1
      obtain ⟨-, h1⟩ := hG.2 s hs k hk hks
      rcases hkO.trichotomy hκO with h2 | rfl | h2
      · exact ⟨z, hzY, fun _ _ => ⟨fun h => (mem_irrefl _ (h ▸ h2)).elim,
          fun h => (mem_irrefl _ (hκO.trans h h2)).elim,
          fun h => (mem_irrefl _ (hκO.trans h h2)).elim⟩⟩
      · by_cases hz : z ∈ k
        · rw [hπκ] at h1
          obtain ⟨γ, h3, h4⟩ := h1 z hz
          exact ⟨γ, hkY _ h3, fun _ _ => ⟨fun _ _ => ⟨h3, h4⟩,
            fun h => (mem_irrefl _ h).elim, fun h => (mem_irrefl _ h).elim⟩⟩
        · exact ⟨z, hzY, fun _ _ => ⟨fun _ h => (hz h).elim,
            fun h => (mem_irrefl _ h).elim, fun h => (mem_irrefl _ h).elim⟩⟩
      · have hne : k ≠ κ := fun h => mem_irrefl _ (h ▸ h2)
        by_cases h3 : app π k = k
        · rw [h3] at h1
          obtain ⟨b, -, hb⟩ := exists_fn (R := fun δ β => β ∈ k ∧ (δ ∈ S →
            LosesAt f Y G (app P δ) (app B δ) (app ρ δ) s k → ∀ γ, γ ∈ k → β ⊆ γ →
              snoc s γ ∈ G → snoc s γ ∈ app B δ ∧
                app (app ρ δ) (snoc s γ) ∈ app (app ρ δ) s)) κ fun δ hδ => by
            by_cases h4 : LosesAt f Y G (app P δ) (app B δ) (app ρ δ) s k
            · obtain ⟨β, h5, h6⟩ := h4 (by
                rw [(hP δ hδ).2.2 k hk hne, h3]; exact fun z hz => (mem_inter.1 hz).2)
              rw [(hP δ hδ).2.2 k hk hne, h3] at h5 h6
              exact ⟨β, h5, fun _ _ => h6⟩
            · exact ⟨κ, h2, fun _ h => (h4 h).elim⟩
          obtain ⟨β, hβ, h4⟩ := exists_bound_of_mem_cof (F := app b) hkr.1
            (by rwa [hkr.cof_eq]) fun δ hδ => (hb δ hδ).1
          obtain ⟨γ, h5, h6, h7⟩ := h1 β hβ
          exact ⟨γ, hkY _ h5, fun _ _ => ⟨fun h => (hne h).elim, fun _ _ => ⟨h5, h7,
            fun δ hδS hδ h => (hb δ hδ).2 hδS h γ h5
              (Subset.trans ((hkO.mem hβ).1 _ (h4 δ hδ)) h6) h7⟩, fun _ h => (h h3).elim⟩⟩
        · obtain ⟨h4, h5⟩ := hC k hk h3
          by_cases hz : z ∈ (omega : V)
          · obtain ⟨γ, h6, h7⟩ := h1 _ (h4.app_mem hz)
            have h8 : app π k ⊆ k := by
              rcases hπ k hk with h | h
              · rw [h]; exact Subset.refl _
              · exact hkO.1 _ h.1
            exact ⟨γ, hkY _ (h8 _ h6), fun _ _ => ⟨fun h => (hne h).elim, fun _ h => (h3 h).elim,
              fun _ _ _ => ⟨h6, h7⟩⟩⟩
          · exact ⟨z, hzY, fun _ _ => ⟨fun h => (hne h).elim, fun _ h => (h3 h).elim,
              fun _ _ h => (hz h).elim⟩⟩
  -- a closed set `N` with `N ∩ κ = δ ∈ S`
  obtain ⟨m, hm, hs₀m⟩ := mem_FinSeq.1 (hG.1 s₀ hs₀)
  obtain ⟨h₁, hh₁, h₁c⟩ := exists_closedSeq_app (nonempty_iff.2 ⟨_, hκY _ h0κ⟩) hs₀m
  obtain ⟨h₂, hh₂, h₂c⟩ := exists_closedSeq_omega (Subset.trans (hκO.1 _ hωκ) hκY)
  obtain ⟨h₃, hh₃, h₃c⟩ := exists_closedSeq_and hh₁ hh₂
  obtain ⟨h₄, hh₄, h₄c⟩ := exists_closedSeq_and hf hg
  obtain ⟨h, hh, hc⟩ := exists_closedSeq_and hh₃ hh₄
  obtain ⟨e, he, hec⟩ := exists_closedSeq_lift (nonempty_iff.2 ⟨_, h0κ⟩) hκY hh
  obtain ⟨δ, hδS, hδ, hδe⟩ := exists_closedSeq_statO hκr hωκ hS he
  obtain ⟨N, hNY, hNh, hδN, hNκ, -⟩ := hec δ (hκO.1 _ hδ) hδe
  obtain ⟨h1, h2⟩ := hc N hNY hNh
  obtain ⟨hN1, hN2⟩ := h₃c N hNY h1
  obtain ⟨hNf, hNg⟩ := h₄c N hNY h2
  have hωN := h₂c N hNY hN2
  have hs₀N : s₀ ∈ FinSeq N := mem_FinSeq.2 ⟨m, hm, hs₀m.isFn.isFunc fun i hi =>
    h₁c N hNY hN1 i (hωN _ (isOrd_omega.trans hi hm)) hi⟩
  obtain ⟨hBG, hs₀B, hρO, hB'⟩ := hQ' δ hδS hδ
  -- a losing position in `N` with least rank
  obtain ⟨α, -, ⟨s, hsN, hsB, rfl⟩, hmin⟩ := (hρO _ hs₀B).exists_least
    (P := fun α => ∃ s, s ∈ FinSeq N ∧ s ∈ app B δ ∧ app (app ρ δ) s = α) ⟨s₀, hs₀N, hs₀B, rfl⟩
  have hfin : ∀ {γ}, γ ∈ N → snoc s γ ∈ app B δ ∧ app (app ρ δ) (snoc s γ) ∈ app (app ρ δ) s →
      False := fun hγ h => hmin _ h.2 ⟨_, snoc_mem_FinSeq hsN hγ, h.1, rfl⟩
  have hsG := hBG s hsB
  obtain ⟨k, hk, hks, hlose⟩ := hB' s hsB
  obtain ⟨hkr, hωk, hkY⟩ := hK k hk
  have hkO := hkr.1.1
  have hsub : seqSpan f Y s ⊆ N := seqHull_subset_of (ran_subset_of_mem_FinSeq hsN) hNY hNf
  have hkN := hsub k hks
  obtain ⟨h3, h4⟩ := hG.2 s hsG k hk hks
  have h5 : app π k ⊆ k := by
    rcases hπ k hk with h | h
    · rw [h]; exact Subset.refl _
    · exact hkO.1 _ h.1
  have h0N := hωN _ empty_mem_omega
  have hans := fun z (hz : z ∈ N) => hgR s hsG k (hNY k hkN) z (hNY z hz) hk hks
  have hansN := fun z (hz : z ∈ N) => hNg _ (snoc_mem_FinSeq (snoc_mem_FinSeq hsN hkN) hz)
  rcases hkO.trichotomy hκO with h6 | rfl | h6
  · have hne : k ≠ κ := fun h => mem_irrefl _ (h ▸ h6)
    have h7 : k ⊆ N := fun z hz => by
      have h8 : k ∈ δ := by rw [← hNκ]; exact mem_inter.2 ⟨hkN, h6⟩
      exact hδN z ((hκO.mem hδ).trans hz h8)
    rw [LosesAt, (hP δ hδ).2.2 k hk hne] at hlose
    obtain ⟨β, hβ, h8⟩ := hlose h3
    obtain ⟨γ, hγ, h9, h10⟩ := h4 β hβ
    exact hfin (h7 _ (h5 _ hγ)) (h8 γ hγ h9 h10)
  · rw [LosesAt, (hP δ hδ).2.1] at hlose
    obtain ⟨β, hβ, h8⟩ := hlose fun z hz => by
      rw [← hNκ]; exact mem_inter.2 ⟨hsub z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
    have hβN := hδN _ hβ
    obtain ⟨h9, h10, h11⟩ := (hans β hβN).1 rfl (hκO.trans hβ hδ)
    have h12 := hansN β hβN
    exact hfin h12 (h8 _ (by rw [← hNκ]; exact mem_inter.2 ⟨h12, h9⟩) h10 h11)
  · have hne : k ≠ κ := fun h => mem_irrefl _ (h ▸ h6)
    by_cases h7 : app π k = k
    · exact hfin (hansN ∅ h0N) (((hans ∅ h0N).2.1 h6 h7).2.2 δ hδS hδ hlose)
    · rw [LosesAt, (hP δ hδ).2.2 k hk hne] at hlose
      obtain ⟨β, hβ, h8⟩ := hlose h3
      obtain ⟨j, hj, h9⟩ := (hC k hk h7).2 β hβ
      obtain ⟨h10, h11, h12⟩ := (hans j (hωN j hj)).2.2 h6 h7 hj
      exact hfin (hansN j (hωN j hj)) (h8 _ h10 (Subset.trans h9 h11) h12)

/-- An ordinal of infinite cofinality is a limit ordinal. -/
theorem isLim_of_omega_subset_cof {α : V} (hα : IsOrd α) (hc : omega ⊆ cof α) : IsLim α := by
  rcases hα.cases with rfl | ⟨β, hβ, rfl⟩ | h
  · exact (notMem_empty _ (cof_subset hα _ (hc _ empty_mem_omega))).elim
  · have h1 : cof (succ β) ⊆ succ ∅ := cof_subset_of_cofinal (f := lam (succ ∅) fun _ => β)
      isOrd_empty.succ ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; simp)
      fun γ hγ => ⟨∅, by simp, by
        rw [app_lam (by simp)]; exact ((hα.mem hγ).mem_succ_iff hβ).1 hγ⟩
    exact (mem_irrefl _ (h1 _ (hc _ (succ_mem_omega empty_mem_omega)))).elim
  · exact h

/-- The task with the number `n = ⟨m, i, j, p⟩` at the position `s`: if the `i`-th element `k` of
the closure of `s ↾ m` is in `K`, then its bound `π k` is fixed, and `s'` has a value below `π k`
and above the `j`-th element of the cofinal sequence of `π k`. -/
def DoesTask (K E C s s' π n : V) : Prop :=
  ∀ m i j p, m ∈ (omega : V) → i ∈ (omega : V) → j ∈ (omega : V) → p ∈ (omega : V) →
    n = pr m (pr i (pr j p)) → m ⊆ dom s → app (app E (rst s m)) i ∈ K →
      app π (app (app E (rst s m)) i) ≠ app (app E (rst s m)) i ∧
      ∃ β, β ∈ app π (app (app E (rst s m)) i) ∧ β ∈ ran s' ∧
        app (app C (app π (app (app E (rst s m)) i))) j ⊆ β

@[defn] protected theorem DP.doesTask {f g h k l a b : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (ha : DT a) (hb : DT b) :
    DP fun c => DoesTask (f c) (g c) (h c) (k c) (l c) (a c) (b c) := by
  unfold DoesTask; prove_def

/-- The positions of the construction: `s` is a winning position for the bounds `π k`, which are `k`
or in `S k`. -/
def IsPos (f Y K S s π G : V) : Prop :=
  s ∈ G ∧ IsFunc π K Y ∧ (∀ k, k ∈ K → app π k = k ∨ app π k ∈ app S k) ∧ IsWin f Y K π G

@[defn] protected theorem DP.isPos {f g h k l a b : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (ha : DT a) (hb : DT b) :
    DP fun c => IsPos (f c) (g c) (h c) (k c) (l c) (a c) (b c) := by
  unfold IsPos; prove_def

theorem exists_doesTask (hf : IsFunc f (FinSeq Y) Y)
    (hK : ∀ k, k ∈ K → IsReg k ∧ omega ∈ k ∧ k ⊆ Y) {S E C : V}
    (hS : ∀ k, k ∈ K → StatO k (app S k) ∧ ∀ δ, δ ∈ app S k → δ ∈ k ∧ cof δ = omega)
    (hE : ∀ s, s ∈ FinSeq Y → ∀ i, i ∈ (omega : V) → app (app E s) i ∈ seqSpan f Y s)
    (hC : ∀ δ, δ ∈ Y → IsOrd δ → cof δ = omega → IsFunc (app C δ) omega δ ∧
      ∀ β, β ∈ δ → ∃ j, j ∈ (omega : V) ∧ β ⊆ app (app C δ) j) {s : V}
    (h : IsPos f Y K S s π G) (n : V) :
    ∃ s' π' G', IsPos f Y K S s' π' G' ∧ s ⊆ s' ∧
      (∀ k, k ∈ K → app π k ≠ k → app π' k = app π k) ∧ DoesTask K E C s s' π' n := by
  obtain ⟨hsG, hπf, hπS, hG⟩ := h
  have hsY := hG.1 s hsG
  by_cases h1 : ∃ m i j p, m ∈ (omega : V) ∧ i ∈ (omega : V) ∧ j ∈ (omega : V) ∧ p ∈ (omega : V) ∧
    n = pr m (pr i (pr j p)) ∧ m ⊆ dom s ∧ app (app E (rst s m)) i ∈ K
  swap
  · exact ⟨s, π, G, ⟨hsG, hπf, hπS, hG⟩, Subset.refl _, fun _ _ _ => rfl,
      fun m i j p hm hi hj hp h2 h3 h4 => (h1 ⟨m, i, j, p, hm, hi, hj, hp, h2, h3, h4⟩).elim⟩
  obtain ⟨m, i, j, p, hm, hi, hj, hp, rfl, hms, hk⟩ := h1
  obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hsY
  have hks : app (app E (rst s m)) i ∈ seqSpan f Y s := by
    refine seqHull_mono hf (fun z hz => ?_) (ran_subset_of_mem_FinSeq hsY) _
      (hE _ (mem_FinSeq.2 ⟨m, hm, hsf.rst hms⟩) i hi)
    obtain ⟨x, hx⟩ := mem_ran.1 hz
    exact mem_ran.2 ⟨x, (opair_mem_rst.1 hx).1⟩
  set k := app (app E (rst s m)) i with hkdef
  -- the bound of `k` is fixed
  obtain ⟨π', G', h2, h3, h4⟩ : ∃ π' G', IsPos f Y K S s π' G' ∧
      (∀ k, k ∈ K → app π k ≠ k → app π' k = app π k) ∧ app π' k ∈ app S k := by
    by_cases h2 : app π k = k
    · obtain ⟨δ, π', G', hδS, hδ, h3, -, h4, h5⟩ := exists_commit hf hK (fun l hl => by
        rcases hπS l hl with h | h
        · exact .inl h
        · obtain ⟨h3, h4⟩ := (hS l hl).2 _ h
          have h5 := (hK l hl).1.1.1
          exact .inr ⟨h3, _, hC _ ((hK l hl).2.2 _ h3) (h5.mem h3) h4⟩) hG hsG hk h2 (hS k hk).1
      have h6 : ∀ l, l ∈ K → app π' l = app π l ∨ (l = k ∧ app π' l = δ) := fun l hl => by
        by_cases h6 : l = k
        · exact .inr ⟨h6, h6 ▸ h3.2.1⟩
        · exact .inl (h3.2.2 l hl h6)
      refine ⟨π', G', ⟨h4, h3.1.isFunc fun l hl => ?_, fun l hl => ?_, h5⟩, fun l hl h7 => ?_, ?_⟩
      · rcases h6 l hl with h7 | ⟨-, h7⟩
        · rw [h7]; exact hπf.app_mem hl
        · rw [h7]; exact (hK k hk).2.2 _ hδ
      · rcases h6 l hl with h7 | ⟨h8, h7⟩
        · rw [h7]; exact hπS l hl
        · rw [h7, h8]; exact .inr hδS
      · rcases h6 l hl with h8 | ⟨h8, -⟩
        · exact h8
        · exact (h7 (h8 ▸ h2)).elim
      · rw [h3.2.1]; exact hδS
    · exact ⟨π, G, ⟨hsG, hπf, hπS, hG⟩, fun _ _ _ => rfl, (hπS k hk).resolve_left h2⟩
  obtain ⟨hsG', hπf', hπS', hG'⟩ := h2
  obtain ⟨h5, h6⟩ := (hS k hk).2 _ h4
  obtain ⟨hkr, -, hkY⟩ := hK k hk
  obtain ⟨h7, -⟩ := hC _ (hkY _ h5) (hkr.1.1.mem h5) h6
  obtain ⟨β, hβ, h8, h9⟩ := (hG'.2 s hsG' k hk hks).2 _ (h7.app_mem hj)
  refine ⟨snoc s β, π', G', ⟨h9, hπf', hπS', hG'⟩, fun z hz => mem_union.2 (.inl hz), h3,
    fun m' i' j' p' hm' hi' hj' hp' h10 _ _ => ?_⟩
  obtain ⟨rfl, h11⟩ := pr_inj hm (pr_mem hi (pr_mem hj hp)) hm' (pr_mem hi' (pr_mem hj' hp')) h10
  obtain ⟨rfl, h12⟩ := pr_inj hi (pr_mem hj hp) hi' (pr_mem hj' hp') h11
  obtain ⟨rfl, -⟩ := pr_inj hj hp hj' hp' h12
  rw [← hkdef]
  exact ⟨fun h => mem_irrefl k (by rwa [h] at h5), β, hβ, (ran_snoc_of_mem_FinSeq β hsY).2, h8⟩

/-- The step from the position `σ = (s, π, G)` to the position `σ'` with the task `n`. -/
def IsNext (K E C n σ σ' : V) : Prop :=
  ∃ s π G s' π' G', σ = opair s (opair π G) ∧ σ' = opair s' (opair π' G') ∧ s ⊆ s' ∧
    (∀ k, k ∈ K → app π k ≠ k → app π' k = app π k) ∧ DoesTask K E C s s' π' n

@[defn] protected theorem DP.isNext {f g h k l a : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (ha : DT a) :
    DP fun c => IsNext (f c) (g c) (h c) (k c) (l c) (a c) := by
  unfold IsNext; prove_def

/-- A sequence of positions in which each task is done. -/
theorem exists_positions (hf : IsFunc f (FinSeq Y) Y) (hKY : K ⊆ Y)
    (hK : ∀ k, k ∈ K → IsReg k ∧ omega ∈ k ∧ k ⊆ Y) {S E C : V}
    (hS : ∀ k, k ∈ K → StatO k (app S k) ∧ ∀ δ, δ ∈ app S k → δ ∈ k ∧ cof δ = omega)
    (hE : ∀ s, s ∈ FinSeq Y → ∀ i, i ∈ (omega : V) → app (app E s) i ∈ seqSpan f Y s)
    (hC : ∀ δ, δ ∈ Y → IsOrd δ → cof δ = omega → IsFunc (app C δ) omega δ ∧
      ∀ β, β ∈ δ → ∃ j, j ∈ (omega : V) ∧ β ⊆ app (app C δ) j) :
    ∃ s π : V, ∀ n, n ∈ (omega : V) → (∃ G, IsPos f Y K S (app s n) (app π n) G) ∧
      app s n ⊆ app s (succ n) ∧
      (∀ k, k ∈ K → app (app π n) k ≠ k → app (app π (succ n)) k = app (app π n) k) ∧
      DoesTask K E C (app s n) (app s (succ n)) (app π (succ n)) n := by
  obtain ⟨T, hT⟩ : ∃ T : V, ∀ σ, σ ∈ T ↔ ∃ s π G, σ = opair s (opair π G) ∧
      IsPos f Y K S s π G := by
    refine ⟨sep (prod (FinSeq Y) (prod (power (prod K Y)) (power (FinSeq Y)))) fun σ =>
      ∃ s π G, σ = opair s (opair π G) ∧ IsPos f Y K S s π G, fun σ => ?_⟩
    rw [mem_sep]
    refine and_iff_right_of_imp ?_
    rintro ⟨s, π, G, rfl, h⟩
    exact opair_mem_prod.2 ⟨h.2.2.2.1 _ h.1, opair_mem_prod.2 ⟨mem_power.2 h.2.1.1,
      mem_power.2 h.2.2.2.1⟩⟩
  have h0 : IsPos f Y K S ∅ (lam K fun k => k) (FinSeq Y) := by
    have h1 : ∀ {k}, k ∈ K → app (lam K fun k => k) k = k := fun hk => app_lam hk
    refine ⟨empty_mem_FinSeq Y, (isFn_lam K).isFunc fun k hk => (h1 hk).symm ▸ hKY k hk,
      fun k hk => .inl (h1 hk), Subset.refl _, fun s hs k hk _ => ?_⟩
    rw [h1 hk]
    exact ⟨fun z hz => (mem_inter.1 hz).2, fun β hβ =>
      ⟨β, hβ, Subset.refl _, snoc_mem_FinSeq hs ((hK k hk).2.2 _ hβ)⟩⟩
  obtain ⟨F, hF, -, hFs⟩ := exists_dc (S := T) (R := IsNext K E C) (by prove_def)
    ((hT _).2 ⟨_, _, _, rfl, h0⟩) fun n _ σ hσ => by
      obtain ⟨s, π, G, rfl, h1⟩ := (hT _).1 hσ
      obtain ⟨s', π', G', h2, h3⟩ := exists_doesTask hf hK hS hE hC h1 n
      exact ⟨_, (hT _).2 ⟨_, _, _, rfl, h2⟩, s, π, G, s', π', G', rfl, rfl, h3⟩
  obtain ⟨s, -, hs⟩ := exists_fn (R := fun n s => ∃ π G, app F n = opair s (opair π G) ∧
    IsPos f Y K S s π G) (omega : V) fun n hn => (hT _).1 (hF.app_mem hn)
  obtain ⟨π, -, hπ⟩ := exists_fn (R := fun n π => ∃ G, app F n = opair (app s n) (opair π G) ∧
    IsPos f Y K S (app s n) π G) (omega : V) hs
  refine ⟨s, π, fun n hn => ?_⟩
  obtain ⟨G, h1, h2⟩ := hπ n hn
  obtain ⟨G', h3, h4⟩ := hπ _ (succ_mem_omega hn)
  obtain ⟨s₁, π₁, G₁, s₂, π₂, G₂, h5, h6, h7⟩ := hFs n hn
  obtain ⟨rfl, h8⟩ := opair_inj.1 (h1.symm.trans h5)
  obtain ⟨rfl, -⟩ := opair_inj.1 h8
  obtain ⟨rfl, h9⟩ := opair_inj.1 (h3.symm.trans h6)
  obtain ⟨rfl, -⟩ := opair_inj.1 h9
  exact ⟨⟨G, h2⟩, h7⟩

theorem seqSpan_leC (hf : IsFunc f (FinSeq Y) Y) {s : V} (hs : s ∈ FinSeq Y) :
    seqSpan f Y s ≼ᶜ omega := by
  refine seqHull_leC hf (ran_subset_of_mem_FinSeq hs) isOrd_omega (Subset.refl _) ?_
  obtain ⟨hd, hs⟩ := mem_FinSeq_dom hs
  have h1 : repl (dom s) (app s) ≼ᶜ omega :=
    (repl_leC _).trans (leC_of_subset (isOrd_omega.1 _ hd))
  refine (leC_of_subset fun z hz => ?_).trans h1
  obtain ⟨i, hi⟩ := mem_ran.1 hz
  have h2 := (opair_mem_prod.1 (hs.1 _ hi)).1
  exact (mem_repl (by prove_def)).2 ⟨i, h2, (hs.opair_mem_iff h2).1 hi⟩

/-- **Mutual stationarity**, a theorem of Foreman and Magidor. Let `K ⊆ Y` be a set of regular
uncountable cardinals `k ⊆ Y`, and for `k ∈ K` let `S k` be a stationary subset of `k` whose
elements have cofinality `ω`. For each function `f : Y^{<ω} → Y` there is a countable set `X ⊆ Y`
that is closed under `f` such that `sup (X ∩ k) ∈ S k` for all `k ∈ K ∩ X`.

The set `X` is the union of the closures of an increasing sequence of positions. Each `k ∈ K` in one
of these closures is treated at infinitely many later steps: the supremum of `X ∩ k` is fixed as an
element of `S k` by `exists_commit`, and the later steps for `k` add ordinals that are cofinal in
it. -/
theorem exists_closedSeq_mutuallyStat (hf : IsFunc f (FinSeq Y) Y) (hKY : K ⊆ Y)
    (hK : ∀ k, k ∈ K → IsReg k ∧ omega ∈ k ∧ k ⊆ Y) {S : V}
    (hS : ∀ k, k ∈ K → StatO k (app S k) ∧ ∀ δ, δ ∈ app S k → δ ∈ k ∧ cof δ = omega) :
    ∃ X, X ⊆ Y ∧ ClosedSeq f X ∧ X ≼ᶜ omega ∧
      ∀ k, k ∈ K → k ∈ X → sUnion (X ∩ k) ∈ app S k := by
  have hrY : ∀ {s}, s ∈ FinSeq Y → ran s ⊆ Y := fun hs => ran_subset_of_mem_FinSeq hs
  have hcl : ∀ s, ClosedSeq f (seqSpan f Y s) := fun s => closedSeq_seqHull hf
  have hrω : ∀ {s}, s ∈ FinSeq Y → seqSpan f Y s ≼ᶜ omega := fun hs => seqSpan_leC hf hs
  -- enumerations of the closures and cofinal sequences
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun s e => (∀ i, i ∈ (omega : V) →
      app e i ∈ seqSpan f Y s) ∧ ∀ y, y ∈ seqSpan f Y s → ∃ i, i ∈ (omega : V) ∧ app e i = y)
    (FinSeq Y) fun s hs => by
      obtain ⟨e, -, h1, h2⟩ := exists_enum_omega (app f ∅) (hrω hs)
      exact ⟨e, fun i hi => (h1 i hi).elim id fun h => h ▸ app_empty_mem (hcl s), h2⟩
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun δ e => IsOrd δ → cof δ = omega → IsFunc e omega δ ∧
      ∀ β, β ∈ δ → ∃ j, j ∈ (omega : V) ∧ β ⊆ app e j) Y fun δ _ => by
    by_cases h : IsOrd δ ∧ cof δ = omega
    · obtain ⟨e, h1, h2⟩ := exists_cofinal h.1
      rw [h.2] at h1 h2
      exact ⟨e, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  obtain ⟨s, π, hsπ⟩ := exists_positions hf hKY hK hS (fun s hs => (hE s hs).1) hC
  have hsY : ∀ {n}, n ∈ (omega : V) → app s n ∈ FinSeq Y := fun hn => by
    obtain ⟨⟨G, h1, -, -, h2⟩, -⟩ := hsπ _ hn
    exact h2.1 _ h1
  -- the positions increase
  have hmono : ∀ i j, j ∈ (omega : V) → i ⊆ j → i ∈ (omega : V) → app s i ⊆ app s j ∧
      ∀ k, k ∈ K → app (app π i) k ≠ k → app (app π j) k = app (app π i) k := by
    intro i j hj hij hi
    refine omega_induction (P := fun j => i ⊆ j → app s i ⊆ app s j ∧
      ∀ k, k ∈ K → app (app π i) k ≠ k → app (app π j) k = app (app π i) k) (by prove_def)
      (fun h => ?_) (fun j hj ih h => ?_) hj hij
    · rw [show i = ∅ from eq_empty_iff.2 fun z hz => notMem_empty _ (h z hz)]
      exact ⟨Subset.refl _, fun _ _ _ => rfl⟩
    · rcases (isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega (succ_mem_omega hj)) |>.1 h
        with h1 | rfl
      · obtain ⟨h2, h3⟩ := ih (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hj)).1 h1)
        obtain ⟨-, h4, h5, -⟩ := hsπ j hj
        exact ⟨Subset.trans h2 h4, fun k hk hne => by
          rw [h5 k hk (by rw [h3 k hk hne]; exact hne), h3 k hk hne]⟩
      · exact ⟨Subset.refl _, fun _ _ _ => rfl⟩
  have hran : ∀ {s t : V}, s ⊆ t → ran s ⊆ ran t := fun h z hz => by
    obtain ⟨x, hx⟩ := mem_ran.1 hz
    exact mem_ran.2 ⟨x, h _ hx⟩
  have hspan : ∀ i j, j ∈ (omega : V) → i ⊆ j → i ∈ (omega : V) →
      seqSpan f Y (app s i) ⊆ seqSpan f Y (app s j) := fun i j hj hij hi =>
    seqHull_mono hf (hran (hmono i j hj hij hi).1) (hrY (hsY hj))
  have hmem : ∀ {z}, z ∈ bigU omega (fun n => seqSpan f Y (app s n)) ↔
      ∃ n, n ∈ (omega : V) ∧ z ∈ seqSpan f Y (app s n) := fun {z} => mem_bigU (by prove_def)
  refine ⟨bigU omega fun n => seqSpan f Y (app s n), fun z hz => ?_, fun t ht => ?_,
    bigU_leC_ord isOrd_omega (Subset.refl _) (.refl _) (by prove_def) fun n hn => hrω (hsY hn),
    fun k hk hkX => ?_⟩
  · obtain ⟨n, -, hz⟩ := hmem.1 hz
    exact seqHull_subset z hz
  · obtain ⟨n, hn, ht⟩ := exists_stage_of_FinSeq (by prove_def) (fun i j hj hij =>
      hspan i j hj ((isOrd_of_mem_omega hj).1 _ hij) (isOrd_omega.trans hij hj)) ht
    exact hmem.2 ⟨n, hn, hcl _ t ht⟩
  obtain ⟨n₀, hn₀, hkn⟩ := hmem.1 hkX
  obtain ⟨i, hi, hik⟩ := (hE _ (hsY hn₀)).2 k hkn
  obtain ⟨hm, hs₀⟩ := mem_FinSeq_dom (hsY hn₀)
  have hkr := (hK k hk).1
  -- the tasks for `k`
  have htask : ∀ j p, j ∈ (omega : V) → p ∈ (omega : V) → n₀ ⊆ p → ∃ n, n ∈ (omega : V) ∧ p ⊆ n ∧
      app (app π n) k ≠ k ∧ ∃ β, β ∈ app (app π n) k ∧ β ∈ ran (app s n) ∧
        app (app C (app (app π n) k)) j ⊆ β := fun j p hj hp hnp => by
    have h1 := pr_mem hi (pr_mem hj hp)
    have hn := pr_mem hm h1
    have hpn : p ∈ pr (dom (app s n₀)) (pr i (pr j p)) := (isOrd_of_mem_omega hn).trans
      ((isOrd_of_mem_omega h1).trans (mem_pr hj hp).2 (mem_pr hi (pr_mem hj hp)).2) (mem_pr hm h1).2
    have hpn' := (isOrd_of_mem_omega hn).1 _ hpn
    have h2 := (hmono _ _ hn (Subset.trans hnp hpn') hn₀).1
    obtain ⟨hd, hsn⟩ := mem_FinSeq_dom (hsY hn)
    have h3 : dom (app s n₀) ⊆ dom (app s (pr (dom (app s n₀)) (pr i (pr j p)))) := fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz
      exact mem_dom.2 ⟨y, h2 _ hy⟩
    have h4 : rst (app s (pr (dom (app s n₀)) (pr i (pr j p)))) (dom (app s n₀)) = app s n₀ :=
      (hsn.rst h3).ext hs₀ fun z hz => by
        rw [hsn.app_rst h3 hz]
        exact ((hsn.opair_mem_iff (h3 z hz)).1 (h2 _ (hs₀.opair_app_mem hz))).symm
    have h5 := (hsπ _ hn).2.2.2 _ i j p hm hi hj hp rfl h3
    rw [h4, hik] at h5
    exact ⟨_, succ_mem_omega hn, fun z hz => mem_succ.2 (.inl (hpn' z hz)), h5 hk⟩
  obtain ⟨n₁, hn₁, h1, hne, -⟩ := htask ∅ n₀ empty_mem_omega hn₀ (Subset.refl _)
  have hδS : app (app π n₁) k ∈ app S k := by
    obtain ⟨⟨G, -, -, h2, -⟩, -⟩ := hsπ n₁ hn₁
    exact (h2 k hk).resolve_left hne
  have hπ : ∀ n, n ∈ (omega : V) → n₁ ⊆ n → app (app π n) k = app (app π n₁) k := fun n hn h =>
    (hmono n₁ n hn h hn₁).2 k hk hne
  generalize app (app π n₁) k = δ at hδS hπ
  obtain ⟨hδk, hδc⟩ := (hS k hk).2 δ hδS
  have hδO := hkr.1.1.mem hδk
  have hδl := isLim_of_omega_subset_cof hδO (hδc ▸ Subset.refl _)
  have hδX : sUnion (bigU omega (fun n => seqSpan f Y (app s n)) ∩ k) = δ := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨β, hβ, hz⟩
      obtain ⟨hβ, hβk⟩ := mem_inter.1 hβ
      obtain ⟨n, hn, hβ⟩ := hmem.1 hβ
      -- a later position
      obtain ⟨n', hn', h2, h3⟩ : ∃ n', n' ∈ (omega : V) ∧ n ⊆ n' ∧ n₁ ⊆ n' := by
        rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hn₁) with h | h
        · exact ⟨n₁, hn₁, (isOrd_of_mem_omega hn₁).1 _ h, Subset.refl _⟩
        · exact ⟨n, hn, Subset.refl _, h⟩
      obtain ⟨⟨G, h4, -, -, h5⟩, -⟩ := hsπ n' hn'
      have h6 := (h5.2 _ h4 k hk (hspan n₀ n' hn' (Subset.trans h1 h3) hn₀ k hkn)).1 β
        (mem_inter.2 ⟨hspan n n' hn' h2 hn β hβ, hβk⟩)
      rw [hπ n' hn' h3] at h6
      exact hδO.trans hz h6
    · intro hz
      obtain ⟨j, hj, h2⟩ := (hC δ ((hK k hk).2.2 _ hδk) hδO hδc).2 _ (hδl.2.2 z hz)
      obtain ⟨n, hn, h3, -, β, h4, h5, h6⟩ := htask j n₁ hj hn₁ h1
      rw [hπ n hn h3] at h4 h6
      exact ⟨β, mem_inter.2 ⟨hmem.2 ⟨n, hn, subset_seqHull (hrY (hsY hn)) β h5⟩,
        hkr.1.1.trans h4 hδk⟩, h6 _ (h2 _ (mem_succ.2 (.inr rfl)))⟩
  rw [hδX]; exact hδS

end Larson2012
