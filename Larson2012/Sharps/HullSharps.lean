module

public import Larson2012.Sharps.CorrespondingIndiscernibles
public import Larson2012.Sharps.GenericSharps
public import Larson2012.Sharps.SharpTransfer
public import Larson2012.Sharps.StretchedHulls
public import SetModel.StationaryTower.HullPair

/-!
# Sharps in the collapse of a countable elementary submodel (Section 7)

Let `A` be a transitive model of ZFC in the model `N`, and `X` an elementary submodel of `A` that is
countable in `N` (`IsHull`). Let `c` be the transitive collapse of `X`. If `S ∈ X` is the theory of
remarkable indiscernibles for the set `A₀ ∈ X` of constants, in `A` and in `N`, then `c(S)` is the
theory for `c(A₀)` in `N` (`IsHull.isEMTheory`), although the collapse of `X` contains only
countably many ordinals. In particular the collapse of `ℝ^#` is the sharp of the collapse of `ℝ`
(`IsHull.isSharp`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- The set `x ∈ N` consists of the elements of the elementary submodel `X` of `A`, the countable
elements of `X` are subsets of `X`, and `c` is the transitive collapse of `X`. -/
structure IsHull {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A] [IsZF N] (i : EndEmb A N)
    (X : L.ElementarySubstructure A) (x : N) (c : EndEmb X N) : Prop where
  mem : ∀ {a}, i a ∈ x ↔ a ∈ X
  of_mem : ∀ u, u ∈ x → ∃ a, u = i a
  sub : ∀ {a b : A}, a ∈ X → a ≼ᶜ omega → b ∈ a → b ∈ X
  apply : ∀ z : X, c z = col x (i z)

theorem _root_.SetModel.HullPair.isHull_x {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A]
    [IsZF N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l) : IsHull i P.X P.x P.cX :=
  ⟨P.mem_x, P.of_mem_x, P.sub_of_ctbl, P.cX_apply⟩

theorem _root_.SetModel.HullPair.isHull_y {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A]
    [IsZF N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l) : IsHull i P.Y P.y P.cY :=
  ⟨P.mem_y, P.of_mem_y, P.sub_of_ctbl', P.cY_apply⟩

/-- An elementary submodel contains a solution of a uniformly definable property with parameters in
the submodel, if there is one. -/
theorem exists_mem_of_up {A : Type u} [L.Structure A] [IsZF A] {X : L.ElementarySubstructure A}
    {P : ∀ B : ZModel.{u}, B → B → B → B → B → Prop}
    (hP : UP fun B (v : Fin 5 → B) => P B (v 0) (v 1) (v 2) (v 3) (v 4)) {a b c d : A} (ha : a ∈ X)
    (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (h : ∃ y, P ⟨A⟩ a b c d y) :
    ∃ y, y ∈ X ∧ P ⟨A⟩ a b c d y := by
  have h1 : UP fun B (v : Fin 4 → B) => ∃ y, P B (v 0) (v 1) (v 2) (v 3) y := UP.ex hP
  obtain ⟨y, hy⟩ := (h1.map_iff (Sub.inc X) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]).1 h
  exact ⟨y, y.property,
    (hP.map_iff (Sub.inc X) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, y]).2 hy⟩

/-- The coordinates of a pair in an elementary submodel belong to it. -/
theorem mem_of_opair_mem {A : Type u} [L.Structure A] [IsZF A] {X : L.ElementarySubstructure A}
    {a b : A} (h : opair a b ∈ X) : a ∈ X ∧ b ∈ X := by
  have h1 := UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) X ![opair a b] fun j => by
    fin_cases j; exact h
  have h2 := UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) X ![opair a b] fun j => by
    fin_cases j; exact h
  exact ⟨pfst_opair a b ▸ h1, psnd_opair a b ▸ h2⟩

/-- A finite sequence of elements of `A` and natural numbers has only natural numbers below some
`N < ω`. -/
theorem exists_nat_bound {V : Type u} [L.Structure V] [IsZF V] {A p : V}
    (hp : p ∈ FinSeq (A ∪ omega)) : ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N) := by
  refine FinSeq_induction_mem (Q := fun p => ∃ N, N ∈ (omega : V) ∧ p ∈ FinSeq (A ∪ N))
    ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s a _ ha ⟨N, hN, hs⟩ => ?_) hp
  rcases mem_union.1 ha with ha | ha
  · exact ⟨N, hN, snoc_mem_FinSeq hs (mem_union.2 (.inl ha))⟩
  · obtain ⟨K, hK, hNK, haK⟩ : ∃ K, K ∈ (omega : V) ∧ N ⊆ K ∧ a ∈ K := by
      rcases (isOrd_of_mem_omega hN).mem_or_subset (isOrd_of_mem_omega (succ_mem_omega ha))
        with h | h
      · exact ⟨_, succ_mem_omega ha, (isOrd_of_mem_omega (succ_mem_omega ha)).1 _ h,
          mem_succ.2 (.inr rfl)⟩
      · exact ⟨N, hN, Subset.refl _, h a (mem_succ.2 (.inr rfl))⟩
    exact ⟨K, hK, snoc_mem_FinSeq (FinSeq_mono (fun z hz => mem_union.2
      ((mem_union.1 hz).imp id (hNK z))) _ hs) (mem_union.2 (.inr haK))⟩

namespace IsHull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZF N] {i : EndEmb A N}
  {X : L.ElementarySubstructure A} {x : N} {c : EndEmb X N} (h : IsHull i X x c)

include h

theorem omega_mem {n : A} (hn : n ∈ (omega : A)) : n ∈ X :=
  h.sub (UT.mem_sub (f := fun _ _ => omega) (by prove_up) X ![] fun i => i.elim0) (.refl _) hn

theorem Vs_omega_mem {n : A} (hn : n ∈ Vs (omega : A)) : n ∈ X :=
  h.sub (UT.mem_sub (f := fun _ _ => Vs omega) (by prove_up) X ![] fun i => i.elim0)
    Vs_omega_leC hn

/-- The collapse of `X` does not move the hereditarily finite sets. -/
theorem apply_eq_self {z : X} (hz : (z : A) ∈ Vs (omega : A)) : c z = i z := by
  rw [h.apply]
  refine col_eq_self (isTrans_Vs isOrd_omega) (fun w hw => ?_) (isTrans_Vs isOrd_omega _
    (i.map_Vs_omega ▸ i.mem_iff.2 hz))
  rw [← i.map_Vs_omega] at hw
  obtain ⟨w, hw', rfl⟩ := i.mem_map.1 hw
  exact h.mem.2 (h.Vs_omega_mem hw')

/-- The finite sequences of elements of `x` belong to `x`. -/
theorem FinSeq_mem {s : N} (hs : s ∈ FinSeq x) : s ∈ x := by
  refine FinSeq_induction_mem (Q := fun s => s ∈ x) ?_ (fun s w _ hw hs => ?_) hs
  · rw [← i.map_empty, h.mem]
    exact UT.mem_sub (f := fun _ _ => ∅) (by prove_up) X ![] fun i => i.elim0
  · obtain ⟨s, rfl⟩ := h.of_mem s hs
    obtain ⟨w, rfl⟩ := h.of_mem w hw
    rw [← i.map_snoc, h.mem]
    exact UT.mem_sub (f := fun _ c => snoc (c 0) (c 1)) (by prove_up) X ![s, w] fun i => by
      fin_cases i <;> [exact h.mem.1 hs; exact h.mem.1 hw]

/-- The entries of a finite sequence in `X` belong to `X`. -/
theorem app_mem {s k : A} (hs : s ∈ X) (hk : k ∈ (omega : A)) : app s k ∈ X :=
  UT.mem_sub (f := fun _ c => app (c 0) (c 1)) (by prove_up) X ![s, k] fun i => by
    fin_cases i <;> [exact hs; exact h.omega_mem hk]

/-- The trace of `X` on a model `L_β(A₀) ∈ X` is an elementary submodel. -/
theorem mem_Sat_inter_iff {M : A} (hM : M ∈ X) : ∀ c, c ∈ Vs (omega : N) → ∀ s, s ∈ FinSeq (x ∩ i M) →
    (s ∈ Sat (x ∩ i M) c ↔ s ∈ Sat (i M) c) := by
  refine mem_Sat_iff_of_witness (fun z hz => (mem_inter.1 hz).2) fun c hc s hs ⟨y, hy, hy'⟩ => ?_
  have hsx := h.FinSeq_mem (FinSeq_mono (fun z hz => (mem_inter.1 hz).1) _ hs)
  obtain ⟨s, rfl⟩ := h.of_mem s hsx
  rw [← i.map_Vs_omega] at hc
  obtain ⟨c, hc', rfl⟩ := i.mem_map.1 hc
  obtain ⟨y, hy1, rfl⟩ := i.mem_map.1 hy
  rw [← i.map_snoc, ← i.map_Sat, i.mem_iff] at hy'
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_of_up (X := X) (P := fun _ M s c _ y =>
    y ∈ M ∧ snoc s y ∉ Sat M c) (by prove_up) hM (h.mem.1 hsx) (h.Vs_omega_mem hc')
      (h.Vs_omega_mem hc') ⟨y, hy1, hy'⟩
  refine ⟨i z, mem_inter.2 ⟨h.mem.2 hz, i.mem_iff.2 hz1⟩, ?_⟩
  rw [← i.map_snoc, ← i.map_Sat, i.mem_iff]; exact hz2

variable {A₀ S : A} (hA : A₀ ∈ X) (hB : ∀ a, a ∈ A₀ → a ∉ (omega : A))
include hA hB

/-- The elements of the trace of `X` on a model `L_β(A₀) ∈ X` are definable from finitely many
elements of `X ∩ A₀` and indiscernibles. -/
theorem inter_eq_dhull {β I φ : A} (hF : IsFrame A₀ S omega β I φ) (hβ : β ∈ X) (hI : I ∈ X)
    (hφ : φ ∈ X) : x ∩ i (Lv A₀ β) = dhull (i (Lv A₀ β)) ((i A₀ ∩ x) ∪ i I) := by
  have hL : Lv A₀ β ∈ X := UT.mem_sub (f := fun _ c => Lv (c 0) (c 1)) (by prove_up) X ![A₀, β]
    fun j => by fin_cases j <;> [exact hA; exact hβ]
  refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨hyx, hyL⟩ := mem_inter.1 hy
    obtain ⟨y, hyL', rfl⟩ := i.mem_map.1 hyL
    have hyX := h.mem.1 hyx
    obtain ⟨w, hw, d, s, rfl, hd, hs, hds⟩ := exists_mem_of_up (X := X)
      (P := fun B A₀ I M y w => ∃ d s, w = opair d s ∧ d ∈ Vs (omega : B) ∧
        s ∈ FinSeq (A₀ ∪ I) ∧ DefBy M d s y) (by unfold DefBy; prove_up) hA hI hL hyX (by
          obtain ⟨d, s, h1, h2, h3⟩ := hF.1.exists_defBy hB hyL'
          exact ⟨_, d, s, rfl, h1, h2, h3⟩)
    obtain ⟨-, hsX⟩ := mem_of_opair_mem hw
    refine mem_dhull.2 ⟨i d, i s, i.map_Vs_omega ▸ i.mem_iff.2 hd, ?_, i.defBy_iff.2 hds⟩
    obtain ⟨hdω, hs1⟩ := mem_FinSeq_dom hs
    refine mem_FinSeq_of_isFunc (k := i (dom s)) (i.map_omega ▸ i.mem_iff.2 hdω)
      ((i.isFn_iff.2 hs1.isFn).isFunc fun k hk => ?_)
    obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
    rw [← i.map_app]
    refine mem_union.2 ((mem_union.1 (hs1.app_mem hk')).imp (fun h1 => ?_) i.mem_iff.2)
    exact mem_inter.2 ⟨i.mem_iff.2 h1, h.mem.2 (h.app_mem hsX (mem_omega_subset hdω _ hk'))⟩
  · obtain ⟨d, s, hd, hs, hds⟩ := mem_dhull.1 hy
    have hsx : s ∈ x := h.FinSeq_mem (FinSeq_mono (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact (mem_inter.1 hz).2
      · obtain ⟨ι, hι, rfl⟩ := i.mem_map.1 hz
        obtain ⟨k, hk, rfl⟩ := hF.2.2.2 ι hι
        exact h.mem.2 (h.app_mem hφ hk)) _ hs)
    obtain ⟨s, rfl⟩ := h.of_mem s hsx
    rw [← i.map_Vs_omega] at hd
    obtain ⟨d, hd', rfl⟩ := i.mem_map.1 hd
    obtain ⟨y, hyL, rfl⟩ := i.mem_map.1 hds.1
    have hds' := i.defBy_iff.1 hds
    obtain ⟨z, hz, h1⟩ := exists_mem_of_up (X := X) (P := fun _ M d s _ y => DefBy M d s y)
      (by unfold DefBy; prove_up) hL (h.Vs_omega_mem hd') (h.mem.1 hsx) hL ⟨y, hds'⟩
    rw [hds'.unique h1]
    exact mem_inter.2 ⟨h.mem.2 hz, i.mem_iff.2 h1.1⟩

/-- **The trace of `X` on a model of the theory `S` with indiscernibles of type `ω`.** -/
theorem exists_isTrace (hS : S ∈ X) (hE : IsEMTheory A₀ S) :
    ∃ β I φ, IsTrace x (i A₀) (i S) (i β) (i I) (i φ) := by
  -- the submodel contains such a model
  obtain ⟨w, hw, β, I, φ, rfl, hF⟩ := exists_mem_of_up (X := X) (P := fun _ A₀ S _ _ w =>
    ∃ β I φ, w = opair (opair β I) φ ∧ IsFrame A₀ S omega β I φ)
    (by unfold IsFrame; prove_up) hA hS hA hA (by
        obtain ⟨β, I, hEM, hI⟩ := hE.2 omega isOrd_omega
        obtain ⟨φ, hφ⟩ := hEM.exists_isFrame (D := omega) (fun a ha => isOrd_of_mem_omega ha)
          (hI.trans (ot_of_isOrd isOrd_omega).symm)
        exact ⟨_, β, I, φ, rfl, hφ⟩)
  obtain ⟨hp1, hφ⟩ := mem_of_opair_mem hw
  obtain ⟨hβ, hI⟩ := mem_of_opair_mem hp1
  have hL : Lv A₀ β ∈ X := UT.mem_sub (f := fun _ c => Lv (c 0) (c 1)) (by prove_up) X ![A₀, β]
    fun j => by fin_cases j <;> [exact hA; exact hβ]
  refine ⟨β, I, φ, ⟨?_, ?_, ?_, h.mem.2 hA⟩⟩
  · -- the enumeration of the indiscernibles
    refine ⟨i.isEM_iff.2 hF.1, i.map_omega ▸ i.isFunc_iff.2 hF.2.1, fun ξ η hξ hη => ?_,
      fun ι hι => ?_⟩
    · obtain ⟨ξ, hξ', rfl⟩ := i.exists_omega hξ
      obtain ⟨η, hη', rfl⟩ := i.exists_omega hη
      rw [← i.map_app, ← i.map_app, i.mem_iff, i.mem_iff]; exact hF.2.2.1 ξ η hξ' hη'
    · obtain ⟨ι, hι', rfl⟩ := i.mem_map.1 hι
      obtain ⟨ξ, hξ, rfl⟩ := hF.2.2.2 ι hι'
      exact ⟨i ξ, i.map_omega ▸ i.mem_iff.2 hξ, (i.map_app _ _).symm⟩
  · rw [← i.map_Lv]; exact h.mem_Sat_inter_iff hL
  · rw [← i.map_Lv]; exact h.inter_eq_dhull hA hB hF hβ hI hφ

end IsHull

namespace IsHull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {X : L.ElementarySubstructure A} {x : N} {c : EndEmb X N} (h : IsHull i X x c) {A₀ S : A}
  (hA : A₀ ∈ X) (hB : ∀ a, a ∈ A₀ → a ∉ (omega : A)) (hS : S ∈ X) (hE : IsEMTheory A₀ S)
  (hB' : IsBase (i A₀)) (hE' : IsEMTheory (i A₀) (i S))
include h hB hS hE hB' hE'

/-- **The models of the collapse of `S`.** For each ordinal `α` of `N` there is a model of the theory
`S` in `N` with remarkable indiscernibles whose hull has a collapse `L_γ(c(A₀))` with `γ ≥ α`. -/
theorem exists_isImageOf {α : N} (hα : IsOrd α) :
    ∃ β I γ I' ρ, IsImageOf (i A₀) β I (c ⟨A₀, hA⟩) γ I' ρ ∧ IsRem (i A₀) β I ∧
      emTh (i A₀) β I = i S ∧ IsLim (ot I) ∧ α ⊆ γ ∧ α ⊆ ot I' ∧
        ∀ z : X, (z : A) ∈ A₀ ∨ (z : A) ∈ Vs (omega : A) ∨ (z : A) = A₀ → opair (i z) (c z) ∈ ρ := by
  -- a model with sufficiently many indiscernibles
  obtain ⟨κ, hκ, hωκ, hακ⟩ : ∃ κ : N, IsCard κ ∧ omega ∈ κ ∧ α ⊆ κ :=
    ⟨csucc (omega ∪ α), isCard_csucc _, mem_csucc.2 ⟨isOrd_omega, leC_of_subset fun z hz =>
      mem_union.2 (.inl hz)⟩, fun ξ hξ => mem_csucc.2 ⟨hα.mem hξ, leC_of_subset fun z hz =>
        mem_union.2 (.inr (hα.1 _ hξ _ hz))⟩⟩
  obtain ⟨β, I, hEM, hI⟩ := hE'.2 κ hκ.1
  have hNM := hB'.notMem
  obtain ⟨hl, hL⟩ := hEM.exists_limit_index hκ hωκ hI
  have hR := hEM.isRem hNM hl hL
  obtain ⟨β₀, I₀, φ₀, hT⟩ := h.exists_isTrace hA hB hS hE
  obtain ⟨γ, ρ, hγ, hZγ, hC, h1, h2, h3⟩ := hT.exists_collapse hEM hNM hB' hl
  have hcA : col x (i A₀) = c ⟨A₀, hA⟩ := (h.apply ⟨A₀, hA⟩).symm
  rw [hcA] at hZγ hC h2
  have h4 : ∀ z : X, (z : A) ∈ A₀ ∨ (z : A) ∈ Vs (omega : A) ∨ (z : A) = A₀ →
      opair (i z) (c z) ∈ ρ := fun z hz => by
    rw [h.apply]
    refine h3 _ ?_ (h.mem.2 z.property)
    rcases hz with hz | hz | hz
    exacts [.inl (i.mem_iff.2 hz), .inr (.inl (i.map_Vs_omega ▸ i.mem_iff.2 hz)),
      .inr (.inr (congrArg i hz))]
  obtain ⟨I', hI'⟩ : ∃ I', ∀ y, y ∈ I' ↔ y ∈ Lv (c ⟨A₀, hA⟩) γ ∧ ∃ ι, ι ∈ I ∧ opair ι y ∈ ρ :=
    ⟨sep _ fun y => ∃ ι, ι ∈ I ∧ opair ι y ∈ ρ, fun y => mem_sep (by prove_def)⟩
  have hIm : IsImageOf (i A₀) β I (c ⟨A₀, hA⟩) γ I' ρ := by
    refine ⟨hC, hEM.isOrd, hγ, hEM.isZF, hZγ, fun y hy => ?_, fun y hy => ?_, hNM, fun y hy => ?_,
      fun ι hι => ?_, fun y hy => ((hI' y).1 hy).2⟩
    · obtain ⟨z, -, hz⟩ := h2 y hy; exact ⟨z, hz⟩
    · obtain ⟨z, hz, rfl⟩ := c.mem_map.1 hy
      exact ⟨i z, i.mem_iff.2 (Sub.coe_mem.2 hz), h4 z (.inl (Sub.coe_mem.2 hz))⟩
    · obtain ⟨z, hz, rfl⟩ := c.mem_map.1 hy
      intro hzω
      rw [← c.map_omega, c.mem_iff] at hzω
      exact hB _ (Sub.coe_mem.2 hz) ((UP.map_iff (P := fun B (v : Fin 1 → B) => v 0 ∈ (omega : B)) (by prove_up)
        (Sub.inc X) ![z]).2 hzω)
    · obtain ⟨y, hy⟩ := h1 ι (subset_dhull hEM.gens_subset _ (mem_union.2 (.inr hι)))
      exact ⟨y, (hI' y).2 ⟨hC.snd_mem hy, ι, hι, hy⟩, hy⟩
  have h5 : ot I' = κ := (hIm.ot_eq hEM.subset).trans hI
  exact ⟨β, I, γ, I', ρ, hIm, hR, hEM.emTh_eq hNM hl hL hE'.1, hl,
    Subset.trans hακ (h5 ▸ ot_subset_ord hγ (hIm.isRem hR).subset), h5 ▸ hακ, h4⟩

/-- **The collapse of the theory `S`** is a theory with models `Γ(S', α)` for all ordinals `α` of
`N`. -/
theorem isEMTheory (hB₁ : IsBase (c ⟨A₀, hA⟩)) : IsEMTheory (c ⟨A₀, hA⟩) (c ⟨S, hS⟩) := by
  obtain ⟨β, I, γ, I', ρ, hI, hR, hth, hl, -, hα, h1⟩ :=
    h.exists_isImageOf hA hB hS hE hB' hE' (isOrd_csucc (omega : N))
  have hR' := hI.isRem hR
  have h2 := hR'.isEMTheory hI.isOrd' (dc_of_choice N) hB₁ hI.isZF' fun δ hδ hδω =>
    Subset.trans ((isOrd_csucc _).1 _ (mem_csucc.2 ⟨hδ, hδω⟩)) hα
  suffices h3 : emTh (c ⟨A₀, hA⟩) γ I' = c ⟨S, hS⟩ from h3 ▸ h2
  have hSX : (⟨S, hS⟩ : X) ⊆ sentences ⟨A₀, hA⟩ :=
    (UP.map_iff (P := fun _ v => v 0 ⊆ sentences (v 1)) (by prove_up) (Sub.inc X)
      ![⟨S, hS⟩, ⟨A₀, hA⟩]).1 hE.1
  have h3 : ∀ z, z ∈ sentences (c ⟨A₀, hA⟩) →
      (z ∈ emTh (c ⟨A₀, hA⟩) γ I' ↔ z ∈ c ⟨S, hS⟩) := fun z hz => by
    rw [← c.map_sentences] at hz
    obtain ⟨z, hz', rfl⟩ := c.mem_map.1 hz
    have hzA : (z : A) ∈ sentences A₀ := (UP.map_iff (P := fun _ v => v 0 ∈ sentences (v 1))
      (by prove_up) (Sub.inc X) ![z, ⟨A₀, hA⟩]).2 hz'
    obtain ⟨d, p, hd, hp, hz1⟩ := mem_prod.1 hzA
    obtain ⟨hdX, hpX⟩ := mem_of_opair_mem (hz1 ▸ z.property)
    obtain ⟨N, hN, hpN⟩ := exists_nat_bound hp
    have hNX := h.omega_mem hN
    have hzc : c z = opair (c ⟨d, hdX⟩) (c ⟨p, hpX⟩) := by
      rw [← c.map_opair]
      exact congrArg c (Subtype.ext (hz1.trans (UT.map_eq (f := fun _ v => opair (v 0) (v 1))
        (by prove_up) (Sub.inc X) ![⟨d, hdX⟩, ⟨p, hpX⟩]).symm))
    have hNc : c ⟨N, hNX⟩ = i N := h.apply_eq_self (mem_Vs_omega_of_mem_omega hN)
    have hdc : c ⟨d, hdX⟩ = i d := h.apply_eq_self hd
    -- the assignments for the two models correspond
    have hsame : SameConst (i A₀) (c ⟨A₀, hA⟩) (i N) ρ (i p) (c ⟨p, hpX⟩) := by
      obtain ⟨hdω, hp1⟩ := mem_FinSeq_dom hpN
      have hdX' := h.omega_mem hdω
      have h4 : dom (c ⟨p, hpX⟩) = i (dom p) := by
        rw [← h.apply_eq_self (z := ⟨dom p, hdX'⟩) (mem_Vs_omega_of_mem_omega hdω), ← c.map_dom]
        exact congrArg c (Subtype.ext (UT.map_eq (f := fun _ v => dom (v 0)) (by prove_up)
          (Sub.inc X) ![⟨p, hpX⟩]))
      have h5 : ∀ k (hk : k ∈ dom p), app (i p) (i k) = i (app p k) ∧ app (c ⟨p, hpX⟩) (i k) =
          c ⟨app p k, h.app_mem hpX (mem_omega_subset hdω _ hk)⟩ := fun k hk => by
        have hk' := mem_omega_subset hdω _ hk
        refine ⟨(i.map_app _ _).symm, ?_⟩
        rw [← h.apply_eq_self (z := ⟨k, h.omega_mem hk'⟩) (mem_Vs_omega_of_mem_omega hk'),
          ← c.map_app]
        exact congrArg c (Subtype.ext (UT.map_eq (f := fun _ v => app (v 0) (v 1)) (by prove_up)
          (Sub.inc X) ![⟨p, hpX⟩, ⟨k, h.omega_mem hk'⟩]))
      have h6 : ∀ k (hk : k ∈ dom p), (app (i p) (i k) ∈ i N ∧
          app (i p) (i k) = app (c ⟨p, hpX⟩) (i k)) ∨ (app (i p) (i k) ∈ i A₀ ∧
            app (c ⟨p, hpX⟩) (i k) ∈ c ⟨A₀, hA⟩ ∧
              opair (app (i p) (i k)) (app (c ⟨p, hpX⟩) (i k)) ∈ ρ) := fun k hk => by
        have h8 := h.app_mem hpX (mem_omega_subset hdω _ hk)
        rw [(h5 k hk).1, (h5 k hk).2]
        rcases mem_union.1 (hp1.app_mem hk) with h7 | h7
        · exact .inr ⟨i.mem_iff.2 h7, c.mem_iff.2 (Sub.coe_mem.1 h7), h1 ⟨_, h8⟩ (.inl h7)⟩
        · exact .inl ⟨i.mem_iff.2 h7, (h.apply_eq_self (z := ⟨_, h8⟩)
            (mem_Vs_omega_of_mem_omega (mem_omega_subset hN _ h7))).symm⟩
      refine ⟨?_, ?_, by rw [h4, ← i.map_dom], fun k hk => ?_⟩
      · rw [← i.map_union, ← i.map_FinSeq]; exact i.mem_iff.2 hpN
      · have h7 : IsFn (c ⟨p, hpX⟩) (dom (c ⟨p, hpX⟩)) := by
          have h8 : IsFn (⟨p, hpX⟩ : X) ⟨dom p, hdX'⟩ := (UP.map_iff (P := fun _ v =>
            IsFn (v 0) (v 1)) (by prove_up) (Sub.inc X) ![⟨p, hpX⟩, ⟨dom p, hdX'⟩]).1 hp1.isFn
          have h9 := c.isFn_iff.2 h8
          rwa [h.apply_eq_self (z := ⟨dom p, hdX'⟩) (mem_Vs_omega_of_mem_omega hdω), ← h4] at h9
        refine mem_FinSeq_of_isFunc (k := i (dom p)) (i.map_omega ▸ i.mem_iff.2 hdω)
          (h4 ▸ h7.isFunc fun k hk => ?_)
        rw [h4] at hk
        obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
        exact mem_union.2 ((h6 k hk').elim (fun h => .inr (h.2 ▸ h.1)) fun h => .inl h.2.1)
      · rw [h4] at hk
        obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
        exact h6 k hk'
    have hNω : i N ∈ omega := i.map_omega ▸ i.mem_iff.2 hN
    obtain ⟨e, he, -⟩ := (isIncr_empty I).exists_extend (fun a ha => hI.isOrd.mem (hR.subset a ha))
      hl empty_mem_omega hNω fun z hz => (notMem_empty z hz).elim
    rw [hzc, hdc, hI.opair_mem_emTh_iff hR hNω he (i.map_Vs_omega ▸ i.mem_iff.2 hd) hsame, hth,
      ← i.map_opair, i.mem_iff, ← hdc, ← hzc, c.mem_iff, ← hz1]
    exact Sub.coe_mem (y := ⟨S, hS⟩)
  exact ext fun z => ⟨fun hz => (h3 z (emTh_subset _ _ _ z hz)).1 hz, fun hz =>
    (h3 z (c.map_sentences _ ▸ c.subset_iff.2 hSX z hz)).2 hz⟩

/-- The collapse of a set `A₀` as in `IsPowBase` has the same property. -/
theorem isPowBase {v : A} (hv : v ∈ X) (hP : IsPowBase A₀ v) (hP' : IsPowBase (i A₀) (i v)) :
    IsPowBase (c ⟨A₀, hA⟩) (c ⟨v, hv⟩) where
  trans := (EndEmb.isTrans_iff _).2 ((UP.map_iff (P := fun _ v => IsTrans (v 0)) (by prove_up)
    (Sub.inc X) ![⟨v, hv⟩]).1 hP.trans)
  omega_subset := c.map_omega ▸ c.subset_iff.2 ((UP.map_iff (P := fun B v => (omega : B) ⊆ v 0)
    (by prove_up) (Sub.inc X) ![⟨v, hv⟩]).1 hP.omega_subset)
  self_mem := c.mem_iff.2 (Sub.coe_mem.1 hP.self_mem)
  mem_iff α y hα hy := by
    obtain ⟨β, I, γ, I', ρ, hI, -, -, -, hαγ, -, h1⟩ := h.exists_isImageOf hA hB hS hE hB' hE' hα
    have := hI.isZF.isZF
    have := hI.isZF'.isZF
    have hy := SetModel.Lv_mono hαγ y hy
    obtain ⟨w, hw⟩ := hI.onto y hy
    have h2 := h1 ⟨A₀, hA⟩ (.inr (.inr rfl))
    have h3 := h1 ⟨v, hv⟩ (.inl hP.self_mem)
    have h4 : y ∈ (omega : N) ↔ w ∈ (omega : N) := by
      have h5 : ∀ n, n ∈ (omega : N) → opair n n ∈ ρ := fun n hn => by
        obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
        have h6 := mem_Vs_omega_of_mem_omega hn'
        have h7 := h1 ⟨n, h.omega_mem hn'⟩ (.inr (.inl h6))
        rwa [h.apply_eq_self h6] at h7
      exact ⟨fun h6 => (hI.cor.eq_iff (h5 y h6) hw).2 rfl ▸ h6,
        fun h6 => hI.cor.right_unique hw (h5 w h6) ▸ h6⟩
    have h5 : y ⊆ c ⟨v, hv⟩ ↔ w ⊆ i v := by
      have h6 := hI.cor.up_iff (P := fun _ v => v 0 ⊆ v 1) (by prove_up)
        (c := ![⟨w, hI.cor.fst_mem hw⟩, ⟨_, hI.cor.fst_mem h3⟩])
        (c' := ![⟨y, hy⟩, ⟨_, hI.cor.snd_mem h3⟩]) fun j => by
          fin_cases j <;> [exact hw; exact h3]
      exact ((setEmb hI.isZF'.1).subset_iff.trans h6.symm).trans (setEmb hI.isZF.1).subset_iff.symm
    rw [← hI.cor.mem_iff hw h2, h4, h5]
    exact hP'.mem_iff β w hI.isOrd (hI.cor.fst_mem hw)

/-- The collapse of the set of the reals of `L(ℝ)`. -/
theorem isRealsOf (hP : IsRealsOf A₀) (hP' : IsRealsOf (i A₀)) :
    IsRealsOf (c ⟨A₀, hA⟩) := by
  refine ⟨fun y hy => ?_, fun r hr ⟨α, hα, hrα⟩ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := c.mem_map.1 hy
    exact mem_Rl.2 (c.isReal_iff.2 (mem_Rl.1 ((UP.map_iff (P := fun B v => v 0 ∈ Rl B)
      (by prove_up) (Sub.inc X) ![z]).1 (hP.1 _ (Sub.coe_mem.2 hz)))))
  · obtain ⟨β, I, γ, I', ρ, hI, -, -, -, hαγ, -, h1⟩ := h.exists_isImageOf hA hB hS hE hB' hE' hα
    have := hI.isZF.isZF
    have := hI.isZF'.isZF
    have hr' := SetModel.Lv_mono hαγ r hrα
    obtain ⟨w, hw⟩ := hI.onto r hr'
    rw [← hI.cor.mem_iff hw (h1 ⟨A₀, hA⟩ (.inr (.inr rfl)))]
    refine (hP'.mem_Rl_iff hI.isOrd hI.isZF ⟨w, hI.cor.fst_mem hw⟩).1 ?_
    refine (hI.cor.up_iff (P := fun B v => v 0 ∈ Rl B) (by prove_up)
      (c := ![⟨w, hI.cor.fst_mem hw⟩]) (c' := ![⟨r, hr'⟩]) fun j => by
        fin_cases j; exact hw).2 ?_
    exact mem_Rl.2 ((setEmb hI.isZF'.1).isReal_iff.1 (mem_Rl.1 hr))

end IsHull

end Larson2012
