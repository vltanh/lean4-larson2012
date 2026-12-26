module

public import Larson2012.Sharps.Frames
public import Larson2012.Basic.SetTheory.ElementaryLimits
public import SetModel.Suslin.TreeTypes

/-!
# Stretching a theory of indiscernibles (Section 7)

Suppose that the theory `B` has the models `Γ(B, δ)` for all countable ordinals `δ`. Then it has
the models `Γ(B, α)` for all ordinals `α` (`exists_isEM_of_countable`). This is the argument of
Silver for `0^#`, with the elements of `A` as additional constants.

* `IsDirCover P α`: the set `P` of subsets of `α` is directed and covers `α`. If the models for the
  elements of `P` exist, then each `D ∈ P` has a unique frame, and these frames form an elementary
  system (`elemSys`).
* `IsLimM`: the direct limit of the system, if it is well-founded. The collapse fixes the elements
  of `A` and `A` itself, so the limit is a level `L_β(A)` that is a model of ZF, in which every
  element is definable from elements of `A` and the images of the indiscernibles
  (`IsLimM.exists_eq_Lv`, `IsLimM.exists_level`).
* `idxS α`: the countable subsets of `α` that are closed under successors in `α`. For this index set
  the direct limit is well-founded, because an infinite descending sequence would be in one of the
  countable models, and the limit is the model `Γ(B, α)` (`IsLimM.exists_isEM`).

Only dependent choice is used, so that the criterion can be applied in the Chang model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A B P α D D' b i f ξ η x x' y : V}

/-- The axiom of choice implies dependent choice. -/
theorem dc_of_choice (V : Type u) [L.Structure V] [IsZFC V] : DC V := fun S R x₀ hx₀ h =>
  exists_dc (S := S) (R := fun _ x y => opair x y ∈ R) (by prove_def) hx₀ fun _ _ => h

/-! ### The countable index sets -/

/-- **A countable union of countable sets is countable**, under dependent choice. -/
theorem bigU_leC_omega_of_dc (hDC : DC V) (h : ∀ m, m ∈ (omega : V) → app f m ≼ᶜ omega) :
    bigU omega (app f) ≼ᶜ omega := by
  obtain ⟨g, -, hg⟩ := hDC.exists_seq (S := power (prod (bigU omega (app f)) omega))
    (P := fun m j => IsInj j (app f m) omega) fun m hm => by
      obtain ⟨j, hj⟩ := h m hm
      refine ⟨j, mem_power.2 fun w hw => ?_, hj⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hj.1.1 w hw)
      exact opair_mem_prod.2 ⟨(mem_bigU (by prove_def)).2 ⟨m, hm, ha⟩, hb⟩
  have h1 : ∀ z, z ∈ bigU omega (app f) → lst (fun m => m ∈ (omega : V) ∧ z ∈ app f m) ∈
      (omega : V) ∧ z ∈ app f (lst fun m => m ∈ (omega : V) ∧ z ∈ app f m) := fun z hz => by
    obtain ⟨m, hm, hz⟩ := (mem_bigU (by prove_def)).1 hz
    exact (lst_spec (P := fun m => m ∈ (omega : V) ∧ z ∈ app f m) (isOrd_of_mem_omega hm)
      ⟨hm, hz⟩).2.1
  refine (leC_of (y := prod omega omega) (F := fun z =>
    opair (lst fun m => m ∈ (omega : V) ∧ z ∈ app f m)
      (app (app g (lst fun m => m ∈ (omega : V) ∧ z ∈ app f m)) z)) (fun z hz => ?_)
    fun z w hz hw hzw => ?_).trans omega_prod_leC
  · obtain ⟨h2, h3⟩ := h1 z hz
    exact opair_mem_prod.2 ⟨h2, (hg _ h2).1.app_mem h3⟩
  · obtain ⟨h2, h3⟩ := opair_inj.1 hzw
    obtain ⟨h4, h5⟩ := h1 z hz
    obtain ⟨-, h6⟩ := h1 w hw
    rw [← h2] at h3 h6
    exact (hg _ h4).2 z w h5 h6 h3

/-- The countable subsets of `α` that are closed under successors in `α`. -/
noncomputable def idxS (α : V) : V := sep (power α) fun D => D ≼ᶜ omega ∧
  ∀ ξ, ξ ∈ D → succ ξ ∈ α → succ ξ ∈ D

theorem mem_idxS : D ∈ idxS α ↔ D ⊆ α ∧ D ≼ᶜ omega ∧ ∀ ξ, ξ ∈ D → succ ξ ∈ α → succ ξ ∈ D := by
  rw [idxS, mem_sep (by prove_def), mem_power]

theorem union_mem_idxS (h : D ∈ idxS α) (h' : D' ∈ idxS α) : D ∪ D' ∈ idxS α := by
  obtain ⟨h1, h3, h4⟩ := mem_idxS.1 h
  obtain ⟨h1', h3', h4'⟩ := mem_idxS.1 h'
  refine mem_idxS.2 ⟨fun z hz => (mem_union.1 hz).elim (h1 z) (h1' z), union_leC_omega h3 h3',
    fun ξ hξ hs => ?_⟩
  exact mem_union.2 ((mem_union.1 hξ).imp (fun h => h4 ξ h hs) fun h => h4' ξ h hs)

theorem empty_mem_idxS : ∅ ∈ idxS α :=
  mem_idxS.2 ⟨fun _ h => (notMem_empty _ h).elim, leC_of_subset fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩

/-- Every element of `α` belongs to a countable index set. -/
theorem exists_mem_idxS (hξ : ξ ∈ α) : ∃ D, D ∈ idxS α ∧ ξ ∈ D := by
  obtain ⟨F, hF⟩ : ∃ F : V → V, F = natRec ξ fun _ r => succ r := ⟨_, rfl⟩
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by subst hF; prove_def
  have h0 : F ∅ = ξ := by subst hF; exact natRec_empty (by prove_def)
  have h1 : ∀ n, n ∈ (omega : V) → F (succ n) = succ (F n) := fun n hn => by
    subst hF; exact natRec_succ (H := fun _ r => succ r) (by prove_def) hn
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hFd.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ z, z ∈ sep α (fun z => ∃ n, n ∈ (omega : V) ∧ z = F n) ↔
      z ∈ α ∧ ∃ n, n ∈ (omega : V) ∧ z = F n := fun z => mem_sep (by prove_def)
  refine ⟨_, mem_idxS.2 ⟨fun z hz => ((hm z).1 hz).1, leC_of_surj_ord isOrd_omega (F := F)
    fun z hz => ?_, fun η hη hs => ?_⟩, (hm ξ).2 ⟨hξ, ∅, empty_mem_omega, h0.symm⟩⟩
  · obtain ⟨-, n, hn, rfl⟩ := (hm z).1 hz
    exact ⟨n, hn, rfl⟩
  · obtain ⟨-, n, hn, rfl⟩ := (hm η).1 hη
    exact (hm _).2 ⟨hs, succ n, succ_mem_omega hn, (h1 n hn).symm⟩

/-- Countably many index sets have an upper bound. -/
theorem exists_idxS_bound (hDC : DC V) (hf : IsFunc f omega (idxS α)) :
    ∃ D, D ∈ idxS α ∧ ∀ m, m ∈ (omega : V) → app f m ⊆ D := by
  have h1 := fun m hm => mem_idxS.1 (hf.app_mem (a := m) hm)
  refine ⟨bigU omega (app f), mem_idxS.2 ⟨fun z hz => ?_,
    bigU_leC_omega_of_dc hDC fun m hm => (h1 m hm).2.1, fun ξ hξ hs => ?_⟩,
    fun m hm z hz => (mem_bigU (by prove_def)).2 ⟨m, hm, hz⟩⟩
  · obtain ⟨m, hm, hz⟩ := (mem_bigU (by prove_def)).1 hz
    exact (h1 m hm).1 z hz
  · obtain ⟨m, hm, hz⟩ := (mem_bigU (by prove_def)).1 hξ
    exact (mem_bigU (by prove_def)).2 ⟨m, hm, (h1 m hm).2.2 ξ hz hs⟩

/-- The set `P` of subsets of `α` is closed under finite unions, and its union is `α`. -/
structure IsDirCover (P α : V) : Prop where
  sub : ∀ D, D ∈ P → D ⊆ α
  empty : ∅ ∈ P
  union : ∀ D D', D ∈ P → D' ∈ P → D ∪ D' ∈ P
  cover : ∀ ξ, ξ ∈ α → ∃ D, D ∈ P ∧ ξ ∈ D

theorem isDirCover_idxS (α : V) : IsDirCover (idxS α) α :=
  ⟨fun _ h => (mem_idxS.1 h).1, empty_mem_idxS, fun _ _ => union_mem_idxS,
    fun _ => exists_mem_idxS⟩

namespace IsDirCover

variable (hP : IsDirCover P α)
include hP

theorem isOrd (hα : IsOrd α) (hD : D ∈ P) : ∀ a, a ∈ D → IsOrd a := fun a ha =>
  hα.mem (hP.sub D hD a ha)

/-- Finitely many elements of `α` belong to a common index set. -/
theorem exists_mem_FinSeq {s : V} (hs : s ∈ FinSeq α) : ∃ D, D ∈ P ∧ s ∈ FinSeq D := by
  refine FinSeq_induction_mem (Q := fun s => ∃ D, D ∈ P ∧ s ∈ FinSeq D)
    ⟨∅, hP.empty, empty_mem_FinSeq _⟩ (fun s x _ hx ⟨D, hD, hs⟩ => ?_) hs
  obtain ⟨D', hD', hx⟩ := hP.cover _ hx
  exact ⟨_, hP.union _ _ hD hD', snoc_mem_FinSeq
    (FinSeq_mono (fun z hz => mem_union.2 (.inl hz)) _ hs) (mem_union.2 (.inr hx))⟩

end IsDirCover

/-! ### The system of the models -/

/-- The embedding of the model for `D` in the model for `D'`. -/
noncomputable def embJ (A b f D D' : V) : V :=
  corCl (Lv A (app b D)) (Lv A (app b D')) (baseR A (D ∩ D') (app f D) (app f D'))

@[defn] protected theorem DT.embJ {g h k l m : (Fin n → V) → V} (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) (hm : DT m) : DT fun c => embJ (g c) (h c) (k c) (l c) (m c) := by
  unfold Larson2012.embJ; prove_def

theorem inter_eq_of_subset (h : D ⊆ D') : D ∩ D' = D := ext fun z => by
  rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h z h1⟩⟩

/-- The frames for all index sets. -/
theorem exists_frames (hA : IsBase A) (hα : IsOrd α) (hP : IsDirCover P α)
    (hB : ∀ D, D ∈ P → ∃ β I, IsEM A B β I ∧ ot I = ot D) :
    ∃ b i f, ∀ D, D ∈ P → IsFrame A B D (app b D) (app i D) (app f D) := by
  obtain ⟨g, -, hg⟩ := exists_fn_of_unique (R := fun D m => ∃ β I φ, m = opair β (opair I φ) ∧
    IsFrame A B D β I φ) P (fun D hD => by
      obtain ⟨β, I, h1, h2⟩ := hB D hD
      obtain ⟨φ, h3⟩ := h1.exists_isFrame (hP.isOrd hα hD) h2
      exact ⟨_, β, I, φ, rfl, h3⟩) fun D _ y z ⟨β, I, φ, h1, h2⟩ ⟨β', I', φ', h1', h2'⟩ => by
      obtain ⟨rfl, rfl, rfl⟩ := h2.unique h2' hA.notMem
      rw [h1, h1']
  refine ⟨lam P fun D => pfst (app g D), lam P fun D => pfst (psnd (app g D)),
    lam P fun D => psnd (psnd (app g D)), fun D hD => ?_⟩
  rw [app_lam hD, app_lam hD, app_lam hD]
  obtain ⟨β, I, φ, h1, h2⟩ := hg D hD
  simpa [h1] using h2

/-- The models for the index sets form an elementary system. -/
theorem elemSys (hA : IsBase A) (hP : IsDirCover P α)
    (hF : ∀ D, D ∈ P → IsFrame A B D (app b D) (app i D) (app f D)) :
    ElemSys P (fun D => Lv A (app b D)) (embJ A b f) := by
  have hcor : ∀ D D', D ∈ P → D' ∈ P → Cor (Lv A (app b D)) (Lv A (app b D'))
      (baseR A (D ∩ D') (app f D) (app f D')) := fun D D' hD hD' =>
    (hF D hD).cor (hF D' hD') hA.notMem (fun _ h => (mem_inter.1 h).1) fun _ h => (mem_inter.1 h).2
  refine ⟨by prove_def, by prove_def, fun D _ => isTrans_Lv _ _, fun D D' hD hD' _ =>
    (hcor D D' hD hD').corCl, fun D D' hD hD' hDD x hx => ?_,
    fun D D' D'' hD hD' hD'' h1 h2 x x' x'' hx hx' => ?_, hP.union⟩
  · unfold embJ
    rw [inter_eq_of_subset hDD]
    exact (hF D hD).total (hF D' hD') hA.notMem hDD hx
  · have hc := (hcor D D' hD hD').corCl
    have hc' := (hcor D' D'' hD' hD'').corCl
    -- the composition is an elementary correspondence that extends the base
    obtain ⟨τ, hτ⟩ : ∃ τ, ∀ w, w ∈ τ ↔ w ∈ prod (Lv A (app b D)) (Lv A (app b D'')) ∧
        ∃ z, opair (pfst w) z ∈ embJ A b f D D' ∧ opair z (psnd w) ∈ embJ A b f D' D'' :=
      ⟨sep (prod (Lv A (app b D)) (Lv A (app b D''))) fun w => ∃ z,
        opair (pfst w) z ∈ embJ A b f D D' ∧ opair z (psnd w) ∈ embJ A b f D' D'',
        fun w => mem_sep (by prove_def)⟩
    have hτ' : ∀ x y, opair x y ∈ τ ↔ ∃ z, opair x z ∈ embJ A b f D D' ∧
        opair z y ∈ embJ A b f D' D'' := fun x y => by
      rw [hτ, pfst_opair, psnd_opair, opair_mem_prod]
      exact ⟨fun h => h.2, fun ⟨z, h3, h4⟩ => ⟨⟨hc.fst_mem h3, hc'.snd_mem h4⟩, z, h3, h4⟩⟩
    have hcτ : Cor (Lv A (app b D)) (Lv A (app b D'')) τ :=
      hc.comp hc' (fun w hw => ((hτ w).1 hw).1) fun x y h => (hτ' x y).1 h
    have hsub : baseR A (D ∩ D'') (app f D) (app f D'') ⊆ τ := fun w hw => by
      rcases mem_baseR.1 hw with ⟨a, ha, rfl⟩ | ⟨ξ, hξ, rfl⟩
      · exact (hτ' _ _).2 ⟨a, (hcor D D' hD hD').subset_corCl _ (idR_mem_baseR ha),
          (hcor D' D'' hD' hD'').subset_corCl _ (idR_mem_baseR ha)⟩
      · have h3 := (mem_inter.1 hξ).1
        exact (hτ' _ _).2 ⟨app (app f D') ξ, (hcor D D' hD hD').subset_corCl _
          (opair_mem_baseR (mem_inter.2 ⟨h3, h1 _ h3⟩)), (hcor D' D'' hD' hD'').subset_corCl _
            (opair_mem_baseR (mem_inter.2 ⟨h1 _ h3, h2 _ (h1 _ h3)⟩))⟩
    obtain ⟨y, hy⟩ := (hF D hD).total (hF D'' hD'') hA.notMem (Subset.trans h1 h2) (hc.fst_mem hx)
    have h3 : opair x y ∈ embJ A b f D D'' := by
      unfold embJ; rw [inter_eq_of_subset (Subset.trans h1 h2)]; exact hy
    rwa [hcτ.eq_of_corCl hsub h3 ((hτ' _ _).2 ⟨x', hx, hx'⟩)]

/-! ### The limit model -/

/-- `N` with the embeddings `k(D)` is a limit of the models for the index sets `D ∈ P`. -/
structure IsLimM (A B α P b i f N k : V) : Prop where
  base : IsBase A
  idx : IsDirCover P α
  isOrd : IsOrd α
  frame : ∀ D, D ∈ P → IsFrame A B D (app b D) (app i D) (app f D)
  trans : IsTrans N
  cor : ∀ D, D ∈ P → Cor (Lv A (app b D)) N (app k D)
  total : ∀ D, D ∈ P → ∀ x, x ∈ Lv A (app b D) → ∃ y, opair x y ∈ app k D
  comm : ∀ D D' x x' y, D ∈ P → D' ∈ P → D ⊆ D' → opair x x' ∈ embJ A b f D D' →
    (opair x y ∈ app k D ↔ opair x' y ∈ app k D')
  onto : ∀ y, y ∈ N → ∃ D x, D ∈ P ∧ opair x y ∈ app k D

/-- **The limit exists** if the membership relation between the points of the system is
well-founded. -/
theorem exists_isLimM (hA : IsBase A) (hα : IsOrd α) (hP : IsDirCover P α)
    (hB : ∀ D, D ∈ P → ∃ β I, IsEM A B β I ∧ ot I = ot D)
    (hwf : ∀ b i f, (∀ D, D ∈ P → IsFrame A B D (app b D) (app i D) (app f D)) →
      ElemSys.WF P (fun D => Lv A (app b D)) (embJ A b f)) :
    ∃ b i f N k, IsLimM A B α P b i f N k := by
  obtain ⟨b, i, f, hF⟩ := exists_frames hA hα hP hB
  obtain ⟨N, k, h1, h2, h3, h4, h5⟩ := (elemSys hA hP hF).exists_limit (hwf b i f hF)
  exact ⟨b, i, f, N, k, hA, hP, hα, hF, h1, h2, h3, h4, h5⟩

namespace IsLimM

variable {N k : V} (h : IsLimM A B α P b i f N k)
include h

theorem isZFs (hD : D ∈ P) : IsZFs (Lv A (app b D)) := (h.frame D hD).1.isZF

theorem corJ (hD : D ∈ P) (hD' : D' ∈ P) :
    Cor (Lv A (app b D)) (Lv A (app b D')) (embJ A b f D D') :=
  ((h.frame D hD).cor (h.frame D' hD') h.base.notMem (fun _ h => (mem_inter.1 h).1)
    fun _ h => (mem_inter.1 h).2).corCl

theorem baseJ (hD : D ∈ P) (hD' : D' ∈ P) :
    baseR A (D ∩ D') (app f D) (app f D') ⊆ embJ A b f D D' :=
  ((h.frame D hD).cor (h.frame D' hD') h.base.notMem (fun _ h => (mem_inter.1 h).1)
    fun _ h => (mem_inter.1 h).2).subset_corCl

theorem totalJ (hD : D ∈ P) (hD' : D' ∈ P) (hDD : D ⊆ D') (hx : x ∈ Lv A (app b D)) :
    ∃ x', opair x x' ∈ embJ A b f D D' := by
  unfold embJ
  rw [inter_eq_of_subset hDD]
  exact (h.frame D hD).total (h.frame D' hD') h.base.notMem hDD hx

/-- An element of the limit has a preimage in the model for a larger index set. -/
theorem mono (hD : D ∈ P) (hD' : D' ∈ P) (hDD : D ⊆ D') (hx : opair x y ∈ app k D) :
    ∃ x', opair x x' ∈ embJ A b f D D' ∧ opair x' y ∈ app k D' := by
  obtain ⟨x', hx'⟩ := h.totalJ hD hD' hDD ((h.cor D hD).fst_mem hx)
  exact ⟨x', hx', (h.comm D D' x x' y hD hD' hDD hx').1 hx⟩

/-- The hereditarily finite sets are fixed. -/
theorem fix_Vs_omega (hD : D ∈ P) (hx : x ∈ Vs (omega : V)) : opair x x ∈ app k D := by
  have hZ := h.isZFs hD
  have h1 : ∀ y, y ∈ Vs (omega : V) → ∃ y', opair y y' ∈ app k D := fun y hy =>
    h.total D hD y (hZ.Vs_omega_subset y hy)
  obtain ⟨y, hy⟩ := h1 x hx
  rwa [(h.cor D hD).eq_of_mem_Vs_omega h.trans h1 x hx y hy] at hy

/-- The elements of `A` are fixed. -/
theorem fix_base {a : V} (ha : a ∈ A) : ∀ D, D ∈ P → opair a a ∈ app k D := by
  have hAM : ∀ {D a}, a ∈ A → a ∈ Lv A (app b D) := fun ha =>
    isTrans_Lv _ _ _ (self_mem_Lv A _) _ ha
  have key : ∀ a, a ∈ A → ∀ D, D ∈ P → ∀ a', opair a a' ∈ app k D → a' = a := by
    refine fun a => mem_induction (P := fun a => a ∈ A → ∀ D, D ∈ P → ∀ a',
      opair a a' ∈ app k D → a' = a) (by prove_def) (fun a ih ha D hD a' ha' => ?_) a
    have h1 : ∀ E, E ∈ P → ∀ x y, x ∈ a → opair x y ∈ app k E → y = x := by
      intro E hE x y hx hy
      rcases h.base.elem a ha x hx with h1 | h1
      · exact ih x hx h1 E hE y hy
      · exact (h.cor E hE).right_unique hy (h.fix_Vs_omega hE h1)
    refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨E, x, hE, hx⟩ := h.onto y (h.trans a' ((h.cor D hD).snd_mem ha') y hy)
      have hU := h.idx.union _ _ hD hE
      obtain ⟨x', -, hx'⟩ := h.mono hE hU (fun z hz => mem_union.2 (.inr hz)) hx
      have h2 : opair a a' ∈ app k (D ∪ E) := (h.comm D _ a a a' hD hU
        (fun z hz => mem_union.2 (.inl hz)) (h.baseJ hD hU _ (idR_mem_baseR ha))).1 ha'
      have h3 := ((h.cor _ hU).mem_iff hx' h2).2 hy
      exact h1 _ hU x' y h3 hx' ▸ h3
    · obtain ⟨z, hz⟩ := h.total D hD y (isTrans_Lv _ _ a (hAM ha) y hy)
      have h2 := ((h.cor D hD).mem_iff hz ha').1 hy
      rwa [h1 D hD y z hy hz] at h2
  intro D hD
  obtain ⟨a', ha'⟩ := h.total D hD a (hAM ha)
  rwa [key a ha D hD a' ha'] at ha'

/-- The set `A` is fixed by the embeddings of the system. -/
theorem selfJ (hD : D ∈ P) (hD' : D' ∈ P) : opair A A ∈ embJ A b f D D' := by
  obtain ⟨c, p, hc, hp, h1⟩ := h.base.defn
  obtain ⟨q, hq, h2, h3⟩ := exists_diag hp
  refine opair_mem_corCl.2 ⟨c, q, hc, FinSeq_mono (fun w hw => ?_) _ hq, ?_, ?_⟩
  · obtain ⟨a, a', -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨ha, rfl⟩ := opair_mem_idR.1 hw
    exact idR_mem_baseR ha
  · rw [h2]; exact h1 _ (h.frame D hD).1.isOrd (h.isZFs hD)
  · rw [h3]; exact h1 _ (h.frame D' hD').1.isOrd (h.isZFs hD')

/-- The set `A` is fixed. -/
theorem fix_self (hD : D ∈ P) : opair A A ∈ app k D := by
  obtain ⟨A', hA'⟩ := h.total D hD A (self_mem_Lv _ _)
  have h1 : A' = A := ext fun y => by
    constructor
    · intro hy
      obtain ⟨E, x, hE, hx⟩ := h.onto y (h.trans A' ((h.cor D hD).snd_mem hA') y hy)
      have hU := h.idx.union _ _ hD hE
      obtain ⟨x', -, hx'⟩ := h.mono hE hU (fun z hz => mem_union.2 (.inr hz)) hx
      have h2 : opair A A' ∈ app k (D ∪ E) := (h.comm D _ A A A' hD hU
        (fun z hz => mem_union.2 (.inl hz)) (h.selfJ hD hU)).1 hA'
      have h3 := ((h.cor _ hU).mem_iff hx' h2).2 hy
      exact (h.cor _ hU).right_unique hx' (h.fix_base h3 _ hU) ▸ h3
    · exact fun hy => ((h.cor D hD).mem_iff (h.fix_base hy D hD) hA').1 hy
  rwa [h1] at hA'

/-- A finite sequence of elements of the limit comes from one of the models. -/
theorem exists_lift {s : V} (hs : s ∈ FinSeq N) :
    ∃ D q, D ∈ P ∧ q ∈ FinSeq (app k D) ∧ snq q = s := by
  refine FinSeq_induction_mem (Q := fun s => ∃ D q, D ∈ P ∧ q ∈ FinSeq (app k D) ∧ snq q = s)
    ⟨∅, ∅, h.idx.empty, empty_mem_FinSeq _, snq_empty⟩ (fun s y _ hy ⟨D, q, hD, hq, h1⟩ => ?_) hs
  obtain ⟨E, x, hE, hx⟩ := h.onto y hy
  have hU := h.idx.union _ _ hD hE
  obtain ⟨x', -, hx'⟩ := h.mono hE hU (fun z hz => mem_union.2 (.inr hz)) hx
  obtain ⟨r, q', -, hq', -, -, h2⟩ := exists_factor (h.cor D hD).1
    (ρ := embJ A b f D (D ∪ E)) (σ' := app k (D ∪ E))
    (fun a b hab => h.mono hD hU (fun z hz => mem_union.2 (.inl hz)) hab) hq
  exact ⟨_, _, hU, snoc_mem_FinSeq hq' hx', by rw [snq_snoc_pair (h.cor _ hU).1 hq' hx', h2, h1]⟩

/-- **The limit is a level of `L(A)`** that is a model of ZF. -/
theorem exists_eq_Lv : ∃ β, IsOrd β ∧ N = Lv A β ∧ IsZFs N := by
  have hE := h.idx.empty
  have hN : IsZFs N := by
    refine isZFs_of_local h.trans ?_ fun s hs => ?_
    · obtain ⟨w, hw⟩ := h.total ∅ hE omega (h.isZFs hE).omega_mem
      have h1 := (h.cor ∅ hE).eq_omega (isTrans_Lv _ _) h.trans hw
      exact h1 ▸ (h.cor ∅ hE).snd_mem hw
    · obtain ⟨D, q, hD, hq, h1⟩ := h.exists_lift hs
      exact ⟨_, _, q, h.isZFs hD, h.cor D hD, hq, h1⟩
  have := hN.isZF
  have hAN : A ∈ N := (h.cor ∅ hE).snd_mem (h.fix_self hE)
  obtain ⟨h1, h2⟩ := eq_Lv_of_forall_inL hN hAN fun y => by
    obtain ⟨D, x, hD, hx⟩ := h.onto y y.2
    have hZ := h.isZFs hD
    have := hZ.isZF
    refine ((h.cor D hD).up_iff (P := fun M c => InL (c 0) (c 1)) (by prove_up)
      (c := ![⟨A, self_mem_Lv _ _⟩, ⟨x, (h.cor D hD).fst_mem hx⟩]) (c' := ![⟨A, hAN⟩, y])
      fun j => ?_).1 (hZ.inL (h.frame D hD).1.isOrd (self_mem_Lv _ _) _)
    fin_cases j
    exacts [h.fix_self hD, hx]
  exact ⟨_, h1, h2, hN⟩

/-- The indiscernibles of the limit. -/
theorem exists_enum : ∃ φ, IsFn φ α ∧ ∀ ξ D, D ∈ P → ξ ∈ D →
    opair (app (app f D) ξ) (app φ ξ) ∈ app k D := by
  have hU : ∀ {D D' : V}, D ⊆ D ∪ D' ∧ D' ⊆ D ∪ D' := fun {D D'} =>
    ⟨fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
  have huniq : ∀ ξ D D' y y', D ∈ P → D' ∈ P → ξ ∈ D → ξ ∈ D' →
      opair (app (app f D) ξ) y ∈ app k D → opair (app (app f D') ξ) y' ∈ app k D' → y = y' := by
    intro ξ D D' y y' hD hD' hξ hξ' hy hy'
    have hE := h.idx.union _ _ hD hD'
    have h1 := (h.comm D _ _ _ y hD hE hU.1 (h.baseJ hD hE _ (opair_mem_baseR
      (mem_inter.2 ⟨hξ, hU.1 _ hξ⟩)))).1 hy
    have h2 := (h.comm D' _ _ _ y' hD' hE hU.2 (h.baseJ hD' hE _ (opair_mem_baseR
      (mem_inter.2 ⟨hξ', hU.2 _ hξ'⟩)))).1 hy'
    exact (h.cor _ hE).right_unique h1 h2
  have hmem : ∀ {ξ D}, D ∈ P → ξ ∈ D → app (app f D) ξ ∈ Lv A (app b D) := fun hD hξ =>
    ord_subset_Lv A (h.frame _ hD).1.isOrd _ ((h.frame _ hD).1.subset _ ((h.frame _ hD).app_mem hξ))
  obtain ⟨φ, hφ, h1⟩ := exists_fn_of_unique (R := fun ξ y => ∃ D, D ∈ P ∧ ξ ∈ D ∧
    opair (app (app f D) ξ) y ∈ app k D) α (fun ξ hξ => by
      obtain ⟨D, hD, hξ⟩ := h.idx.cover _ hξ
      obtain ⟨y, hy⟩ := h.total D hD _ (hmem hD hξ)
      exact ⟨y, D, hD, hξ, hy⟩) fun ξ _ y y' ⟨D, hD, hξ, hy⟩ ⟨D', hD', hξ', hy'⟩ =>
        huniq ξ D D' y y' hD hD' hξ hξ' hy hy'
  refine ⟨φ, hφ, fun ξ D hD hξ => ?_⟩
  obtain ⟨D', hD', hξ', hy'⟩ := h1 ξ (h.idx.sub D hD _ hξ)
  obtain ⟨y, hy⟩ := h.total D hD _ (hmem hD hξ)
  rwa [huniq ξ D' D _ _ hD' hD hξ' hξ hy' hy]

/-- An index set that contains `ξ` and `η`. -/
theorem exists_common (hξ : ξ ∈ α) (hη : η ∈ α) (hy : y ∈ N) :
    ∃ D x, D ∈ P ∧ ξ ∈ D ∧ η ∈ D ∧ opair x y ∈ app k D := by
  obtain ⟨D, hD, hξ⟩ := h.idx.cover _ hξ
  obtain ⟨D', hD', hη⟩ := h.idx.cover _ hη
  obtain ⟨E, x, hE, hx⟩ := h.onto y hy
  have h1 := h.idx.union _ _ hD hD'
  have h2 := h.idx.union _ _ h1 hE
  obtain ⟨x', -, hx'⟩ := h.mono hE h2 (fun z hz => mem_union.2 (.inr hz)) hx
  exact ⟨_, x', h2, mem_union.2 (.inl (mem_union.2 (.inl hξ))),
    mem_union.2 (.inl (mem_union.2 (.inr hη))), hx'⟩

variable {φ : V} (hφ : ∀ ξ D, D ∈ P → ξ ∈ D → opair (app (app f D) ξ) (app φ ξ) ∈ app k D)
include hφ

theorem enum_mem (hξ : ξ ∈ α) : app φ ξ ∈ N := by
  obtain ⟨D, hD, hξ⟩ := h.idx.cover _ hξ
  exact (h.cor D hD).snd_mem (hφ ξ D hD hξ)

theorem enum_iff (hξ : ξ ∈ α) (hη : η ∈ α) : ξ ∈ η ↔ app φ ξ ∈ app φ η := by
  obtain ⟨D, -, hD, hξ, hη, -⟩ := h.exists_common hξ hη (h.enum_mem hφ hξ)
  rw [(h.frame D hD).2.2.1 ξ η hξ hη, (h.cor D hD).mem_iff (hφ ξ D hD hξ) (hφ η D hD hη)]

theorem enum_isOrd (hξ : ξ ∈ α) : IsOrd (app φ ξ) := by
  obtain ⟨D, hD, hξ⟩ := h.idx.cover _ hξ
  exact ((h.cor D hD).isOrd_iff (isTrans_Lv _ _) h.trans (hφ ξ D hD hξ)).1
    ((h.frame D hD).1.isOrd_mem _ ((h.frame D hD).app_mem hξ))

/-- A definition from elements of `A` and indiscernibles is preserved by the embedding `k(D)`. -/
theorem defBy_image {E S T d s x : V} (hD : D ∈ P) (hE : E ⊆ D)
    (hS : ∀ ι, ι ∈ S → ∃ ξ, ξ ∈ E ∧ app (app f D) ξ = ι) (hT : ∀ ξ, ξ ∈ E → app φ ξ ∈ T)
    (hd : d ∈ Vs (omega : V)) (hs : s ∈ FinSeq (A ∪ S)) (hx : DefBy (Lv A (app b D)) d s x)
    (hy : opair x y ∈ app k D) : ∃ s', s' ∈ FinSeq (A ∪ T) ∧ DefBy N d s' y := by
  obtain ⟨q, hq, rfl⟩ := exists_fsq_eq (ρ := baseR A E (app f D) φ) (fun a ha => by
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, idR_mem_baseR ha⟩
    · obtain ⟨ξ, hξ, rfl⟩ := hS a ha
      exact ⟨_, opair_mem_baseR hξ⟩) hs
  have h1 : baseR A E (app f D) φ ⊆ app k D := fun w hw => by
    rcases mem_baseR.1 hw with ⟨a, ha, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · exact h.fix_base ha D hD
    · exact hφ ξ D hD (hE _ hξ)
  refine ⟨snq q, snq_mem_FinSeq (M := Lv A (app b D)) (fun w hw => ?_) hq,
    (h.cor D hD).defBy_snd hd (FinSeq_mono h1 _ hq) hx hy⟩
  obtain ⟨a, a', ha, -, rfl⟩ := mem_prod.1 ((h.cor D hD).1 _ (h1 w hw))
  refine opair_mem_prod.2 ⟨ha, mem_union.2 ?_⟩
  rcases mem_baseR.1 hw with ⟨a, ha, h2⟩ | ⟨ξ, hξ, h2⟩
  · exact .inl ((opair_inj.1 h2).2 ▸ ha)
  · exact .inr ((opair_inj.1 h2).2 ▸ hT ξ hξ)

/-- The theory of the indiscernibles of the limit is `B`. -/
theorem theory {I M e c p : V} (hI : ∀ ι, ι ∈ I → ∃ ξ, ξ ∈ α ∧ app φ ξ = ι)
    (hM : M ∈ (omega : V)) (he : IsIncr e M I) (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ M)) :
    opair c p ∈ B ↔ interp e p ∈ Sat N c := by
  obtain ⟨g, hg, hg1⟩ := exists_fn_of_mem_omega (R := fun j ξ => ξ ∈ α ∧ app φ ξ = app e j) hM
    fun j hj => hI _ (he.1.app_mem hj)
  obtain ⟨D, hD, hgD⟩ := h.idx.exists_mem_FinSeq
    (mem_FinSeq_of_isFunc hM (hg.isFunc fun j hj => (hg1 j hj).1))
  have hgD : ∀ j, j ∈ M → app g j ∈ D := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom hgD
    have h3 : dom g = M := (hg.isFunc fun j hj => (hg1 j hj).1).dom_eq
    exact h2.app_mem (h3.symm ▸ hj)
  have hF := h.frame D hD
  obtain ⟨e', he', he1⟩ : ∃ e', IsFn e' M ∧ ∀ j, j ∈ M → app e' j = app (app f D) (app g j) :=
    ⟨lam M fun j => app (app f D) (app g j), isFn_lam _, fun j hj => app_lam hj⟩
  have he2 : IsIncr e' M (app i D) := by
    refine ⟨he'.isFunc fun j hj => by rw [he1 j hj]; exact hF.app_mem (hgD j hj),
      fun a j hj ha => ?_⟩
    have ha' := (isOrd_of_mem_omega hM).1 _ hj _ ha
    rw [he1 a ha', he1 j hj, ← hF.2.2.1 _ _ (hgD a ha') (hgD j hj),
      h.enum_iff hφ (hg1 a ha').1 (hg1 j hj).1, (hg1 a ha').2, (hg1 j hj).2]
    exact he.2 a j hj ha
  obtain ⟨q, hq, h1, h2⟩ := exists_interp_eq (e := e') (e' := e) (ρ := app k D) h.base.notMem
    (fun w hw => by
      obtain ⟨a, a', -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
      obtain ⟨ha, rfl⟩ := opair_mem_idR.1 hw
      exact h.fix_base ha D hD) hM (fun j hj => by
      rw [he1 j hj, ← (hg1 j hj).2]; exact hφ _ D hD (hgD j hj)) hp
  rw [hF.1.theory M e' c p hM he2 hc hp, ← h1, ← h2]
  exact (h.cor D hD).2 c hc q hq

/-- The limit is a level of `L(A)`, and every element of the limit is definable from elements of `A`
and of the set `I` of the images of the indiscernibles. The order type of `I` is `α`. -/
theorem exists_level (hφα : IsFn φ α) : ∃ β I, IsOrd β ∧ N = Lv A β ∧ IsZFs N ∧ I ⊆ β ∧
    ot I = α ∧ (∀ ι, ι ∈ I ↔ ∃ ξ, ξ ∈ α ∧ app φ ξ = ι) ∧
      ∀ x, x ∈ N → ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq (A ∪ I) ∧ DefBy N d s x := by
  obtain ⟨β, hβ, hN, hZ⟩ := h.exists_eq_Lv
  obtain ⟨I, hI⟩ : ∃ I, ∀ ι, ι ∈ I ↔ ∃ ξ, ξ ∈ α ∧ app φ ξ = ι :=
    ⟨repl α (app φ), fun ι => (mem_repl (by prove_def)).trans
      (exists_congr fun ξ => and_congr_right fun _ => eq_comm)⟩
  have hφI : ∀ {ξ}, ξ ∈ α → app φ ξ ∈ I := fun hξ => (hI _).2 ⟨_, hξ, rfl⟩
  have hIβ : I ⊆ β := fun ι hι => by
    obtain ⟨ξ, hξ, rfl⟩ := (hI ι).1 hι
    exact (hN ▸ hZ : IsZFs (Lv A β)).mem_of_isOrd hβ (h.enum_isOrd hφ hξ) (hN ▸ h.enum_mem hφ hξ)
  refine ⟨β, I, hβ, hN, hZ, hIβ, ?_, hI, fun x hx => ?_⟩
  · rw [← ot_of_isOrd h.isOrd]
    exact (ot_eq_ot (fun ξ hξ => h.isOrd.mem hξ) (fun ι hι => hβ.mem (hIβ ι hι))
      (hφα.isFunc fun ξ => hφI) (fun ξ η => h.enum_iff hφ) fun ι hι => (hI ι).1 hι).symm
  · obtain ⟨D, z, hD, hz⟩ := h.onto x hx
    have hF := h.frame D hD
    obtain ⟨d, s, hd, hs, h1⟩ := hF.1.exists_defBy h.base.notMem ((h.cor D hD).fst_mem hz)
    obtain ⟨s', hs', h2⟩ := h.defBy_image hφ hD (Subset.refl D) hF.2.2.2
      (fun ξ hξ => hφI (h.idx.sub D hD _ hξ)) hd hs h1 hz
    exact ⟨d, s', hd, hs', h2⟩

omit h hφ in
/-- **The limit of the models for the countable index sets is the model `Γ(B, α)`.** -/
theorem exists_isEM (h : IsLimM A B α (idxS α) b i f N k)
    (hφ : ∀ ξ D, D ∈ idxS α → ξ ∈ D → opair (app (app f D) ξ) (app φ ξ) ∈ app k D)
    (hφα : IsFn φ α) : ∃ β I, IsEM A B β I ∧ ot I = α := by
  obtain ⟨β, I, hβ, hN, hZ, hIβ, hot, hI, hdef⟩ := h.exists_level hφ hφα
  have hφI : ∀ {ξ}, ξ ∈ α → app φ ξ ∈ I := fun hξ => (hI _).2 ⟨_, hξ, rfl⟩
  have hIO : ∀ ι, ι ∈ I → IsOrd ι := fun ι hι => hβ.mem (hIβ ι hι)
  have hαO : ∀ ξ, ξ ∈ α → IsOrd ξ := fun ξ hξ => h.isOrd.mem hξ
  have hβN : ∀ {γ}, γ ∈ β → γ ∈ N := fun hγ => hN ▸ ord_subset_Lv A hβ _ hγ
  -- the indices below a limit ordinal in a countable index set
  have hlimD : ∀ {D ξ l}, D ∈ idxS α → ξ ∈ D → ξ ∈ l → IsLim l → l ⊆ α → IsLim (ot (D ∩ l)) := by
    intro D ξ l hD hξ hξl hl hlα
    refine isLim_ot (fun a ha => hl.1.mem (mem_inter.1 ha).2) ⟨ξ, mem_inter.2 ⟨hξ, hξl⟩⟩
      fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_inter.1 ha
    have h3 := hl.2.2 a h2
    exact ⟨succ a, mem_inter.2 ⟨(mem_idxS.1 hD).2.2 a h1 (hlα _ h3), h3⟩, mem_succ.2 (.inr rfl)⟩
  -- the elements below an indiscernible with a limit index
  have hbelow : ∀ {l x}, l ∈ α → IsLim l → x ∈ app φ l → ∃ D z, D ∈ idxS α ∧ l ∈ D ∧
      IsLim (ot (app i D ∩ app (app f D) l)) ∧ z ∈ app (app f D) l ∧ opair z x ∈ app k D := by
    intro l x hl hll hx
    obtain ⟨ξ, hξ⟩ := hll.2.1
    obtain ⟨D, z, hD, hlD, hξD, hz⟩ := h.exists_common hl (h.isOrd.trans hξ hl)
      (h.trans _ (h.enum_mem hφ hl) x hx)
    refine ⟨D, z, hD, hlD, ?_, ((h.cor D hD).mem_iff hz (hφ l D hD hlD)).2 hx, hz⟩
    rw [(h.frame D hD).ot_inter_eq (h.idx.isOrd h.isOrd hD) hlD]
    exact hlimD hD hξD hξ hll (h.isOrd.1 _ hl)
  have hunb : IsLim (ot I) → ∀ γ, γ ∈ β → ∃ ι, ι ∈ I ∧ γ ∈ ι := by
    intro hl γ hγ
    rw [hot] at hl
    obtain ⟨ξ, hξ⟩ := hl.2.1
    obtain ⟨D, z, hD, hξD, -, hz⟩ := h.exists_common hξ hξ (hβN hγ)
    have hF := h.frame D hD
    have h1 : IsLim (ot (app i D)) := by
      rw [hF.ot_eq (h.idx.isOrd h.isOrd hD), ← inter_eq_of_subset (mem_idxS.1 hD).1]
      exact hlimD hD hξD hξ hl (Subset.refl _)
    have h2 : IsOrd z := ((h.cor D hD).isOrd_iff (isTrans_Lv _ _) h.trans hz).2 (hβ.mem hγ)
    obtain ⟨ι, hι, hzι⟩ := hF.1.unbounded h1 z
      (hF.1.isZF.mem_of_isOrd hF.1.isOrd h2 ((h.cor D hD).fst_mem hz))
    obtain ⟨η, hη, rfl⟩ := hF.2.2.2 ι hι
    exact ⟨_, hφI ((mem_idxS.1 hD).1 _ hη), ((h.cor D hD).mem_iff hz (hφ η D hD hη)).1 hzι⟩
  refine ⟨β, I, IsEM.of_defBy h.base.notMem hβ (hN ▸ hZ) hIβ hunb
    (fun M e c p hM he hc hp => hN ▸ h.theory hφ (fun ι hι => (hI ι).1 hι) hM he hc hp)
    (fun x hx => hN ▸ hdef x (hN ▸ hx)) (fun ι hι hl x hx => ?_), hot⟩
  -- remarkable
  obtain ⟨l, hlα, rfl⟩ := (hI ι).1 hι
  have hll : IsLim l := by
    have h1 : ot (α ∩ l) = ot (I ∩ app φ l) := ot_inter_eq_ot hαO hIO
      (hφα.isFunc fun ξ => hφI) (fun ξ η => h.enum_iff hφ) (fun ι => (hI ι).1) hlα
    have h2 : α ∩ l = l := ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun h' => ⟨h.isOrd.trans h' hlα, h'⟩⟩
    rwa [← h1, h2, ot_of_isOrd (hαO l hlα)] at hl
  obtain ⟨D, z, hD, hlD, h1, h2, hz⟩ := hbelow hlα hll hx
  have hF := h.frame D hD
  obtain ⟨d, s, hd, hs, h3⟩ := hF.1.exists_defBy_below h.base.notMem (hF.app_mem hlD) h1 h2
  obtain ⟨s', hs', h4⟩ := h.defBy_image hφ hD (E := D ∩ l) (T := I ∩ app φ l)
    (fun ξ hξ => (mem_inter.1 hξ).1) (fun ι hι => by
      obtain ⟨h5, h6⟩ := mem_inter.1 hι
      obtain ⟨ξ, hξ, rfl⟩ := hF.2.2.2 ι h5
      exact ⟨ξ, mem_inter.2 ⟨hξ, (hF.2.2.1 ξ l hξ hlD).2 h6⟩, rfl⟩) (fun ξ hξ => by
      obtain ⟨h5, h6⟩ := mem_inter.1 hξ
      have h7 := (mem_idxS.1 hD).1 _ h5
      exact mem_inter.2 ⟨hφI h7, (h.enum_iff hφ h7 hlα).1 h6⟩) hd hs h3 hz
  exact ⟨d, s', hd, hs', hN ▸ h4⟩

end IsLimM

/-- **The criterion by countable ordinals.** If there are transitive models `Γ(B, δ)` for all
countable ordinals `δ`, then there are transitive models `Γ(B, α)` for all ordinals `α`. The proof
uses only dependent choice. -/
theorem exists_isEM_of_countable (hDC : DC V) (hA : IsBase A) (hα : IsOrd α)
    (hB : ∀ δ, IsOrd δ → δ ≼ᶜ omega → ∃ β I, IsEM A B β I ∧ ot I = δ) :
    ∃ β I, IsEM A B β I ∧ ot I = α := by
  have hP := isDirCover_idxS α
  obtain ⟨b, i, f, N, k, h⟩ := exists_isLimM hA hα hP (fun D hD => by
    have hO := hP.isOrd hα hD
    exact hB (ot D) (isOrd_ot hO) ((ot_leC hO).trans (mem_idxS.1 hD).2.1))
    fun b i f hF => (elemSys hA hP hF).wf_of_countable hDC fun f hf => exists_idxS_bound hDC hf
  obtain ⟨φ, h1, h2⟩ := h.exists_enum
  exact h.exists_isEM h2 h1

theorem isEMTheory_iff_countable (hDC : DC V) (hA : IsBase A) (hB : B ⊆ sentences A) :
    IsEMTheory A B ↔ ∀ δ, IsOrd δ → δ ≼ᶜ omega → ∃ β I, IsEM A B β I ∧ ot I = δ :=
  ⟨fun h δ hδ _ => h.2 δ hδ, fun h => ⟨hB, fun _ hα => exists_isEM_of_countable hDC hA hα h⟩⟩

end Larson2012
