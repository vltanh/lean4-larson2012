module

public import Larson2012.Basic.SetTheory.CountableSubmodel
public import Larson2012.Factoring.Factoring
public import Larson2012.ForcingApplications.NamedSubmodels
public import SetModel.Forcing.UniformRelation

/-!
# Completely Jónsson cardinals in small extensions

* `exists_trace_ext`: an elementary submodel `X ≺ V_θ` with a countable trace on `V_μ` extends to
  one whose trace on `⋃ a` belongs to a given stationary set `a`, if `⋃ a ⊆ V_κ` and `κ < μ`.
* `IsComplJonsson.chk`: a completely Jónsson cardinal `α` remains completely Jónsson in the
  extensions by partial orders of `V_α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

@[defnu] protected theorem UP.isComplJonsson {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UP fun A c => IsComplJonsson (f A c) := by
  simp only [IsComplJonsson, mem_tow_none, Stat, jonssonSet, IsStatIn, IsClubIn, IsInacc]; prove_up

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Let `X ≺ V_θ` have a countable trace on `V_μ`, and let `a` be a stationary set with
`⋃ a ⊆ V_κ`, `κ < μ`. Then `X` has an extension `Z ≺ V_θ` with `Z ∩ ⋃ a ∈ a`. Since `a` is
stationary, the countable set `X ∩ V_μ` is contained in some `Y ≺ V_θ` with `Y ∩ ⋃ a ∈ a`. The set
`Z = {f(x) : f ∈ X, x ∈ Y ∩ V_κ}` has the same trace on `V_κ` as `Y`. -/
theorem exists_trace_ext {a X θ μ κ : V} (ha : Stat a) (hκ : IsLim κ) (hωκ : omega ∈ κ)
    (haκ : sUnion a ⊆ Vs κ) (hμ : IsLim μ) (hκμ : κ ∈ μ) (hθ : SmallCard θ) (hμθ : μ ∈ θ)
    (hs : SizeLt (Vs κ) θ) (hX : IsElemSub X (Vs θ)) (hκX : κ ∈ X) (hμX : μ ∈ X)
    (hXμ : X ∩ Vs μ ≼ᶜ omega) :
    ∃ Z, IsElemSub Z (Vs θ) ∧ X ⊆ Z ∧ Z ∩ sUnion a ∈ a := by
  have hθL : IsLim θ := hθ.1.1
  have hκθ : κ ∈ θ := hθL.1.trans hκμ hμθ
  have hsub := Vs_subset_succ hκ.1
  -- an elementary submodel with trace in `a` that contains the countable set `X ∩ V_μ`
  have hS : X ∩ Vs μ ∈ Vs θ :=
    isTrans_mem_Vs hθL (fun z hz => (mem_inter.1 hz).2) (Vs_mem_Vs hθL hμθ)
  obtain ⟨Y, hY, hSY, hYa⟩ := ha.exists_isElemSub_trace
    (Subset.trans haκ (Vs_mono hκ.1 hθL.1 (hθL.1.1 _ hκθ))) hS
  have hXY : X ∩ Vs μ ⊆ Y := hY.subset_of_mem_countable hθ hSY hXμ
  have hκY : κ ∈ Y := hXY κ (mem_inter.2 ⟨hκX, ord_mem_Vs hμ hκμ⟩)
  let W := Y ∩ Vs (succ κ)
  have hW : IsElemSub W (Vs (succ κ)) := hY.inter hθL hθ.2.1
    (hY.app_mem_of_defF hθL (F := fun z => Vs (succ z)) (by prove_in) hκY)
    (nonempty_iff.2 ⟨omega, hsub _ (ord_mem_Vs hκ hωκ)⟩)
  let Z := valuesAt κ X W
  have hZ : IsElemSub Z (Vs θ) := isElemSub_valuesAt hθL hκ hωκ hX hκX
    (fun P hP hP' a ha hx => hX.exists_witnesses hθ hs hκX hP hP' ha hx) hW
  have hXZ : X ⊆ Z := subset_valuesAt hθL hκ hX hκX hW
  have hV : Vs κ ∈ X := hX.app_mem_of_defF hθL (F := fun z => Vs z) (by prove_in) hκX
  have hZY : ∀ z, z ∈ Z → z ∈ Vs κ → z ∈ Y := fun z hz hzκ => by
    obtain ⟨f, hf, hfn, a, ha, haκ, rfl⟩ := mem_valuesAt.1 hz
    obtain ⟨g₀, h1, h2⟩ := exists_fn (R := fun a y => y ∈ Vs κ ∧
      (app f a ∈ Vs κ → y = app f a)) (Vs κ) fun a _ => by
        by_cases h : app f a ∈ Vs κ
        · exact ⟨_, h, fun _ => rfl⟩
        · exact ⟨∅, ord_mem_Vs hκ (empty_mem_lim hκ), fun h' => (h h').elim⟩
    have h3 : g₀ ∈ Vs μ := isTrans_mem_Vs hμ (h1.isFunc fun a ha => (h2 a ha).1).1
      (prod_mem_Vs hμ (Vs_mem_Vs hμ hκμ) (Vs_mem_Vs hμ hκμ))
    obtain ⟨g, hg, hgμ, h4⟩ := hX.exists_mem (P := fun g => g ∈ Vs μ ∧ ∀ a, a ∈ Vs κ →
      app f a ∈ Vs κ → app g a = app f a) (by prove_in)
      ⟨g₀, Vs_mono hμ.1 hθL.1 (hθL.1.1 _ hμθ) _ h3, h3, fun a ha => (h2 a ha).2⟩
    rw [← h4 a haκ hzκ]
    exact hY.app_mem_of_defF hθL (F := fun a => app g a)
      (DefF.app hθL hY (.const hθL hY (hXY g (mem_inter.2 ⟨hg, hgμ⟩))) (.id hθL hY))
      (mem_inter.1 ha).1
  have hYZ : ∀ z, z ∈ Y → z ∈ Vs κ → z ∈ Z := fun z hz hzκ => by
    obtain ⟨e, he, h2, h3⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
      app f a = a) (by prove_in) ⟨lam (Vs κ) fun a => a, lam_mem_Vs hθL (hX.1 _ hV) (hX.1 _ hV)
        (by prove_def) fun a h => h, isFn_lam _, fun a ha => app_lam ha⟩
    exact mem_valuesAt.2 ⟨e, he, h2, z, mem_inter.2 ⟨hz, hsub z hzκ⟩, hzκ, (h3 z hzκ).symm⟩
  refine ⟨Z, hZ, hXZ, ?_⟩
  rwa [show Z ∩ sUnion a = Y ∩ sUnion a from ext fun z => by
    rw [mem_inter, mem_inter]
    exact ⟨fun h => ⟨hZY z h.1 (haκ z h.2), h.2⟩, fun h => ⟨hYZ z h.1 (haκ z h.2), h.2⟩⟩]

/-- `IsComplJonsson.chk` for countable models. -/
private theorem IsComplJonsson.chk_of_countable [Countable V] {α : V} (h : IsComplJonsson α)
    {ℚ : ForcingNotion V} (hPα : ℚ.P ∈ Vs α) (G : Generic ℚ) : IsComplJonsson (G.chkEmb α) := by
  let i := G.chkEmb
  have hαL : IsLim α := h.1.1.1
  have hαO := hαL.1
  have hαi : IsInacc (i α) := G.isInacc_chk h.1 hPα
  have hαL' : IsLim (i α) := hαi.1.1
  refine ⟨hαi, fun a ha => ?_⟩
  obtain ⟨haα, hst⟩ := mem_tow_none.1 ha
  -- a cardinal `κ < α` with `⋃ a ⊆ V_κ`, and its successor `μ`
  have hrO : IsOrd (rk a ∪ omega) := (isOrd_rk a).union isOrd_omega
  have hωr : omega ≼ᶜ rk a ∪ omega := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = csucc (rk a ∪ omega) := ⟨_, rfl⟩
  have hκ : SmallCard κ := hκd ▸ smallCard_csucc hωr
  have hκL : IsLim κ := hκ.1.1
  have hrκ : rk a ∪ omega ∈ κ := hκd ▸ mem_csucc_self hrO
  have hκα : κ ∈ i α := hκd ▸ csucc_mem_of_isInacc hαi
    (hαL'.1.union_mem ((mem_Vs hαL'.1).1 haα) hαi.2.1)
  have haκ : a ∈ Vs κ := (mem_Vs hκL.1).2 ((isOrd_rk a).mem_of_subset_of_mem hκL.1
    (fun z hz => mem_union.2 (.inl hz)) hrκ)
  have hμ : SmallCard (csucc κ) := smallCard_csucc (leC_of_subset (omega_subset_of_isLim hκL))
  have hκμ : κ ∈ csucc κ := mem_csucc_self hκL.1
  have hμα : csucc κ ∈ i α := csucc_mem_of_isInacc hαi hκα
  obtain ⟨μ, hμα₀, hμe⟩ := i.mem_map.1 hμα
  rw [hμe] at hμ hκμ
  refine isStatIn_iff.2 ⟨nonempty_iff.2 ⟨_, ord_mem_Vs hαL' hκα⟩,
    fun X hX => ((mem_sep).1 hX).1, fun F hF => ?_⟩
  let p := opair F (opair κ (i μ))
  obtain ⟨θ', hθ, hpθ⟩ := exists_smallCard_mem (hαL'.1.union (isOrd_rk p))
  obtain ⟨θ, rfl⟩ := G.exists_eq_chk_of_isOrd hθ.1.1.1
  have hθL : IsLim (i θ) := hθ.1.1
  have hαθ : i α ∈ i θ := hαL'.1.mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inl hz)) hpθ
  have hpθ : p ∈ Vs (i θ) := (mem_Vs hθL.1).2
    ((isOrd_rk p).mem_of_subset_of_mem hθL.1 (fun z hz => mem_union.2 (.inr hz)) hpθ)
  have hT : nmL ℚ.P μ ∪ omega ∈ Vs α := union_mem_Vs hαL (nmL_mem h.1.1 hPα hμα₀)
    (ord_mem_Vs hαL h.1.2.1)
  obtain ⟨X, hX, hpX, hXμ, hXα⟩ := exists_isElemSub_ext G (α := α) (μ := μ)
    (i.isLim_iff.1 hθL) ((i.isLim_iff.1 hθL).1.1 _ (i.mem_iff.1 hαθ)) (hαO.mem hμα₀) hpθ
    fun q => by
      let c := pkEq (nmL ℚ.P μ ∪ omega) omega
      have hs := suits_some_of_isInacc h.1 isCard_omega (Subset.refl _) h.1.2.1
      have hfit : Fits (some omega) (nmL ℚ.P μ ∪ omega) :=
        ⟨nonempty_iff.2 ⟨∅, mem_union.2 (.inr empty_mem_omega)⟩, fun κ hκ =>
          Option.some.inj hκ ▸ leC_of_subset fun z hz => mem_union.2 (.inr hz)⟩
      have hc : c ∈ tow none α := tow_some_subset_none α _ (hs.subs_mem hfit hT)
      obtain ⟨h1, h2⟩ := (h.2 c hc).stat
      obtain ⟨l, hl, hωl, hq⟩ := exists_isLim_omega_mem_Vs (opair (Vs α) q)
      have hαl : Vs α ∈ Vs l := isTrans_Vs hl.1 _ (isTrans_Vs hl.1 _ hq _
        (mem_upair.2 (.inl rfl))) _ (mem_upair.2 (.inl rfl))
      obtain ⟨Y, hY, hqY, h3⟩ := h1.exists_isElemSub_trace (h2 ▸ isTrans_Vs hl.1 _ hαl) hq
      rw [h2] at h3
      obtain ⟨-, h4, h5⟩ := (mem_sep (by prove_def)).1 h3
      have h6 : sUnion c = nmL ℚ.P μ ∪ omega := hs.sUnion_subs hfit
      rw [inter_sUnion_of_mem_Vs hαO (mem_tow_none.1 hc).1, h6] at h4
      rw [inter_Vs_inter hαO] at h5
      exact ⟨l, Y, hl, hωl, hY, (hY.of_opair_mem hl hqY).2, (leC_of_subset fun z hz =>
        mem_inter.2 ⟨(mem_inter.1 hz).1, mem_union.2 (.inl (mem_inter.1 hz).2)⟩).trans
          (mem_pkEq.1 h4).2.1, h5⟩
  obtain ⟨hFX, h2⟩ := hX.of_opair_mem hθL hpX
  obtain ⟨hκX, hμX⟩ := hX.of_opair_mem hθL h2
  obtain ⟨β, hβ, hβ'⟩ := hαi.sizeLt_of_mem (Vs_mem_Vs hαL' hκα)
  obtain ⟨Z, hZ, hXZ, hZa⟩ := exists_trace_ext hst hκL
    (isOrd_omega.mem_of_subset_of_mem hκL.1 (fun z hz => mem_union.2 (.inr hz)) hrκ)
    (sUnion_subset_Vs hκL.1 haκ) hμ.1.1 hκμ hθ (hθL.1.trans (hμe ▸ hμα) hαθ)
    ⟨β, hθL.1.trans hβ hαθ, hβ'⟩ hX hκX hμX hXμ
  refine ⟨Z ∩ Vs (i α), (mem_sep).2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2, ?_, ?_⟩,
    mem_power.2 fun z hz => (mem_inter.1 hz).2, hZ.closedSeq_inter hθL hθ.2.1 hF (hXZ F hFX)⟩
  · rwa [inter_sUnion_of_mem_Vs hαL'.1 haα]
  · rw [inter_Vs_inter hαL'.1]
    exact hXα.trans (leC_of_subset fun z hz =>
      mem_inter.2 ⟨hXZ z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)

/-- **Small extensions.** A completely Jónsson cardinal `α` remains completely Jónsson in the
extensions by partial orders `ℚ ∈ V_α`. Let `a ∈ V_κ` be a stationary set of `V[G]`, where
`κ < μ < α` are cardinals. By Definition 2.1 for the condition that consists of the countable sets
of names for elements of `V_μ`, some elementary submodel `Y` of a level of `V` contains only
countably many of these names and satisfies `|Y ∩ α| = α`. The values of the names in `Y` form an
elementary submodel `X` of a level of `V[G]` with a countable trace on `V_μ` and `|X ∩ α| = α`
(`exists_isElemSub_ext`). By `exists_trace_ext` it has an extension `Z` with `Z ∩ ⋃ a ∈ a`.

This argument needs generic filters over `V`, which exist if `V` is countable. The statement is
expressed by the forcing relation, so it holds for every `V`. -/
theorem IsComplJonsson.chk {α : V} (h : IsComplJonsson α) {ℚ : ForcingNotion V}
    (hPα : ℚ.P ∈ Vs α) (G : Generic ℚ) : IsComplJonsson (G.chkEmb α) := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 1 → _) => IsComplJonsson (c 0) := by prove_up
  obtain ⟨q, hq⟩ := G.exists_mem
  have h1 := up_of_countable (c := ![α, ℚ.P, ℚ.R, q])
    (P := fun _ c => IsComplJonsson (c 0) ∧ IsPoset (c 1) (c 2) ∧ c 1 ∈ Vs (c 0) ∧ c 3 ∈ c 1)
    (Q := fun _ c => Forces (c 1) (c 2) χ (c 3) fun _ => SetModel.chk (c 0)) (by prove_up)
    (UP.forces χ (.var 1) (.var 2) (.var 3) fun _ => by prove_up)
    ⟨h, ℚ.isPoset, hPα, G.mem_P hq⟩ fun S d _ ⟨h1, h2, h3, h4⟩ =>
      (forces_iff (ℙ := ⟨d 1, d 2, h2⟩)).2 ⟨h4, fun H _ =>
        (hχ ⟨H.Ext⟩ _).1 (h1.chk_of_countable h3 H)⟩
  exact (hχ ⟨G.Ext⟩ _).2 ((G.realize_iff χ _).2 ⟨q, hq, h1⟩)

end Larson2012
