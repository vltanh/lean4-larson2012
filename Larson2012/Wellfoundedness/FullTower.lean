module

public import Larson2012.Basic.Forcing.DenseEmbeddings
public import Larson2012.Basic.SetTheory.RestrictedEmbeddings
public import Larson2012.ChangModel.DirectLimit
public import Larson2012.External.Woodin.CountableTower
public import Larson2012.Wellfoundedness.Closure
public import SetModel.StationaryTower.Ordinals
public import SetModel.UniversallyBaire.HomogeneousTrees

/-!
# Two forms of the full tower

The conditions of the full tower `ℙ_{<δ}` of the notes are the stationary sets `a ∈ V_δ` with
`⋃ a ≠ ∅`, for functions on finite sequences. The conditions of the tower `towerP δ hl` of SetModel
are the stationary sets for functions on finite sets, and one of them is `{∅}`, the largest
condition. The first tower is a dense subset of the second one (`isDenseEmb_towF_towerP`). So the
two towers have the same generic extensions and isomorphic generic ultrapowers, and Theorem 2.5 and
Corollary 3.11 hold for the second one (`theorem2_5_towerP`, `corollary3_11_towerP`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {a δ : V}

/-- A set `a` that is stationary for functions on finite sets has traces of sets that are closed
under a given function on the finite sequences of a set `X ⊇ ⋃ a`, and contain a given point. -/
theorem exists_closedSeq_trace (ha : IsStat a) {X f x : V} (hX : sUnion a ⊆ X)
    (hf : IsFunc f (FinSeq X) X) (hx : x ∈ X) :
    ∃ A, A ⊆ X ∧ x ∈ A ∧ A ∩ sUnion a ∈ a ∧ ClosedSeq f A := by
  let c : V := opair f (opair x X)
  obtain ⟨l, g, hl, hcl, hB⟩ := exists_isAlg_mem c
  obtain ⟨χ, hχ, h1, -⟩ := exists_smallCard_above (sUnion a) (∅ : V)
  have hXl : X ∈ Vs l := by simpa [c] using hB.psnd_mem (hB.psnd_mem hcl)
  obtain ⟨N, hN, hcN, -, hNa⟩ := ha.exists_isElem hB hχ
    (fun y hy => let ⟨β, hβ, h⟩ := h1; ⟨β, hβ, (leC_of_subset (subset_sUnion hy)).trans h⟩)
    (Subset.trans hX (hB.trans _ hXl)) (S := upair c c)
    (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hcl) ⟨c, by simp⟩
    (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  have hc : c ∈ N := hcN c (by simp)
  have hfN : f ∈ N := by simpa [c] using hN.pfst_mem hB hc
  have hxN : x ∈ N := by simpa [c] using hN.pfst_mem hB (hN.psnd_mem hB hc)
  refine ⟨N ∩ X, fun z hz => (mem_inter.1 hz).2, mem_inter.2 ⟨hxN, hx⟩, ?_,
    hN.closedSeq_inter hl hB hf hfN⟩
  rwa [show (N ∩ X) ∩ sUnion a = N ∩ sUnion a from SetModel.ext fun z => by
    simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hX z h.2⟩, h.2⟩⟩]

/-- A set with a nonempty union that is stationary for functions on finite sets is stationary for
functions on finite sequences. -/
theorem stat_of_isStat (ha : IsStat a) (h : sUnion a ≠ ∅) : Stat a := by
  refine stat_iff.2 ⟨h, fun f hf => ?_⟩
  obtain ⟨x, hx⟩ := nonempty_iff.1 h
  obtain ⟨A, h1, -, h2, h3⟩ := exists_closedSeq_trace ha (Subset.refl _) hf hx
  exact ⟨A, by rwa [inter_eq_left_of h1] at h2, h3⟩

/-- A condition of the full tower of SetModel is a condition of the tower of the notes, or its union
is empty. -/
theorem mem_tow_or_of_mem_condP (ha : a ∈ condP δ) : a ∈ tow none δ ∨ sUnion a = ∅ ∧ ∅ ∈ a := by
  obtain ⟨h1, h2⟩ := mem_condP.1 ha
  by_cases h : sUnion a = ∅
  · obtain ⟨x, hx⟩ := h2.nonempty
    obtain rfl : x = ∅ := eq_empty_iff.2 fun z hz =>
      notMem_empty z (h ▸ mem_sUnion.2 ⟨x, hx, hz⟩)
    exact .inr ⟨h, hx⟩
  · exact .inl (mem_tow_none.2 ⟨h1, stat_of_isStat h2 h⟩)

theorem tow_subset_condP : tow none δ ⊆ condP δ := fun _ ha =>
  let ⟨h1, h2⟩ := mem_tow_none.1 ha; mem_condP.2 ⟨h1, h2.isStat⟩

/-- Every set is below a condition whose union is empty. -/
theorem pr_of_sUnion_eq_empty {b : V} (h : sUnion a = ∅) (h0 : ∅ ∈ a) : Pr b a :=
  ⟨h ▸ fun _ hz => (notMem_empty _ hz).elim, fun x _ => by
    rwa [h, show x ∩ ∅ = (∅ : V) from eq_empty_iff.2 fun z hz =>
      notMem_empty z (mem_inter.1 hz).2]⟩

/-- The full tower of the notes is a dense subset of the full tower of SetModel. -/
theorem isDenseEmb_towF_towerP (h : Suits none δ) :
    IsDenseEmb (towF none δ h) (towerP δ h.lim) (lam (tow none δ) fun a => a) := by
  have he : ∀ {a : V}, a ∈ tow none δ → app (lam (tow none δ) fun a => a) a = a :=
    fun ha => app_lam ha
  obtain ⟨X, hX, -, hX'⟩ := h.exists_fits (S := ∅) (ord_mem_Vs h.lim (empty_mem_lim h.lim))
  have hd : ∀ q, q ∈ condP δ → ∃ b, b ∈ tow none δ ∧ Pr b q := fun q hq =>
    (mem_tow_or_of_mem_condP hq).elim (fun h1 => ⟨q, h1, .refl q⟩) fun h1 =>
      ⟨_, h.subs_mem hX' hX, pr_of_sUnion_eq_empty h1.1 h1.2⟩
  refine ⟨(isFn_lam _).isFunc fun a ha => by rw [app_lam ha]; exact tow_subset_condP a ha,
    fun p q hpq => ?_, fun p q hp hq hc => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := le_towF.1 hpq
    rw [he h1, he h2]
    exact le_towerRel.2 ⟨tow_subset_condP _ h1, tow_subset_condP _ h2, h3⟩
  · obtain ⟨r, h1, h2⟩ := hc
    rw [he hp] at h1
    rw [he hq] at h2
    obtain ⟨h1, -, h3⟩ := le_towerRel.1 h1
    obtain ⟨b, hb, h4⟩ := hd r h1
    exact ⟨b, le_towF.2 ⟨hb, hp, h4.trans h3⟩, le_towF.2 ⟨hb, hq, h4.trans (le_towerRel.1 h2).2.2⟩⟩
  · obtain ⟨b, hb, h1⟩ := hd q hq
    exact ⟨b, hb, by rw [he hb]; exact le_towerRel.2 ⟨tow_subset_condP _ hb, hq, h1⟩⟩

section Transfer

variable {hl : IsLim δ} (J : Generic (towerP δ hl)) (h : Suits none δ)

/-- The generic filter on the tower of the notes that is given by one on the tower of SetModel. -/
noncomputable def towGen : Generic (towF none δ h) := (isDenseEmb_towF_towerP h).pull J

variable {J h}

theorem mem_towGen : a ∈ towGen J h ↔ a ∈ tow none δ ∧ a ∈ J := by
  refine ((isDenseEmb_towF_towerP h).mem_pull).trans (and_congr_right fun ha => ?_)
  rw [show app (lam (tow none δ) fun a => a) a = a from app_lam ha]

theorem towGen_subset (a : V) (ha : a ∈ (uf (towGen J h)).J) : a ∈ (J.uf (.full hl)).J :=
  (mem_towGen.1 ha).2

/-- Functions with domain in `J` that represent the same elements as functions with domain in the
generic filter on the tower of the notes: the functions with domain `{∅}` are extended to a given
condition `b`. -/
theorem liftUlt_towGen {b : V} (hb : b ∈ towGen J h) (f : (J.uf (.full hl)).Fnc) :
    (f.dm ∈ tow none δ → (∃ a, a ∈ towGen J h ∧ IsFn f.val a) ∧
      liftUlt towGen_subset (cl (towGen J h) f.val) = (J.uf (.full hl)).cls f) ∧
    (f.dm ∉ tow none δ →
      liftUlt towGen_subset (cl (towGen J h) (lam b fun x => app f.val (x ∩ sUnion (dom f.val)))) =
        (J.uf (.full hl)).cls f) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : f.dm ∈ towGen J h := mem_towGen.2 ⟨h1, f.dm_mem⟩
    refine ⟨⟨_, h2, f.isFn⟩, ?_⟩
    rw [cl_eq_cls h2 f.isFn, liftUlt_cls]; rfl
  · obtain ⟨h2, h3⟩ := (mem_tow_or_of_mem_condP (J.mem_P f.dm_mem)).resolve_left h1
    have hF : IsFn (lam b fun x => app f.val (x ∩ sUnion (dom f.val))) b := isFn_lam b
    rw [cl_eq_cls hb hF, liftUlt_cls]
    refine TowerUF.cls_eq.2 ⟨b, (mem_towGen.1 hb).2, ?_, pr_of_sUnion_eq_empty h2 h3,
      fun x hx => ?_⟩
    · rw [show (liftF towGen_subset (fncOf (towGen J h) hb hF)).dm = b from hF.dom_eq]
      exact .refl b
    · refine Eq.trans (b := app (lam b fun x => app f.val (x ∩ sUnion (dom f.val))) x) ?_
        (app_lam hx)
      rw [TowerUF.Fnc.ev, show (liftF towGen_subset (fncOf (towGen J h) hb hF)).dm = b from
        hF.dom_eq, inter_eq_left_of (subset_sUnion hx)]
      rfl

/-- The generic ultrapowers of the two towers are isomorphic. -/
theorem liftUlt_towGen_surjective :
    Function.Surjective (liftUlt (towGen_subset (J := J) (h := h))) := fun u => by
  obtain ⟨b, hb⟩ := (towGen J h).exists_mem
  obtain ⟨f, rfl⟩ := (J.uf (.full hl)).cls_surjective u
  by_cases h1 : f.dm ∈ tow none δ
  · exact ⟨_, ((liftUlt_towGen hb f).1 h1).2⟩
  · exact ⟨_, (liftUlt_towGen hb f).2 h1⟩

variable (J h)

/-- The generic extensions of the two towers are the same. -/
theorem exists_ext_towGen : ∃ (E : EndEmb (towGen J h).Ext J.Ext) (E' : EndEmb J.Ext (towGen J h).Ext),
    (∀ x, E (E' x) = x) ∧ (∀ x, E' (E x) = x) ∧ (∀ x, E ((towGen J h).chkEmb x) = J.chkEmb x) ∧
      ∀ x, E' (J.chkEmb x) = (towGen J h).chkEmb x := by
  obtain ⟨E, hE, hE'⟩ := (isDenseEmb_towF_towerP h).exists_ext_pull J
  obtain ⟨F, h1, h2⟩ := exists_inv_of_surjective E hE'
  exact ⟨E, F, h2, h1, hE, fun x => by rw [← hE x]; exact h1 _⟩

variable {J h}

/-- The collapse of the generic ultrapower by the tower of SetModel is one of the generic ultrapower
by the tower of the notes. -/
theorem exists_isCollOf_towGen {π : (J.uf (.full hl)).Ult → J.Ext} (hπ : J.IsCollapse (.full hl) π) :
    ∃ (E : EndEmb (towGen J h).Ext J.Ext) (E' : EndEmb J.Ext (towGen J h).Ext)
      (ρ : (uf (towGen J h)).Ult → (towGen J h).Ext),
      (∀ x, E (E' x) = x) ∧ (∀ x, E' (E x) = x) ∧ (∀ x, E ((towGen J h).chkEmb x) = J.chkEmb x) ∧
      (∀ x, E' (J.chkEmb x) = (towGen J h).chkEmb x) ∧ IsCollOf (towGen J h) ρ ∧
      ∀ u, E (ρ u) = π (liftUlt towGen_subset u) := by
  obtain ⟨E, E', hEE', hE'E, hE, hE'⟩ := exists_ext_towGen J h
  let Φ := liftUlt (towGen_subset (J := J) (h := h))
  let ρ : (uf (towGen J h)).Ult → (towGen J h).Ext := fun u => E' (π (Φ u))
  have hρ : ∀ u, E (ρ u) = π (Φ u) := fun u => hEE' _
  refine ⟨E, E', ρ, hEE', hE'E, hE, hE', ⟨fun x y => ?_, fun x z hz => ?_, fun S => ?_⟩, hρ⟩
  · rw [← E.mem_iff, hρ, hρ, hπ.mem_iff]; exact emb_mem_iff Φ
  · rw [← E.mem_iff, hρ] at hz
    obtain ⟨y, hy⟩ := hπ.trans _ _ hz
    obtain ⟨y, rfl⟩ := liftUlt_towGen_surjective (h := h) y
    exact ⟨y, by rw [← hE'E z, hy]⟩
  · obtain ⟨g, hg⟩ := hπ.amenable S
    refine ⟨E' g, fun f hf ⟨a, ha, hfa⟩ y => ?_⟩
    rw [← E.mem_iff, hEE', E.map_opair, hE]
    refine (hg ⟨f, a, (mem_towGen.1 ha).2, hfa⟩ hf (E y)).trans ?_
    rw [cl_eq_cls ha hfa, show (J.uf (.full hl)).cls ⟨f, a, (mem_towGen.1 ha).2, hfa⟩ =
      Φ ((uf (towGen J h)).cls (fncOf (towGen J h) ha hfa)) from
        (liftUlt_cls (towGen_subset (J := J) (h := h)) (fncOf (towGen J h) ha hfa)).symm, ← hρ]
    exact ⟨fun h => E.inj h, fun h => congrArg E h⟩

end Transfer

/-- **Corollary 3.11 for the full tower of SetModel.** Suppose that `δ` is a Woodin cardinal and `J`
is a generic filter on `towerP δ hl`. The generic ultrapower has a transitive collapse. For the
collapse `π`, the embedding `j : V → M` satisfies `j(δ) = δ`, and `M` is closed under sequences of
length less than `δ` in `V[J]`. -/
theorem corollary3_11_towerP (hδ : IsWoodin δ) {hl : IsLim δ} (J : Generic (towerP δ hl)) :
    (∃ π, J.IsCollapse (.full hl) π) ∧ ∀ π, J.IsCollapse (.full hl) π →
      π ((J.uf (.full hl)).j δ) = J.chkEmb δ ∧
      ∀ γ, γ ∈ δ → ∀ s : J.Ext, IsFn s (J.chkEmb γ) →
        (∀ y, y ∈ ran s → ∃ u, y = π u) → ∃ u, s = π u := by
  have h : Suits none δ := ⟨hl, hδ.1.2.1, fun κ hκ => by cases hκ⟩
  let K := towGen J h
  obtain ⟨E, E', hEE', hE'E, hE, hE'⟩ := exists_ext_towGen J h
  let Φ := liftUlt (towGen_subset (J := J) (h := h))
  have hΦ : ∀ x y, Φ x ∈ Φ y ↔ x ∈ y := fun _ _ => emb_mem_iff Φ
  have hΦs : Function.Surjective Φ := liftUlt_towGen_surjective
  obtain ⟨hc, π₀, hπ₀, -⟩ := corollary3_11 hδ K
  constructor
  · -- the collapse
    let Ψ := Function.surjInv hΦs
    have hΨ : ∀ u, Φ (Ψ u) = u := Function.surjInv_eq hΦs
    have hΨ' : ∀ x, Ψ (Φ x) = x := fun x => Φ.injective (hΨ _)
    obtain ⟨b, hb⟩ := K.exists_mem
    let L' : V → V := fun f => lam b fun x => app f (x ∩ sUnion (dom f))
    have hL : ∀ f, IsFn (L' f) b := fun f => isFn_lam b
    refine ⟨fun u => E (π₀ (Ψ u)), ⟨fun x y => ?_, fun x z hz => ?_, fun S => ?_⟩⟩
    · rw [E.mem_iff, hπ₀.mem_iff, ← hΦ, hΨ, hΨ]
    · obtain ⟨z, hz₁, rfl⟩ := E.mem_map.1 hz
      obtain ⟨y, rfl⟩ := hπ₀.trans _ _ hz₁
      exact ⟨Φ y, by rw [hΨ']⟩
    · obtain ⟨g, hg⟩ := hπ₀.amenable (S ∪ repl S L')
      let i := J.chkEmb
      let T : V := tow none δ
      refine ⟨sep (prod (i S) (ran (E g))) fun z => (dom (pfst z) ∈ i T ∧ z ∈ E g) ∨
        (dom (pfst z) ∉ i T ∧ opair (app (i (lam S L')) (pfst z)) (psnd z) ∈ E g), fun f hf y => ?_⟩
      have hL1 : app (i (lam S L')) (i f.val) = i (L' f.val) := by
        rw [← i.map_app, app_lam hf]
      have hdm : dom (i f.val) ∈ i T ↔ f.dm ∈ T := by
        rw [← i.map_dom, i.mem_iff]; rfl
      have key : ∀ f' : V, f' ∈ S ∪ repl S L' → (∃ a, a ∈ K ∧ IsFn f' a) → ∀ y,
          opair (i f') y ∈ E g ↔ y = E (π₀ (cl K f')) := fun f' h1 h2 y => by
        rw [← hEE' y, ← hE f', ← E.map_opair, E.mem_iff, hg f' h1 h2]
        exact ⟨fun h => congrArg E h, fun h => E.inj h⟩
      obtain ⟨h1, h2⟩ := liftUlt_towGen hb f
      have h3 : opair (i f.val) y ∈ sep (prod (i S) (ran (E g))) (fun z => (dom (pfst z) ∈ i T ∧ z ∈ E g) ∨
        (dom (pfst z) ∉ i T ∧ opair (app (i (lam S L')) (pfst z)) (psnd z) ∈ E g)) ↔
          (f.dm ∈ T ∧ opair (i f.val) y ∈ E g) ∨ (f.dm ∉ T ∧ opair (i (L' f.val)) y ∈ E g) := by
        rw [mem_sep, pfst_opair, psnd_opair, hdm, hL1, opair_mem_prod, i.mem_iff]
        refine ⟨fun h => h.2, fun h => ⟨⟨hf, ?_⟩, h⟩⟩
        rcases h with h | h
        exacts [mem_ran.2 ⟨_, h.2⟩, mem_ran.2 ⟨_, h.2⟩]
      refine h3.trans ?_
      by_cases h4 : f.dm ∈ T
      · obtain ⟨h5, h6⟩ := h1 h4
        rw [key _ (mem_union.2 (.inl hf)) h5, ← h6, hΨ']
        simp only [h4, true_and, not_true_eq_false, false_and, or_false]
        exact Iff.rfl
      · rw [key _ (mem_union.2 (.inr ((mem_repl).2 ⟨_, hf, rfl⟩))) ⟨b, hb, hL _⟩, ← h2 h4, hΨ']
        simp only [h4, not_false_eq_true, true_and, false_and, false_or]
        exact Iff.rfl
  · intro π hπ
    obtain ⟨E, E', ρ, hEE', hE'E, hE, hE', hρc, hρ⟩ := exists_isCollOf_towGen (h := h) hπ
    refine ⟨?_, fun γ hγ s hs hv => ?_⟩
    · have h1 := hρc.map_isOrdOf (theorem2_5_reg hδ.isLimJonsson hδ.1.1 K)
      rw [← liftUlt_j (towGen_subset (J := J) (h := h)) δ, ← hE δ, ← h1]
      exact (hρ _).symm
    · obtain ⟨u, hu⟩ := hρc.exists_eq_of_isFn (hc γ hγ) hγ (s := E' s)
        (by rw [← hE' γ]; exact E'.isFn_iff.2 hs) fun y hy => by
          rw [← E.mem_iff, E.map_ran, hEE'] at hy
          obtain ⟨u, hu⟩ := hv _ hy
          obtain ⟨u, rfl⟩ := hΦs u
          exact ⟨u, E.inj (hu.trans (hρ u).symm)⟩
      exact ⟨Φ u, by rw [← hρ, ← hu, hEE']⟩

/-- **Theorem 2.5 for the full tower of SetModel.** For a Woodin cardinal `δ`, a generic filter `J`
on `towerP δ hl` and the collapse `π` of the generic ultrapower, `j(λ) = λ` for cofinally many
`λ < δ`. -/
theorem theorem2_5_towerP (hδ : IsWoodin δ) {hl : IsLim δ} {J : Generic (towerP δ hl)}
    {π : (J.uf (.full hl)).Ult → J.Ext} (hπ : J.IsCollapse (.full hl) π) :
    ∀ β, β ∈ δ → ∃ l, l ∈ δ ∧ β ∈ l ∧ π ((J.uf (.full hl)).j l) = J.chkEmb l := fun β hβ => by
  have h : Suits none δ := ⟨hl, hδ.1.2.1, fun κ hκ => by cases hκ⟩
  obtain ⟨E, E', ρ, -, -, hE, -, hρc, hρ⟩ := exists_isCollOf_towGen (h := h) hπ
  obtain ⟨l, h1, h2, h3⟩ := theorem2_5 hδ.isLimJonsson (towGen J h) β hβ
  refine ⟨l, h1, h2, ?_⟩
  rw [← liftUlt_j (towGen_subset (J := J) (h := h)) l, ← hE l, ← hρc.map_wf (ord_mem_Vs hl h1), ← h3]
  exact (hρ _).symm

end Larson2012
