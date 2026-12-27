module

public import Larson2012.Sharps.InnerModels
public import Larson2012.Sharps.HomogeneousSets
public import SetModel.StationaryTower.HullPair

/-!
# Indiscernibles from an elementary embedding of a level of `L(A)` (Section 7)

Let `L_κ(A)` be a model of ZF, and let `j : L_κ(A) → L_κ(A)` be an elementary embedding that is the
identity on `A` and has the critical point `γ`. It is given by the elementary correspondence `ρ` of
the pairs `⟨j(x), x⟩` (`IsCrit`).

The embedding is the identity on `L_γ(A)` (`IsCrit.fix_Lv`), and `L_γ(A)` is a model of ZF
(`IsCrit.isZFs_Lv`). The ultrafilter on the subsets of `γ` in `L_κ(A)` that is given by the seed `γ`
plays the part of a normal measure. If the sequences of relations in the range of the embedding
reflect the homogeneity of `γ` to unboundedly many ordinals below `γ`, then the partition argument
gives remarkable indiscernibles for `L_γ(A)` that are unbounded in `γ` (`IsCrit.exists_isRem`). If
moreover the cofinality of `γ` is uncountable, then their theory has models `Γ(B, α)` for all `α`
(`IsCrit.exists_isEMTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A R r s x y z w α γ γ' δ κ ξ ρ : V}

/-- Let `ρ` be an elementary correspondence onto a transitive set. An element of its domain is fixed
if all its elements are fixed. -/
theorem _root_.SetModel.Cor.eq_of_fix {M M' : V} (h : Cor M M' ρ) (hM' : IsTrans M')
    (honto : ∀ y, y ∈ M' → ∃ x, opair x y ∈ ρ) (hxy : opair x y ∈ ρ)
    (hf : ∀ z, z ∈ x → opair z z ∈ ρ) : y = x := by
  refine ext fun z => ⟨fun hz => ?_, fun hz => (h.mem_iff (hf z hz) hxy).1 hz⟩
  obtain ⟨z', hz'⟩ := honto z (hM' _ (h.snd_mem hxy) z hz)
  have h1 := (h.mem_iff hz' hxy).2 hz
  rwa [← (h.eq_iff (hf z' h1) hz').1 rfl]

/-- The set `ρ` is the converse of an elementary embedding `j : L_κ(A) → L_κ(A)` that is the
identity on `A`, with the critical point `γ` and `γ' = j(γ)`. The range of `j`, which is the domain
of `ρ`, contains the elements that are definable in `L_κ(A)` from its elements. -/
structure IsCrit (A κ ρ γ γ' : V) : Prop where
  base : IsBase A
  isOrd : IsOrd κ
  isZFs : IsZFs (Lv A κ)
  cor : Cor (Lv A κ) (Lv A κ) ρ
  onto : ∀ y, y ∈ Lv A κ → ∃ x, opair x y ∈ ρ
  closed : dhull (Lv A κ) (dom ρ) ⊆ dom ρ
  fix_base : ∀ a, a ∈ A → opair a a ∈ ρ
  crit_mem : γ ∈ κ
  crit : opair γ' γ ∈ ρ
  lt : γ ∈ γ'
  fix : ∀ ξ, ξ ∈ γ → opair ξ ξ ∈ ρ

/-- The set `j(r)`, for the converse `ρ` of `j`. -/
noncomputable def preIm (A κ ρ r : V) : V := sUnion (sep (Lv A κ) fun x => opair x r ∈ ρ)

@[defn] protected theorem DT.preIm {f g k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k)
    (hl : DT l) : DT fun c => preIm (f c) (g c) (k c) (l c) := by
  unfold Larson2012.preIm; prove_def

/-- The relation that holds of `z` and `s` if `j(r)` holds of `z` and `s ⌢ γ`. -/
noncomputable def critRel (A κ ρ γ r : V) : V := sep (prod (sentences A) (FinSeq γ)) fun w =>
  opair (pfst w) (snoc (psnd w) γ) ∈ preIm A κ ρ r

@[defn] protected theorem DT.critRel {f g k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hk : DT k) (hl : DT l) (hm : DT m) :
    DT fun c => critRel (f c) (g c) (k c) (l c) (m c) := by
  unfold Larson2012.critRel; prove_def

theorem opair_mem_critRel (hz : z ∈ sentences A) (hs : s ∈ FinSeq γ) :
    opair z s ∈ critRel A κ ρ γ r ↔ opair z (snoc s γ) ∈ preIm A κ ρ r := by
  rw [critRel, mem_sep (by prove_def), pfst_opair, psnd_opair,
    and_iff_right (opair_mem_prod.2 ⟨hz, hs⟩)]

namespace IsCrit

variable (h : IsCrit A κ ρ γ γ')
include h

theorem dom_subset : dom ρ ⊆ Lv A κ := fun _ hx =>
  let ⟨_, hy⟩ := mem_dom.1 hx
  h.cor.fst_mem hy

theorem base_subset_dom : A ⊆ dom ρ := fun a ha => mem_dom.2 ⟨a, h.fix_base a ha⟩

/-- A set in the domain is fixed if all its elements are fixed. -/
theorem fix_of_subset (hx : x ∈ dom ρ) (hf : ∀ z, z ∈ x → opair z z ∈ ρ) : opair x x ∈ ρ := by
  obtain ⟨y, hy⟩ := mem_dom.1 hx
  rwa [h.cor.eq_of_fix (isTrans_Lv A κ) h.onto hy hf] at hy

theorem fix_opair (hx : opair x x ∈ ρ) (hy : opair y y ∈ ρ) :
    opair (opair x y) (opair x y) ∈ ρ := by
  have h1 := h.closed _ (opair_mem_dhull h.isZFs h.dom_subset
    (subset_dhull h.dom_subset _ (mem_dom.2 ⟨x, hx⟩))
    (subset_dhull h.dom_subset _ (mem_dom.2 ⟨y, hy⟩)))
  have h2 : ∀ {a b}, opair a a ∈ ρ → opair b b ∈ ρ → upair a b ∈ dom ρ → opair (upair a b)
      (upair a b) ∈ ρ := fun ha hb hd => h.fix_of_subset hd fun z hz => by
    rcases mem_upair.1 hz with rfl | rfl <;> assumption
  have h3 : ∀ {a b}, a ∈ dom ρ → b ∈ dom ρ → upair a b ∈ dom ρ := fun {a b} ha hb => by
    have := h.isZFs.isZF
    have ha' := subset_dhull h.dom_subset _ ha
    have hb' := subset_dhull h.dom_subset _ hb
    let a' : setSub (Lv A κ) := ⟨a, h.dom_subset _ ha⟩
    let b' : setSub (Lv A κ) := ⟨b, h.dom_subset _ hb⟩
    have h1 := mem_dhull_of_up h.dom_subset (P := fun _ v => v 2 = upair (v 0) (v 1)) (by prove_up)
      (v := ![a', b']) (fun i => by fin_cases i <;> [exact ha'; exact hb']) (x := upair a' b')
      fun z => Iff.rfl
    rw [show ((upair a' b' : setSub (Lv A κ)) : V) = upair a b from
      (setEmb h.isZFs.1).map_upair a' b'] at h1
    exact h.closed _ h1
  have hx' : x ∈ dom ρ := mem_dom.2 ⟨x, hx⟩
  have hy' : y ∈ dom ρ := mem_dom.2 ⟨y, hy⟩
  exact h2 (h2 hx hx (h3 hx' hx')) (h2 hx hy (h3 hx' hy')) (h3 (h3 hx' hx') (h3 hx' hy'))

/-- The hereditarily finite sets are fixed. -/
theorem fix_Vs_omega : ∀ x, x ∈ Vs (omega : V) → opair x x ∈ ρ := fun x hx => by
  have h1 : ∀ y, y ∈ Vs (omega : V) → y ∈ dom ρ := fun y hy =>
    h.closed _ (Vs_omega_subset_dhull h.isZFs h.dom_subset _ hy)
  obtain ⟨y, hy⟩ := mem_dom.1 (h1 x hx)
  have h2 := h.cor.eq_of_mem_Vs_omega (isTrans_Lv A κ) (fun y hy => mem_dom.1 (h1 y hy)) x hx y hy
  rwa [h2] at hy

/-- The finite sequences of fixed elements are fixed. -/
theorem fix_FinSeq {F : V} (hF : ∀ x, x ∈ F → opair x x ∈ ρ) (hs : s ∈ FinSeq F) :
    opair s s ∈ ρ := by
  refine h.fix_of_subset (h.closed _ (FinSeq_subset_dhull h.isZFs h.dom_subset _ (FinSeq_mono
    (fun x hx => subset_dhull h.dom_subset _ (mem_dom.2 ⟨x, hF x hx⟩)) _ hs))) fun z hz => ?_
  obtain ⟨hd, hs⟩ := mem_FinSeq_dom hs
  obtain ⟨i, hi, rfl⟩ := hs.isFn.mem_iff.1 hz
  exact h.fix_opair (h.fix_Vs_omega _ (mem_Vs_omega_of_mem_omega (isOrd_omega.trans hi hd)))
    (hF _ (hs.app_mem hi))

theorem fix_self : opair A A ∈ ρ := by
  obtain ⟨c, p, hc, hp, h1⟩ := h.base.defn
  refine h.fix_of_subset (h.closed _ (mem_dhull.2 ⟨c, p, hc, FinSeq_mono h.base_subset_dom _ hp,
    h1 κ h.isOrd h.isZFs⟩)) h.fix_base

/-! ### The critical point -/

theorem crit_isOrd : IsOrd γ := h.isOrd.mem h.crit_mem

theorem crit_notMem_dom : γ ∉ dom ρ := fun hd => by
  have h1 := h.fix_of_subset hd h.fix
  exact mem_irrefl γ ((h.cor.eq_iff h.crit h1).2 rfl ▸ h.lt)

/-- Every element that is the only one with a uniformly definable property with parameters in the
domain belongs to the domain. -/
theorem mem_dom_of_up [IsZF (setSub (Lv A κ))] {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hP : UP P) {v : Fin n → setSub (Lv A κ)} (hv : ∀ i, (v i : V) ∈ dom ρ) {x : setSub (Lv A κ)}
    (hx : ∀ z : setSub (Lv A κ), P ⟨setSub (Lv A κ)⟩ (Fin.snoc v z) ↔ z = x) : (x : V) ∈ dom ρ :=
  h.closed _ (mem_dhull_of_up h.dom_subset hP
    (fun i => subset_dhull h.dom_subset _ (hv i)) hx)

theorem omega_mem_crit : omega ∈ γ := by
  rcases isOrd_omega.trichotomy h.crit_isOrd with h1 | rfl | h1
  · exact h1
  · exact (h.crit_notMem_dom (h.closed _ (omega_mem_dhull h.isZFs h.dom_subset))).elim
  · exact (h.crit_notMem_dom (h.closed _ (omega_subset_dhull h.isZFs h.dom_subset _ h1))).elim

theorem crit_isLim : IsLim γ := by
  have := h.isZFs.isZF
  refine ⟨h.crit_isOrd, ⟨_, h.omega_mem_crit⟩, fun ξ hξ => ?_⟩
  have hξO := h.crit_isOrd.mem hξ
  have h1 : succ ξ ⊆ γ := fun z hz =>
    (mem_succ.1 hz).elim (h.crit_isOrd.1 _ hξ z) (· ▸ hξ)
  refine ((hξO.succ.subset_iff h.crit_isOrd).1 h1).resolve_right fun h2 => h.crit_notMem_dom ?_
  let ξ' : setSub (Lv A κ) := ⟨ξ, h.cor.fst_mem (h.fix ξ hξ)⟩
  have h3 := h.mem_dom_of_up (P := fun _ v => v 1 = succ (v 0)) (by prove_up)
    (v := ![ξ']) (fun i => by fin_cases i; exact mem_dom.2 ⟨ξ, h.fix ξ hξ⟩) (x := succ ξ')
    fun z => Iff.rfl
  rwa [show ((succ ξ' : setSub (Lv A κ)) : V) = succ ξ from (setEmb h.isZFs.1).map_succ ξ',
    h2] at h3

theorem Lv_crit_subset : Lv A γ ⊆ Lv A κ := Lv_mono (h.isOrd.1 _ h.crit_mem)

/-- **The elements of `L_γ(A)` are fixed.** An element of `L_{β+1}(A)` is definable from `A`, `β`, a
code of a formula and a finite sequence of elements of `L_β(A)`. -/
theorem fix_Lv : ∀ x, x ∈ Lv A γ → opair x x ∈ ρ := by
  have := h.isZFs.isZF
  have key : ∀ ξ, ξ ⊆ γ → ∀ x, x ∈ Lv A ξ → opair x x ∈ ρ := fun ξ =>
    mem_induction (P := fun ξ => ξ ⊆ γ → ∀ x, x ∈ Lv A ξ → opair x x ∈ ρ) (by prove_def)
      (fun ξ ih hξ x hx => by
        rcases mem_Lv.1 hx with hx | ⟨β, hβ, hx⟩
        · have hT : IsTrans (upair A A ∪ (A ∪ Vs omega)) := fun y hy z hz => by
            rcases mem_union.1 hy with hy | hy
            · rw [mem_upair, or_self] at hy
              exact mem_union.2 (.inr (mem_union.2 (.inl (hy ▸ hz))))
            · refine mem_union.2 (.inr ?_)
              rcases mem_union.1 hy with hy | hy
              · exact mem_union.2 (h.base.elem y hy z hz)
              · exact mem_union.2 (.inr (isTrans_Vs isOrd_omega y hy z hz))
          rcases mem_union.1 (tc_subset hT (fun z hz => mem_union.2 (.inl hz)) x hx) with hx | hx
          · rw [mem_upair, or_self] at hx; exact hx ▸ h.fix_self
          · exact (mem_union.1 hx).elim (h.fix_base x) (h.fix_Vs_omega x)
        · have hβγ := hξ β hβ
          have hβO := h.crit_isOrd.mem hβγ
          have ih' := ih β hβ (h.crit_isOrd.1 _ hβγ)
          have hxκ : x ∈ Lv A κ := h.Lv_crit_subset _ (mem_Lv.2 (.inr ⟨β, hβγ, hx⟩))
          obtain ⟨hxβ, c, hc, s, hs, h1⟩ := mem_PDef.1 hx
          refine h.fix_of_subset ?_ fun z hz => ih' z (hxβ z hz)
          have hc' := h.fix_Vs_omega c hc
          have hs' := h.fix_FinSeq ih' hs
          let e := setEmb h.isZFs.1
          let A' : setSub (Lv A κ) := ⟨A, self_mem_Lv A κ⟩
          let β' : setSub (Lv A κ) := ⟨β, h.cor.fst_mem (h.fix β hβγ)⟩
          let c' : setSub (Lv A κ) := ⟨c, h.cor.fst_mem hc'⟩
          let s' : setSub (Lv A κ) := ⟨s, h.cor.fst_mem hs'⟩
          have h2 := h.mem_dom_of_up (P := fun _ v => v 4 = sep (Lv (v 0) (v 1)) fun z =>
            snoc (v 3) z ∈ Sat (Lv (v 0) (v 1)) (v 2)) (by prove_up)
            (v := ![A', β', c', s']) (fun i => by
              fin_cases i
              exacts [mem_dom.2 ⟨A, h.fix_self⟩, mem_dom.2 ⟨β, h.fix β hβγ⟩, mem_dom.2 ⟨c, hc'⟩,
                mem_dom.2 ⟨s, hs'⟩])
            (x := sep (Lv A' β') fun z => snoc s' z ∈ Sat (Lv A' β') c') fun z => Iff.rfl
          have h3 : ((sep (Lv A' β') fun z => snoc s' z ∈ Sat (Lv A' β') c' :
              setSub (Lv A κ)) : V) = sep (Lv A β) fun z => snoc s z ∈ Sat (Lv A β) c := by
            refine (e.map_sep (P' := fun z => snoc (e s') z ∈ Sat (Lv (e A') (e β')) (e c'))
              fun w _ => ?_).trans (by rw [e.map_Lv]; rfl)
            rw [← e.map_snoc, ← e.map_Lv, ← e.map_Sat, e.mem_iff]
          rw [h3] at h2
          rwa [show x = sep (Lv A β) fun z => snoc s z ∈ Sat (Lv A β) c from ext fun z => by
            rw [mem_sep]
            exact ⟨fun hz => ⟨hxβ z hz, (h1 z (hxβ z hz)).1 hz⟩, fun hz => (h1 z hz.1).2 hz.2⟩])
      ξ
  exact key γ (Subset.refl _)

/-! ### The level `L_γ(A)` is a model of ZF -/

/-- Uniformly definable operations commute with the correspondence. -/
theorem rel_of_up [IsZF (setSub (Lv A κ))] {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hP : UP P) {v v' : Fin n → setSub (Lv A κ)} (hv : ∀ i, opair (v i : V) (v' i) ∈ ρ)
    {x y : setSub (Lv A κ)} (hx : ∀ z : setSub (Lv A κ), P ⟨setSub (Lv A κ)⟩ (Fin.snoc v z) ↔ z = x)
    (hy : ∀ z : setSub (Lv A κ), P ⟨setSub (Lv A κ)⟩ (Fin.snoc v' z) ↔ z = y) :
    opair (x : V) y ∈ ρ := by
  obtain ⟨w, hw⟩ := mem_dom.1 (h.mem_dom_of_up hP (fun i => mem_dom.2 ⟨_, hv i⟩) hx)
  have h1 := (h.cor.up_iff hP (c := Fin.snoc v x) (c' := Fin.snoc v' ⟨w, h.cor.snd_mem hw⟩)
    fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hw
      · simpa using hv i).1 ((hx x).2 rfl)
  have h2 := congrArg Subtype.val ((hy _).1 h1)
  exact (show w = y from h2) ▸ hw

/-- Every subset in `L_κ(A)` of an element of `L_γ(A)` is fixed. -/
theorem fix_of_subset_mem (hx : x ∈ Lv A γ) (hy : y ∈ Lv A κ) (hyx : y ⊆ x) : opair y y ∈ ρ := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  obtain ⟨w, hw⟩ := h.onto y hy
  have hxx := h.fix_Lv x hx
  have h1 : w ⊆ x := by
    have h2 := (h.cor.up_iff (P := fun _ v => v 0 ⊆ v 1) (by prove_up)
      (c := ![⟨w, h.cor.fst_mem hw⟩, ⟨x, h.cor.fst_mem hxx⟩])
      (c' := ![⟨y, hy⟩, ⟨x, h.cor.fst_mem hxx⟩]) fun i => by
        fin_cases i <;> [exact hw; exact hxx]).2 (e.subset_iff.1 hyx)
    exact e.subset_iff.2 h2
  have h2 := h.fix_of_subset (mem_dom.2 ⟨y, hw⟩) fun z hz =>
    h.fix_Lv z (isTrans_Lv A γ _ hx _ (h1 z hz))
  rw [(h.cor.eq_iff hw h2).1 rfl]; exact h2

theorem crit_Lv : opair (Lv A γ') (Lv A γ) ∈ ρ := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let A' : setSub (Lv A κ) := ⟨A, self_mem_Lv A κ⟩
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  let γ₁ : setSub (Lv A κ) := ⟨γ', h.cor.fst_mem h.crit⟩
  have h1 := h.rel_of_up (P := fun _ v => v 2 = Lv (v 0) (v 1)) (by prove_up) (v := ![A', γ₁])
    (v' := ![A', γ₀]) (fun i => by fin_cases i <;> [exact h.fix_self; exact h.crit])
    (x := Lv A' γ₁) (y := Lv A' γ₀) (fun z => Iff.rfl) fun z => Iff.rfl
  rwa [show ((Lv A' γ₁ : setSub (Lv A κ)) : V) = Lv A γ' from e.map_Lv A' γ₁,
    show ((Lv A' γ₀ : setSub (Lv A κ)) : V) = Lv A γ from e.map_Lv A' γ₀] at h1

theorem image_isLim : IsLim γ' := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  let γ₁ : setSub (Lv A κ) := ⟨γ', h.cor.fst_mem h.crit⟩
  have h1 := (h.cor.up_iff (P := fun _ v => IsLim (v 0)) (by prove_up) (c := ![γ₁]) (c' := ![γ₀])
    fun i => by fin_cases i; exact h.crit).2 (e.isLim_iff.1 h.crit_isLim)
  exact e.isLim_iff.2 h1

/-- A fixed element of `L_{γ'}(A)` belongs to `L_γ(A)`. -/
theorem mem_Lv_crit (hy : opair y y ∈ ρ) (hy' : y ∈ Lv A γ') : y ∈ Lv A γ :=
  (h.cor.mem_iff hy h.crit_Lv).1 hy'

theorem isLim : IsLim κ := h.isZFs.isLim h.isOrd

/-- **The level `L_γ(A)` at the critical point is a model of ZF.** The subsets in `L_γ(A)` of an
element of `L_γ(A)`, and the values of a function on this element, belong to some `L_δ(A)` with
`δ < γ`, because the image under the embedding belongs to `L_γ(A)` and `γ < j(γ)`. -/
theorem isZFs_Lv : IsZFs (Lv A γ) := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  have hγ := h.crit_isLim
  have hγO := hγ.1
  have hsub := h.Lv_crit_subset
  have hT := isTrans_Lv A γ
  have hlev : ∀ {x}, x ∈ Lv A γ → ∃ β, β ∈ γ ∧ x ∈ Lv A β := fun hx => by
    rw [Lv_lim hγ, mem_bigU] at hx; exact hx
  have hup : ∀ {β x}, β ∈ γ → x ∈ Lv A (succ β) → x ∈ Lv A γ :=
    fun hβ hx => Lv_mono (hγO.1 _ (hγ.2.2 _ hβ)) _ hx
  have hjoin : ∀ {x y}, x ∈ Lv A γ → y ∈ Lv A γ → ∃ β, β ∈ γ ∧ x ∈ Lv A β ∧ y ∈ Lv A β :=
      fun hx hy => by
    obtain ⟨β, hβ, hx⟩ := hlev hx
    obtain ⟨δ, hδ, hy⟩ := hlev hy
    exact ⟨β ∪ δ, hγO.union_mem hβ hδ, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx,
      Lv_mono (fun _ h => mem_union.2 (.inr h)) _ hy⟩
  have hγκ := h.isLim.2.2 _ h.crit_mem
  have hγκ' := h.isLim.2.2 _ hγκ
  have hlevκ : ∀ {δ}, δ ∈ κ → Lv A δ ⊆ Lv A κ := fun hδ => Lv_mono (h.isOrd.1 _ hδ)
  have hP : ∀ {D}, D ∈ PDef (Lv A γ) → D ∈ Lv A (succ γ) := fun hD => by rwa [Lv_succ hγO]
  let A' : setSub (Lv A κ) := ⟨A, self_mem_Lv A κ⟩
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  let γ₁ : setSub (Lv A κ) := ⟨γ', h.cor.fst_mem h.crit⟩
  have hsucc : ∀ {δ x}, IsOrd δ → x ∈ Lv A δ → x ∈ Lv A (succ δ) := fun _ hx =>
    Lv_mono (fun z hz => mem_succ.2 (.inl hz)) _ hx
  refine ⟨hT, ⟨Lv A omega, hup h.omega_mem_crit (Lv_mem_Lv_succ isOrd_omega), ?_, fun x hx => ?_⟩,
    fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_,
    fun D hD => ⟨fun a ha => ?_, fun a ha hD' => ?_⟩⟩
  · exact Lv_mono (isOrd_omega.1 _ (succ_mem_omega empty_mem_omega))
      _ (empty_mem_Lv_succ isOrd_empty)
  · rw [Lv_lim isLim_omega, mem_bigU] at hx
    obtain ⟨n, hn, hx⟩ := hx
    exact Lv_mono (isOrd_omega.1 _ (succ_mem_omega hn)) _ (succ_mem_Lv_succ (isOrd_omega.mem hn) hx)
  · obtain ⟨β, hβ, hx, hy⟩ := hjoin hx hy
    exact hup hβ (upair_mem_Lv_succ (hγO.mem hβ) hx hy)
  · obtain ⟨β, hβ, hx⟩ := hlev hx
    exact hup hβ (sUnion_mem_Lv_succ (hγO.mem hβ) hx)
  · -- power sets
    obtain ⟨b, hb⟩ : ∃ b, b = sep (Lv A γ) fun y => y ⊆ x := ⟨_, rfl⟩
    have h0 : ∀ y, y ∈ b ↔ y ∈ Lv A γ ∧ y ⊆ x := fun y => by rw [hb]; exact mem_sep
    have hxx := h.fix_Lv x hx
    let x' : setSub (Lv A κ) := ⟨x, h.cor.fst_mem hxx⟩
    have hLL := h.crit_Lv
    let N₀ : setSub (Lv A κ) := ⟨Lv A γ, h.cor.snd_mem hLL⟩
    let N₁ : setSub (Lv A κ) := ⟨Lv A γ', h.cor.fst_mem hLL⟩
    have h1 := h.rel_of_up (P := fun _ v => v 2 = sep (v 0) fun y => y ⊆ v 1) (by prove_up)
      (v := ![N₁, x']) (v' := ![N₀, x']) (fun i => by fin_cases i <;> [exact hLL; exact hxx])
      (x := sep N₁ fun y => y ⊆ x') (y := sep N₀ fun y => y ⊆ x') (fun z => Iff.rfl)
      fun z => Iff.rfl
    have h2 : ∀ N : setSub (Lv A κ), ((sep N fun y => y ⊆ x' : setSub (Lv A κ)) : V) =
        sep (N : V) fun y => y ⊆ x := fun N =>
      e.map_sep (P' := fun y => y ⊆ x) fun w _ => e.subset_iff (x := w) (y := x')
    rw [h2, h2] at h1
    change opair (sep (Lv A γ') fun y => y ⊆ x) (sep (Lv A γ) fun y => y ⊆ x) ∈ ρ at h1
    -- the image of the power set in `L_γ(A)` is the same set
    have h3 : (sep (Lv A γ') fun y => y ⊆ x) = b := ext fun y => by
      rw [mem_sep, h0]
      refine and_congr_left fun hyx => ⟨fun hy => ?_, fun hy => ?_⟩
      · exact h.mem_Lv_crit (h.fix_of_subset_mem hx (isTrans_Lv A κ _ (h.cor.fst_mem hLL) y hy)
          hyx) hy
      · exact Lv_mono (h.image_isLim.1.1 _ h.lt) _ hy
    rw [h3, ← hb] at h1
    have h4 := (h.cor.up_iff (P := fun _ v => ∃ δ, δ ∈ v 0 ∧ v 1 ⊆ Lv (v 2) δ) (by prove_up)
      (c := ![γ₁, ⟨b, h.cor.fst_mem h1⟩, A']) (c' := ![γ₀, ⟨b, h.cor.fst_mem h1⟩, A'])
      fun i => by fin_cases i; exacts [h.crit, h1, h.fix_self]).1
        ⟨γ₀, e.mem_iff.1 h.lt, e.subset_iff.1 (by
          rw [e.map_Lv]; exact fun y hy => ((h0 y).1 hy).1)⟩
    obtain ⟨δ, hδ, h5⟩ := h4
    replace hδ : (δ : V) ∈ γ := e.mem_iff.2 hδ
    replace h5 : b ⊆ Lv A (δ : V) := by
      have h6 := e.subset_iff.2 h5
      rwa [e.map_Lv] at h6
    obtain ⟨β, hβ, hx'⟩ := hlev hx
    have hβδ := hγO.union_mem hβ hδ
    have hx2 : x ∈ Lv A (β ∪ δ) := Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx'
    rw [← hb]
    refine hup hβδ (inL_of_subset_Lv (hγO.mem hβδ)
      (P := fun y => ∀ z, z ∈ y → z ∈ (⟨x, hx2⟩ : setSub (Lv A (β ∪ δ))))
      (fun y hy => Lv_mono (fun _ h => mem_union.2 (.inr h)) _ (h5 y hy)) (by prove_def)
      fun y => ?_)
    rw [h0, and_iff_right (Lv_mono (hγO.1 _ hβδ) _ y.property)]
    exact ⟨fun h z hz => SetModel.coe_mem_coe.1 (h z (SetModel.coe_mem_coe.2 hz)),
      fun h z hz => SetModel.coe_mem_coe.2 (h ⟨z, isTrans_Lv A _ _ y.property z hz⟩
        (SetModel.coe_mem_coe.1 hz))⟩
  · -- separation
    have h1 : a ∩ D ∈ Lv A (succ (succ γ)) :=
      inter_mem_Lv_succ hγO.succ (hsucc hγO ha) (hP hD)
    refine h.mem_Lv_crit (h.fix_of_subset_mem ha (hlevκ hγκ' _ h1)
      fun z hz => (mem_inter.1 hz).1) ?_
    have h2 := h.image_isLim
    exact Lv_mono (h2.1.1 _ (h2.2.2 _ (h2.2.2 _ h.lt))) _ h1
  · -- collection
    have hDκ : D ∈ Lv A κ := hlevκ hγκ _ (hP hD)
    obtain ⟨D₁, hD₁⟩ := h.onto D hDκ
    have haa := h.fix_Lv a ha
    let a' : setSub (Lv A κ) := ⟨a, h.cor.fst_mem haa⟩
    have h1 := (h.cor.up_iff (P := fun _ v => ∃ δ, δ ∈ v 0 ∧ ∀ x, x ∈ v 1 →
      ∃ y, y ∈ Lv (v 3) δ ∧ opair x y ∈ v 2) (by prove_up)
      (c := ![γ₁, a', ⟨D₁, h.cor.fst_mem hD₁⟩, A']) (c' := ![γ₀, a', ⟨D, hDκ⟩, A'])
      fun i => by fin_cases i; exacts [h.crit, haa, hD₁, h.fix_self]).1
        ⟨γ₀, e.mem_iff.1 h.lt, fun x hx => by
          obtain ⟨y, hy, hxy⟩ := hD' x (e.mem_iff.2 hx)
          have hN := (mem_PDef.1 hD).1 _ hxy
          refine ⟨⟨y, hsub _ hy⟩, e.mem_iff.1 (by rw [e.map_Lv]; exact hy), e.mem_iff.1 ?_⟩
          rw [e.map_opair]
          exact (h.cor.mem_iff (h.fix_Lv _ hN) hD₁).2 hxy⟩
    obtain ⟨δ, hδ, h2⟩ := h1
    replace hδ : (δ : V) ∈ γ := e.mem_iff.2 hδ
    refine ⟨Lv A (δ : V), hup hδ (Lv_mem_Lv_succ (hγO.mem hδ)), fun x hx => ?_⟩
    obtain ⟨y, hy, h3⟩ := h2 ⟨x, hsub _ (hT _ ha x hx)⟩ (e.mem_iff.1 hx)
    have hy' := e.mem_iff.2 hy
    have h3' := e.mem_iff.2 h3
    rw [e.map_Lv] at hy'
    rw [e.map_opair] at h3'
    exact ⟨y, hy', h3'⟩

/-! ### The relations `R_k` -/

theorem preIm_eq (hx : opair x r ∈ ρ) : preIm A κ ρ r = x := by
  have h1 : (sep (Lv A κ) fun x => opair x r ∈ ρ) = upair x x := ext fun z => by
    rw [mem_sep, mem_upair, or_self]
    exact ⟨fun hz => (h.cor.eq_iff hz.2 hx).2 rfl, fun hz => hz ▸ ⟨h.cor.fst_mem hx, hx⟩⟩
  rw [preIm, h1]
  exact ext fun z => by simp

theorem preIm_rel (hr : r ∈ Lv A κ) : opair (preIm A κ ρ r) r ∈ ρ := by
  obtain ⟨x, hx⟩ := h.onto r hr
  rwa [h.preIm_eq hx]

theorem fix_sentence (hz : z ∈ sentences A) : opair z z ∈ ρ := by
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  refine h.fix_opair (h.fix_Vs_omega c hc) (h.fix_FinSeq (fun x hx => ?_) hp)
  exact (mem_union.1 hx).elim (h.fix_base x) fun h' =>
    h.fix_Vs_omega x (mem_Vs_omega_of_mem_omega h')

theorem fix_pair (hz : z ∈ sentences A) (hs : s ∈ FinSeq γ) :
    opair (opair z s) (opair z s) ∈ ρ := h.fix_opair (h.fix_sentence hz) (h.fix_FinSeq h.fix hs)

theorem prod_mem : prod (sentences A) (FinSeq γ) ∈ Lv A κ := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let A' : setSub (Lv A κ) := ⟨A, self_mem_Lv A κ⟩
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  have h1 := (prod (sentences A') (FinSeq γ₀)).property
  rwa [show ((prod (sentences A') (FinSeq γ₀) : setSub (Lv A κ)) : V) =
    prod (sentences A) (FinSeq γ) from by
      refine (e.map_prod _ _).trans ?_
      rw [e.map_sentences, e.map_FinSeq]; rfl] at h1

theorem preIm_subset (hr : r ⊆ prod (sentences A) (FinSeq γ)) (hr' : r ∈ Lv A κ) :
    preIm A κ ρ r ⊆ prod (sentences A) (FinSeq γ') := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let A' : setSub (Lv A κ) := ⟨A, self_mem_Lv A κ⟩
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  let γ₁ : setSub (Lv A κ) := ⟨γ', h.cor.fst_mem h.crit⟩
  have hx := h.preIm_rel hr'
  have h0 : ∀ δ : setSub (Lv A κ), e (prod (sentences A') (FinSeq δ)) =
      prod (sentences A) (FinSeq (δ : V)) := fun δ => by
    rw [e.map_prod, e.map_sentences, e.map_FinSeq]; rfl
  have h1 := (h.cor.up_iff (P := fun _ v => v 0 ⊆ prod (sentences (v 1)) (FinSeq (v 2)))
    (by unfold sentences; prove_up) (c := ![⟨_, h.cor.fst_mem hx⟩, A', γ₁])
    (c' := ![⟨r, hr'⟩, A', γ₀])
    fun i => by fin_cases i; exacts [hx, h.fix_self, h.crit]).2 (e.subset_iff.1 ((h0 γ₀).symm ▸ hr))
  exact (h0 γ₁) ▸ e.subset_iff.2 h1

theorem critRel_mem (hr : r ∈ Lv A κ) : critRel A κ ρ γ r ∈ Lv A κ := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let Q : setSub (Lv A κ) := ⟨_, h.prod_mem⟩
  let γ₀ : setSub (Lv A κ) := ⟨γ, h.cor.snd_mem h.crit⟩
  let r' : setSub (Lv A κ) := ⟨_, h.cor.fst_mem (h.preIm_rel hr)⟩
  have h1 := (sep Q fun w => opair (pfst w) (snoc (psnd w) γ₀) ∈ r').property
  rwa [show ((sep Q fun w => opair (pfst w) (snoc (psnd w) γ₀) ∈ r' : setSub (Lv A κ)) : V) =
    critRel A κ ρ γ r from by
      refine (e.map_sep (P' := fun w => opair (pfst w) (snoc (psnd w) γ) ∈ preIm A κ ρ r)
        fun w _ => ?_)
      have h2 := e.mem_iff (x := opair (pfst w) (snoc (psnd w) γ₀)) (y := r')
      rwa [e.map_opair, e.map_pfst, e.map_snoc, e.map_psnd] at h2] at h1

theorem satRel_mem : satRel A γ ∈ Lv A κ := by
  have := h.isZFs.isZF
  let e := setEmb h.isZFs.1
  let Q : setSub (Lv A κ) := ⟨_, h.prod_mem⟩
  let S : setSub (Lv A κ) := ⟨_, h.cor.snd_mem h.crit_Lv⟩
  have h1 := (sep Q fun w => interp (psnd w) (psnd (pfst w)) ∈ Sat S (pfst (pfst w))).property
  rwa [show ((sep Q fun w => interp (psnd w) (psnd (pfst w)) ∈ Sat S (pfst (pfst w)) :
      setSub (Lv A κ)) : V) = satRel A γ from by
    refine (e.map_sep (P' := fun w => interp (psnd w) (psnd (pfst w)) ∈
      Sat (Lv A γ) (pfst (pfst w))) fun w _ => ?_)
    have h2 := e.mem_iff (x := interp (psnd w) (psnd (pfst w))) (y := Sat S (pfst (pfst w)))
    rwa [e.map_interp, e.map_Sat, e.map_pfst, e.map_pfst, e.map_psnd, e.map_psnd, e.map_pfst]
      at h2] at h1

/-- **Remarkable indiscernibles at a critical point.** Let `R_0` be the satisfaction relation of
`L_γ(A)`, and let `R_{k+1}(z, s)` say that `j(R_k)` holds of `z` and `s ⌢ γ`. These relations belong
to `L_κ(A)`. The ordinal `γ` is homogeneous for the sequence of the relations `j(R_k)`.

Suppose that each sequence `r` of relations of the range of `j` that has `γ` as a homogeneous
ordinal has homogeneous ordinals `ξ < γ` above every `α < γ`. Then the sequence of the relations
`j(R_k)` has unboundedly many homogeneous ordinals below `γ`. They are homogeneous for the relations
`R_k`, because `j` is the identity on the sentences and on the finite sequences of ordinals below
`γ`. -/
theorem exists_isRem (h2 : ∀ r, IsFn r omega → (∀ k, k ∈ (omega : V) → app r k ∈ dom ρ ∧
      app r k ⊆ prod (sentences A) (FinSeq γ')) → IsHomog (sentences A) r (upair γ γ) →
      ∀ α, α ∈ γ → ∃ ξ, ξ ∈ γ ∧ α ∈ ξ ∧ IsHomog (sentences A) r (upair ξ ξ)) :
    ∃ H, IsRem A γ H := by
  obtain ⟨R, hR0, hRs⟩ : ∃ R, app R ∅ = satRel A γ ∧ ∀ k, k ∈ (omega : V) →
      app R (succ k) = critRel A κ ρ γ (app R k) := by
    refine ⟨lam omega fun k => natRec (satRel A γ) (fun _ r => critRel A κ ρ γ r) k, ?_,
      fun k hk => ?_⟩
    · rw [app_lam empty_mem_omega (.natRec (by prove_def) (by prove_def) (by prove_def)),
        natRec_empty (by prove_def)]
    · rw [app_lam (succ_mem_omega hk) (.natRec (by prove_def) (by prove_def) (by prove_def)),
        app_lam hk (.natRec (by prove_def) (by prove_def) (by prove_def)),
        natRec_succ (H := fun _ r => critRel A κ ρ γ r) (by prove_def) hk]
  have hRm : ∀ k, k ∈ (omega : V) → app R k ∈ Lv A κ ∧
      app R k ⊆ prod (sentences A) (FinSeq γ) := fun k hk => by
    refine omega_induction (P := fun k => app R k ∈ Lv A κ ∧
      app R k ⊆ prod (sentences A) (FinSeq γ)) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hR0]; exact ⟨h.satRel_mem, fun w hw => ((mem_sep (by prove_def)).1 hw).1⟩
    · rw [hRs k hk]
      exact ⟨h.critRel_mem ih.1, fun w hw => ((mem_sep (by prove_def)).1 hw).1⟩
  obtain ⟨r, hr⟩ : ∃ r, r = lam omega fun k => preIm A κ ρ (app R k) := ⟨_, rfl⟩
  have hrk : ∀ {k}, k ∈ (omega : V) → app r k = preIm A κ ρ (app R k) := fun hk =>
    hr ▸ app_lam hk
  -- the relations `j(R_k)` and `R_k` agree on the fixed pairs
  have hag : ∀ {k z s}, k ∈ (omega : V) → z ∈ sentences A → s ∈ FinSeq γ →
      (opair z s ∈ app r k ↔ opair z s ∈ app R k) := fun {k z s} hk hz hs => by
    rw [hrk hk]
    exact h.cor.mem_iff (h.fix_pair hz hs) (h.preIm_rel (hRm k hk).1)
  have h3 : IsHomog (sentences A) r (upair γ γ) := fun k ξ s z hk hξ hs hz => by
    rw [mem_upair, or_self] at hξ
    subst hξ
    rw [hag (succ_mem_omega hk) hz hs, hRs k hk, opair_mem_critRel hz hs, hrk hk]
  have h4 := h2 r (hr ▸ isFn_lam _) (fun k hk => by
    rw [hrk hk]
    exact ⟨mem_dom.2 ⟨_, h.preIm_rel (hRm k hk).1⟩, h.preIm_subset (hRm k hk).2 (hRm k hk).1⟩) h3
  have hγO := h.crit_isOrd
  obtain ⟨H, hH⟩ : ∃ H, H = sep γ fun ξ => IsHomog (sentences A) r (upair ξ ξ) := ⟨_, rfl⟩
  have hH' : ∀ {ξ}, ξ ∈ H ↔ ξ ∈ γ ∧ IsHomog (sentences A) r (upair ξ ξ) := by
    rw [hH]; exact mem_sep
  refine ⟨H, isRem_of_homog (R := R) h.base.notMem hγO (fun ξ hξ => (hH'.1 hξ).1) (fun α hα => ?_)
    (fun k ξ s z hk hξ hs hz => ?_) hR0⟩
  · obtain ⟨ξ, h5, h6, h7⟩ := h4 α hα
    exact ⟨ξ, hH'.2 ⟨h5, h7⟩, h6⟩
  · obtain ⟨h5, h6⟩ := hH'.1 hξ
    have hs' := FinSeq_mono (hγO.1 _ h5) _ hs
    rw [← hag hk hz (snoc_mem_FinSeq hs' h5), ← hag (succ_mem_omega hk) hz hs']
    exact h6 k ξ s z hk (mem_upair.2 (.inl rfl)) hs hz

/-- **Existence from an elementary embedding.** Suppose that the critical point `γ` of `j` has
uncountable cofinality and that the sequences of relations of the range of `j` reflect the
homogeneity of `γ` as in `exists_isRem`. Then there is a theory with models `Γ(B, α)` for all
ordinals `α`. -/
theorem exists_isEMTheory (hDC : DC V)
    (h1 : ∀ f, IsFunc f omega γ → ∃ β, β ∈ γ ∧ ∀ k, k ∈ (omega : V) → app f k ∈ β)
    (h2 : ∀ r, IsFn r omega → (∀ k, k ∈ (omega : V) → app r k ∈ dom ρ ∧
      app r k ⊆ prod (sentences A) (FinSeq γ')) → IsHomog (sentences A) r (upair γ γ) →
      ∀ α, α ∈ γ → ∃ ξ, ξ ∈ γ ∧ α ∈ ξ ∧ IsHomog (sentences A) r (upair ξ ξ)) :
    ∃ B, IsEMTheory A B := by
  obtain ⟨H, hH⟩ := h.exists_isRem h2
  have hHO := hH.isOrd_mem h.crit_isOrd
  refine ⟨_, hH.isEMTheory h.crit_isOrd hDC h.base h.isZFs_Lv fun δ hδ hδ' => ?_⟩
  -- a countable set `H` would give a countable cofinal sequence
  refine ((isOrd_ot hHO).mem_or_subset hδ).resolve_left fun h3 => ?_
  have h4 : H ≼ᶜ omega := (leC_ot hHO).trans ((leC_of_subset (hδ.1 _ h3)).trans hδ')
  obtain ⟨ι₀, hι₀, -⟩ := hH.unbounded _ h.omega_mem_crit
  obtain ⟨f, hf, hf'⟩ := exists_isEnumOf h4 ⟨ι₀, hι₀⟩
  obtain ⟨β, hβ, h5⟩ := h1 f (hf.isFn.isFunc fun k hk => hH.subset _ (hf.app_mem hk))
  obtain ⟨ι, hι, h6⟩ := hH.unbounded β hβ
  obtain ⟨k, hk, rfl⟩ := hf' ι hι
  exact mem_asymm h6 (h5 k hk)

end IsCrit

end Larson2012
