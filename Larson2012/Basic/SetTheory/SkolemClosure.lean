module

public import Larson2012.Basic.SetTheory.SeqClosure
public import SetModel.SetTheory.RankAlgebra

/-!
# Closure properties of elementary submodels of rank-initial segments

Let `l` be a limit ordinal and `X` an elementary submodel of `(V_l, ∈, g, c)`, in the sense of
`IsElem`. The set `X` contains the natural numbers, the finite sequences of its elements, and `V_β`
for each ordinal `β ∈ X`. If `f ∈ X` is a function on the finite sequences of elements of `T`, then
`X ∩ T` is closed under `f`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {l g c X : V}

/-- An ordinal is a subset of the rank-initial segment of its height. -/
theorem ord_subset_Vs_self {α : V} (hα : IsOrd α) : α ⊆ Vs α := fun β hβ =>
  (mem_Vs hα).2 (by rwa [rk_ord (hα.mem hβ)])

section Functions

variable (hl : IsLim l) (hB : IsAlg (Vs l) g c) {F G : V → V}

attribute [defn3] SkF.succ SkF.app₂

include hl hB

@[defn3] theorem SkF.sUnion (hF : SkF (Vs l) g c F) :
    SkF (Vs l) g c fun x => SetModel.sUnion (F x) := by
  have key : SkF (Vs l) g c SetModel.sUnion := by
    refine SkF.of_graph hB (fun x hx => sUnion_mem_Vs hl hx) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l →
      (w ∈ psnd z ↔ ∃ y, y ∈ Vs l ∧ (y ∈ pfst z ∧ w ∈ y))).congr fun z hz => ?_
    have h1 : ∀ w, w ∈ SetModel.sUnion (pfst z) ↔ ∃ y, y ∈ Vs l ∧ (y ∈ pfst z ∧ w ∈ y) :=
      fun w => by
        rw [mem_sUnion]
        exact exists_congr fun y => ⟨fun h => ⟨hB.trans _ (hB.pfst_mem hz) y h.1, h⟩, fun h => h.2⟩
    refine ⟨fun h w _ => by rw [h, h1], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, h1]
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h'))
        fun h' => hw (hB.trans _ (sUnion_mem_Vs hl (hB.pfst_mem hz)) w h')
  exact key.comp hB hF

@[defn3] theorem SkF.upair' (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) :
    SkF (Vs l) g c fun x => SetModel.upair (F x) (G x) :=
  (by prove_sk : SkF (Vs l) g c fun x => SetModel.sUnion (opair (F x) (G x))).congr fun x _ =>
    ext fun z => by simp [opair]

@[defn3] theorem SkF.union' (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) :
    SkF (Vs l) g c fun x => F x ∪ G x :=
  (by prove_sk : SkF (Vs l) g c fun x => SetModel.sUnion (SetModel.upair (F x) (G x))).congr
    fun x _ => ext fun z => by simp

omit hl in
@[defn3] theorem SkF.empty' : SkF (Vs l) g c fun _ => ∅ := by
  obtain ⟨f, hf, h⟩ := (by prove_sk : SkP (Vs l) g c fun x => x = x)
  exact ⟨f, hf, fun x hx => ((h x hx).1 rfl).symm⟩

end Functions

/-! ### The levels of the cumulative hierarchy -/

variable (l) in
/-- The recursion equation of the function `α ↦ V_α` on `β + 1`, with quantifiers over `V_l`. -/
def IsVsRec (β r : V) : Prop := ∀ a, a ∈ Vs l → a ∈ succ β → ∀ w, w ∈ Vs l →
  (w ∈ app r a ↔ ∃ b, b ∈ Vs l ∧ (b ∈ a ∧ ∀ t, t ∈ Vs l → t ∈ w → t ∈ app r b))

theorem exists_isVsRec (hl : IsLim l) {β : V} (hβ : IsOrd β) (hβl : β ∈ l) :
    ∃ r, r ∈ Vs l ∧ IsVsRec l β r := by
  have hs : IsOrd (succ β) := hβ.succ
  have hsl : succ β ∈ l := hl.2.2 _ hβl
  have hr : lam (succ β) Vs ∈ Vs l := by
    refine isTrans_mem_Vs hl (fun p hp => ?_)
      (prod_mem_Vs hl (ord_mem_Vs hl hsl) (Vs_mem_Vs hl hsl))
    obtain ⟨a, ha, rfl⟩ := (isFn_lam _).mem_iff.1 hp
    rw [app_lam ha]
    exact opair_mem_prod.2 ⟨ha, (mem_Vs' (α := succ β)).2 ⟨a, ha, Subset.refl _⟩⟩
  refine ⟨_, hr, fun a _ ha w hw => ?_⟩
  rw [app_lam ha, mem_Vs']
  constructor
  · rintro ⟨b, hb, h⟩
    have hb' := hs.trans hb ha
    exact ⟨b, ord_mem_Vs hl (hl.1.trans hb' hsl), hb, fun t _ ht => by
      rw [app_lam hb']; exact h t ht⟩
  · rintro ⟨b, -, hb, h⟩
    rw [app_lam (hs.trans hb ha)] at h
    exact ⟨b, hb, fun t ht => h t (isTrans_Vs hl.1 _ hw t ht) ht⟩

theorem IsVsRec.app_eq {β r : V} (h : IsVsRec l β r) (hl : IsLim l) (hβ : IsOrd β) (hβl : β ∈ l)
    (hr : r ∈ Vs l) {a : V} (ha : a ∈ succ β) : app r a = Vs a := by
  have hs : IsOrd (succ β) := hβ.succ
  have hsl : succ β ∈ l := hl.2.2 _ hβl
  have hin : ∀ a, a ∈ succ β → a ∈ Vs l := fun a ha => ord_mem_Vs hl (hl.1.trans ha hsl)
  refine IsOrd.induction (P := fun a => a ∈ succ β → app r a = Vs a) (fun a _ ih ha => ?_)
    (hs.mem ha) (by prove_def) ha
  have h1 : ∀ w, w ∈ Vs l → (w ∈ app r a ↔ w ∈ Vs a) := fun w hw => by
    rw [h a (hin a ha) ha w hw, mem_Vs']
    refine exists_congr fun b => ⟨fun ⟨_, hb, h2⟩ => ⟨hb, fun t ht => ?_⟩, fun ⟨hb, h2⟩ =>
      ⟨hin b (hs.trans hb ha), hb, fun t _ ht => ?_⟩⟩
    · rw [← ih b hb (hs.trans hb ha)]
      exact h2 t (isTrans_Vs hl.1 _ hw t ht) ht
    · rw [ih b hb (hs.trans hb ha)]; exact h2 t ht
  refine ext fun w => ?_
  by_cases hw : w ∈ Vs l
  · exact h1 w hw
  · exact iff_of_false (fun h' => hw (isTrans_Vs hl.1 _ (app_mem_Vs hl hr) w h')) fun h' =>
      hw (isTrans_Vs hl.1 _ (Vs_mem_Vs hl (hl.1.trans ha hsl)) w h')

namespace IsElem

variable (hl : IsLim l) (hB : IsAlg (Vs l) g c) (hX : IsElem (Vs l) g c X)

include hB hX

omit hB in
/-- An elementary submodel is closed under the Skolem functions of its elements. -/
theorem skF_mem {F : V → V} (hF : SkF (Vs l) g c F) {x : V} (hx : x ∈ X) : F x ∈ X :=
  (isElem_iff.1 hX).skF hF hx

theorem empty_mem : ∅ ∈ X := by
  obtain ⟨x, hx⟩ := hX.2.1
  exact hX.skF_mem (F := fun _ => ∅) (by prove_sk) hx

omit hB in
theorem const_mem : c ∈ X := (isElem_iff.1 hX).const

omit hB in
theorem opair_mem {x y : V} (hx : x ∈ X) (hy : y ∈ X) : opair x y ∈ X := hX.2.2.1 x y hx hy

theorem pfst_mem {x : V} (hx : x ∈ X) : pfst x ∈ X := hX.skF_mem (SkF.fst hB .id) hx

theorem psnd_mem {x : V} (hx : x ∈ X) : psnd x ∈ X := hX.skF_mem (SkF.snd hB .id) hx

include hl

theorem app_mem {f x : V} (hf : f ∈ X) (hx : x ∈ X) : app f x ∈ X :=
  (isElem_iff.1 hX).app_mem hl hB hf hx

theorem succ_mem {x : V} (hx : x ∈ X) : succ x ∈ X := (isElem_iff.1 hX).succ_mem hl hB hx

theorem sUnion_mem {x : V} (hx : x ∈ X) : sUnion x ∈ X :=
  hX.skF_mem (F := sUnion) (by prove_sk) hx

theorem upair_mem {x y : V} (hx : x ∈ X) (hy : y ∈ X) : upair x y ∈ X := by
  simpa using hX.skF_mem (F := fun p => upair (pfst p) (psnd p)) (by prove_sk)
    (hX.opair_mem hx hy)

theorem union_mem {x y : V} (hx : x ∈ X) (hy : y ∈ X) : x ∪ y ∈ X := by
  simpa using hX.skF_mem (F := fun p => pfst p ∪ psnd p) (by prove_sk) (hX.opair_mem hx hy)

/-- An elementary submodel contains the natural numbers. -/
theorem omega_subset : omega ⊆ X := fun _ hn =>
  omega_induction (P := fun n => n ∈ X) (by prove_def) (hX.empty_mem hB)
    (fun _ _ ih => hX.succ_mem hl hB ih) hn

/-- An elementary submodel contains the finite sequences of its elements. -/
theorem FinSeq_subset : FinSeq X ⊆ X := fun s hs => by
  obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
  refine omega_induction (P := fun n => ∀ s, IsFunc s n X → s ∈ X) (by prove_def) (fun s hs => ?_)
    (fun n hn ih s hs => ?_) hn s hs
  · have h : s = ∅ := eq_empty_iff.2 fun p hp => by
      obtain ⟨a, ha, -⟩ := hs.isFn.mem_iff.1 hp
      exact notMem_empty a ha
    exact h ▸ hX.empty_mem hB
  · have hsub : n ⊆ succ n := fun i hi => mem_succ.2 (.inl hi)
    have h1 := ih _ (hs.rst hsub)
    have h2 : app s n ∈ X := hs.app_mem (by simp)
    have h3 : s = rst s n ∪ upair (opair n (app s n)) (opair n (app s n)) := ext fun p => by
      rw [mem_union, mem_upair, or_self, hs.isFn.mem_iff, (hs.rst hsub).isFn.mem_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases mem_succ.1 hi with hi | rfl
        · exact .inl ⟨i, hi, by rw [hs.app_rst hsub hi]⟩
        · exact .inr rfl
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, hsub i hi, by rw [hs.app_rst hsub hi]⟩
        · exact ⟨n, by simp, rfl⟩
    have h4 := hX.opair_mem (hX.omega_subset hl hB n hn) h2
    rw [h3]
    exact hX.union_mem hl hB h1 (hX.upair_mem hl hB h4 h4)

/-- The trace of an elementary submodel on `T` is closed under the functions on the finite sequences
of elements of `T` that are elements of the submodel. -/
theorem closedSeq_inter {f T : V} (hf : IsFunc f (FinSeq T) T) (hfX : f ∈ X) :
    ClosedSeq f (X ∩ T) := fun s hs => by
  have h1 : X ∩ T ⊆ X := fun z hz => (mem_inter.1 hz).1
  have h2 : X ∩ T ⊆ T := fun z hz => (mem_inter.1 hz).2
  exact mem_inter.2 ⟨hX.app_mem hl hB hfX
    (hX.FinSeq_subset hl hB _ (SetModel.FinSeq_subset h1 s hs)),
    hf.app_mem (SetModel.FinSeq_subset h2 s hs)⟩

/-- An elementary submodel of `V_l` contains `V_β` for each of its ordinals `β`. -/
theorem Vs_mem {β : V} (hβ : IsOrd β) (hβX : β ∈ X) : Vs β ∈ X := by
  have hβl : β ∈ l := by simpa [rk_ord hβ] using (mem_Vs hl.1).1 (hX.1 β hβX)
  obtain ⟨r, hrX, h⟩ := (isElem_iff.1 hX).exists_mem hB (P := IsVsRec l)
    (by unfold IsVsRec; prove_sk) hβX (exists_isVsRec hl hβ hβl)
  rw [← h.app_eq hl hβ hβl (hX.1 r hrX) (by simp)]
  exact hX.app_mem hl hB hrX hβX

/-- An elementary submodel of `V_l` contains the ranks of its elements. -/
theorem rk_mem {x : V} (hx : x ∈ X) : rk x ∈ X := by
  have hxl := (mem_Vs hl.1).1 (hX.1 x hx)
  have hr := isOrd_rk x
  have hin : ∀ {y z : V}, z ∈ Vs l → y ∈ z → y ∈ Vs l := fun hz hy => isTrans_Vs hl.1 _ hz _ hy
  have hlt : ∀ β, IsOrd β → (x ⊆ Vs β ↔ rk x ⊆ β) := fun β hβ =>
    ⟨fun h1 => rk_subset hβ fun y hy => (mem_Vs hβ).1 (h1 y hy),
      fun h1 y hy => (mem_Vs hβ).2 (h1 _ (SetModel.rk_mem hy))⟩
  obtain ⟨r, hrl, hrec⟩ := exists_isVsRec hl hr hxl
  obtain ⟨p, hp, ⟨h1, h2⟩, h3, h4, h5⟩ := (isElem_iff.1 hX).exists_mem hB
    (P := fun x p => ((∀ y, y ∈ Vs l → y ∈ pfst p → ∀ z, z ∈ Vs l → z ∈ y → z ∈ pfst p) ∧
      ∀ y, y ∈ Vs l → y ∈ pfst p → ∀ z, z ∈ Vs l → z ∈ y → ∀ w, w ∈ Vs l → w ∈ z → w ∈ y) ∧
      (IsVsRec l (pfst p) (psnd p) ∧ ((∀ t, t ∈ Vs l → t ∈ x → t ∈ app (psnd p) (pfst p)) ∧
      ∀ γ, γ ∈ Vs l → γ ∈ pfst p → ¬ ∀ t, t ∈ Vs l → t ∈ x → t ∈ app (psnd p) γ)))
    (by unfold IsVsRec; prove_sk) hx ⟨opair (rk x) r, opair_mem_Vs hl (ord_mem_Vs hl hxl) hrl, by
      simp only [pfst_opair, psnd_opair]
      refine ⟨⟨fun y _ hy z _ hz => hr.trans hz hy, fun y _ hy z _ hz w _ hw =>
        (hr.mem hy).trans hw hz⟩, hrec, fun t _ ht => ?_, fun γ _ hγ h => ?_⟩
      · rw [hrec.app_eq hl hr hxl hrl (by simp)]; exact (mem_Vs hr).2 (SetModel.rk_mem ht)
      · rw [hrec.app_eq hl hr hxl hrl (mem_succ.2 (.inl hγ))] at h
        exact mem_irrefl γ ((hlt γ (hr.mem hγ)).1 (fun t ht => h t (hin (hX.1 x hx) ht) ht) γ hγ)⟩
  have hpl := hX.1 _ (hX.pfst_mem hB hp)
  have ho : IsOrd (pfst p) := ⟨fun y hy z hz => h1 y (hin hpl hy) hy z (hin (hin hpl hy) hz) hz,
    fun y hy z hz w hw => h2 y (hin hpl hy) hy z (hin (hin hpl hy) hz) hz w
      (hin (hin (hin hpl hy) hz) hw) hw⟩
  have hol : pfst p ∈ l := by simpa [rk_ord ho] using (mem_Vs hl.1).1 hpl
  have happ := fun {a : V} => h3.app_eq (a := a) hl ho hol (hX.1 _ (hX.psnd_mem hB hp))
  have h6 : pfst p = rk x := by
    refine Subset.antisymm (fun γ hγ => ?_) ((hlt _ ho).1 fun t ht => ?_)
    · refine ((ho.mem hγ).mem_or_subset hr).resolve_right fun h7 => ?_
      refine h5 γ (hin hpl hγ) hγ fun t _ ht => ?_
      rw [happ (mem_succ.2 (.inl hγ))]
      exact (hlt γ (ho.mem hγ)).2 h7 t ht
    · rw [← happ (by simp)]; exact h4 t (hin (hX.1 x hx) ht) ht
  exact h6 ▸ hX.pfst_mem hB hp

end IsElem

end SetModel
