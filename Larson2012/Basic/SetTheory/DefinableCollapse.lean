module

public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.Basic.SetTheory.FiniteSequences
public import Larson2012.Basic.SetTheory.SkolemClosure
public import SetModel.SetTheory.ConstructibleChoice

/-!
# Definability over an elementary submodel and over its transitive collapse

* `mem_Sat_iso`: an isomorphism of `(M, ∈)` and `(N, ∈)` preserves the satisfaction of the formulas
  of the model.
* `IsElemSub.mem_Sat_clp`: so the transitive collapse of `X ≺ V_l` preserves satisfaction.
* `IsElem.isElemSub`: an elementary submodel of `(V_l, ∈, g, c)`, where `g` is a choice function and
  `c` a constant, is an elementary submodel of `(V_l, ∈)`.
* `IsElemSub.exists_inL_col`: let `M` be the transitive collapse of `X ≺ V_l`. The image in `M` of a
  predicate on `X` that is defined over `V_l` with a parameter in `X` belongs to `L(M)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

section Iso

variable {M N j : V}

private theorem app_of_notMem {s i k : V} (hs : IsFn s k) (h : i ∉ k) : app s i = ∅ :=
  eq_empty_iff.2 fun z hz => by
    obtain ⟨y, hy, -⟩ := mem_app.1 hz
    obtain ⟨a, ha, h1⟩ := hs.mem_iff.1 hy
    exact h ((opair_inj.1 h1).1 ▸ ha)

/-- The composition of a function with a longer sequence. -/
theorem cmp_snoc {s x k A : V} (hs : IsFunc s k A) (hx : x ∈ A) :
    cmp j (snoc s x) = snoc (cmp j s) (app j x) := by
  have hj : ∀ {t m}, IsFunc t m A → IsFunc (cmp j t) m (repl A (app j)) := fun ht =>
    isFunc_cmp ht fun a ha => mem_repl_of_mem ha (by prove_def)
  have h1 : app j x ∈ repl A (app j) := mem_repl_of_mem hx (by prove_def)
  refine (hj (isFunc_snoc hs hx)).ext (isFunc_snoc (hj hs) h1) fun i hi => ?_
  rw [app_cmp (isFunc_snoc hs hx) hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem hs hx hi, app_snoc_of_mem (hj hs) h1 hi, app_cmp hs hi]
  · rw [app_snoc_last hs hx, app_snoc_last (hj hs) h1]

/-- **Isomorphisms preserve satisfaction.** Let `j` be an isomorphism of `(M, ∈)` and `(N, ∈)` with
`j(∅) = ∅`. Then a finite sequence satisfies a formula in `(M, ∈)` if and only if its image
satisfies the formula in `(N, ∈)`. -/
theorem mem_Sat_iso (hj : IsFunc j M N) (hs : ∀ y, y ∈ N → ∃ x, x ∈ M ∧ app j x = y)
    (hm : ∀ x y, x ∈ M → y ∈ M → (app j x ∈ app j y ↔ x ∈ y))
    (hi : ∀ x y, x ∈ M → y ∈ M → app j x = app j y → x = y) (h0 : ∅ ∈ M) (h0' : app j ∅ = ∅)
    (c : V) : c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (cmp j s ∈ Sat N c ↔ s ∈ Sat M c) := by
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M →
    (cmp j s ∈ Sat N c ↔ s ∈ Sat M c)) (fun c ih hc s hsM => ?_) c
  have hsN : cmp j s ∈ FinSeq N := cmp_mem_FinSeq hsM fun a ha => hj.app_mem ha
  obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 hsM
  have hv : ∀ i, app s i ∈ M ∧ app (cmp j s) i = app j (app s i) := fun i => by
    by_cases h1 : i ∈ k
    · exact ⟨hsk.app_mem h1, app_cmp hsk h1⟩
    · rw [app_of_notMem hsk.isFn h1, app_of_notMem (isFn_cmp hsk) h1, h0']
      exact ⟨h0, rfl⟩
  rcases code_cases c with ⟨i, l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | h2
  · rw [mem_Sat_eq hsN, mem_Sat_eq hsM, (hv i).2, (hv l).2]
    exact ⟨hi _ _ (hv i).1 (hv l).1, congrArg _⟩
  · rw [mem_Sat_mem hsN, mem_Sat_mem hsM, (hv i).2, (hv l).2]
    exact hm _ _ (hv i).1 (hv l).1
  · obtain ⟨ha, hb⟩ := mem_Vs_omega_of_opair (mem_Vs_omega_of_opair hc).2
    rw [mem_Sat_imp hsN, mem_Sat_imp hsM, ih a mem_tc_opair_left ha s hsM,
      ih b mem_tc_opair_right hb s hsM]
  · have ha := (mem_Vs_omega_of_opair hc).2
    rw [mem_Sat_all hsN, mem_Sat_all hsM]
    have h3 : ∀ x, x ∈ M → (snoc (cmp j s) (app j x) ∈ Sat N a ↔ snoc s x ∈ Sat M a) :=
      fun x hx => cmp_snoc hsk hx ▸ ih a mem_tc_opair ha _ (snoc_mem_FinSeq hsM hx)
    refine ⟨fun h x hx => (h3 x hx).1 (h _ (hj.app_mem hx)), fun h y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hs y hy
    exact (h3 x hx).2 (h x hx)
  · exact iff_of_false (h2 _ _) (h2 _ _)

end Iso

section Elem

variable {l g c X : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c)

include hl hB

theorem skF_of_mem_omega {k : V} (hk : k ∈ (omega : V)) : SkF (Vs l) g c fun _ => k :=
  omega_induction (P := fun k => SkF (Vs l) g c fun _ => k) (by unfold SkF; prove_def)
    (SkF.empty' hB) (fun _ _ ih => ih.succ hl hB) hk

/-- The truth of a formula in `(V_l, ∈)`, for the sequences of a fixed length, is given by a Skolem
function. -/
theorem exists_sk_Sat (a : V) : a ∈ Vs (omega : V) → ∀ k, k ∈ (omega : V) →
    ∃ f, f ∈ Sk (Vs l) g c ∧ ∀ s, IsFunc s k (Vs l) → (s ∈ Sat (Vs l) a ↔ app f s = ∅) := by
  refine tc_induction (P := fun a => a ∈ Vs (omega : V) → ∀ k, k ∈ (omega : V) →
    ∃ f, f ∈ Sk (Vs l) g c ∧ ∀ s, IsFunc s k (Vs l) → (s ∈ Sat (Vs l) a ↔ app f s = ∅))
    (fun a ih ha k hk => ?_) a
  have h0 : ∀ {s}, IsFunc s k (Vs l) → s ∈ FinSeq (Vs l) := fun hs => mem_FinSeq.2 ⟨k, hk, hs⟩
  have h1 : ∀ {s}, IsFunc s k (Vs l) → s ∈ Vs l := fun hs =>
    IsElem.FinSeq_subset hl hB (g := g) (c := c) ⟨Subset.refl _, ⟨_, hB.empty_mem⟩,
      hB.opair_mem, fun f hf x hx => Sk.app_mem hB hf hx⟩ _ (h0 hs)
  -- the values of the variables
  have hv : ∀ i, ∃ F : V → V, SkF (Vs l) g c F ∧ ∀ s, IsFunc s k (Vs l) → app s i = F s :=
      fun i => by
    by_cases hi : i ∈ k
    · have hc := skF_of_mem_omega hl hB (isOrd_omega.1 k hk i hi)
      exact ⟨fun s => app s i, SkF.app₂ hl hB .id hc, fun _ _ => rfl⟩
    · exact ⟨fun _ => ∅, SkF.empty' hB, fun s hs => app_of_notMem hs.isFn hi⟩
  rcases code_cases a with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | h2
  · obtain ⟨F, hF, h2⟩ := hv i
    obtain ⟨G, hG, h3⟩ := hv j
    obtain ⟨r, hr, h4⟩ := SkP.eq hB hF hG
    exact ⟨r, hr, fun s hs => by rw [mem_Sat_eq (h0 hs), h2 s hs, h3 s hs]; exact h4 s (h1 hs)⟩
  · obtain ⟨F, hF, h2⟩ := hv i
    obtain ⟨G, hG, h3⟩ := hv j
    obtain ⟨r, hr, h4⟩ := SkP.mem hB hF hG
    exact ⟨r, hr, fun s hs => by rw [mem_Sat_mem (h0 hs), h2 s hs, h3 s hs]; exact h4 s (h1 hs)⟩
  · obtain ⟨ha, hb⟩ := mem_Vs_omega_of_opair (mem_Vs_omega_of_opair ha).2
    obtain ⟨f, hf, h2⟩ := ih a mem_tc_opair_left ha k hk
    obtain ⟨f', hf', h3⟩ := ih b mem_tc_opair_right hb k hk
    obtain ⟨r, hr, h4⟩ := (by prove_sk : SkP (Vs l) g c fun s => app f s = ∅ → app f' s = ∅)
    exact ⟨r, hr, fun s hs => by
      rw [mem_Sat_imp (h0 hs), h2 s hs, h3 s hs]; exact h4 s (h1 hs)⟩
  · obtain ⟨f, hf, h2⟩ := ih a mem_tc_opair (mem_Vs_omega_of_opair ha).2 _ (succ_mem_omega hk)
    have hc := skF_of_mem_omega hl hB hk
    obtain ⟨r, hr, h4⟩ := (by prove_sk : SkP (Vs l) g c fun s => ∀ x, x ∈ Vs l →
      app f (s ∪ upair (opair k x) (opair k x)) = ∅)
    exact ⟨r, hr, fun s hs => by
      rw [mem_Sat_all (h0 hs), ← h4 s (h1 hs)]
      exact forall₂_congr fun x hx => by
        rw [h2 _ (isFunc_snoc hs hx), snoc, hs.dom_eq]⟩
  · obtain ⟨r, hr, h4⟩ := SkP.not hB (SkP.eq hB (SkF.empty' hB) (SkF.empty' hB))
    exact ⟨r, hr, fun s hs => iff_of_false (h2 _ _) fun h3 => (h4 s (h1 hs)).2 h3 rfl⟩

/-- An elementary submodel of `(V_l, ∈, g, c)` is an elementary submodel of `(V_l, ∈)`. -/
theorem IsElem.isElemSub (hX : IsElem (Vs l) g c X) : IsElemSub X (Vs l) := by
  refine isElemSub_of_exists hX.1 (nonempty_iff.2 hX.2.1) fun a ha s hs x hx h => ?_
  obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 (SetModel.FinSeq_subset hX.1 s hs)
  obtain ⟨f, hf, h1⟩ := exists_sk_Sat hl hB a ha _ (succ_mem_omega hk)
  have hc := skF_of_mem_omega hl hB hk
  have h2 : ∀ x, x ∈ Vs l → (snoc s x ∈ Sat (Vs l) a ↔
      app f (s ∪ upair (opair k x) (opair k x)) = ∅) := fun x hx => by
    rw [h1 _ (isFunc_snoc hsk hx), snoc, hsk.dom_eq]
  obtain ⟨y, hy, h3⟩ := (isElem_iff.1 hX).exists_mem hB
    (P := fun s x => app f (s ∪ upair (opair k x) (opair k x)) = ∅) (by prove_sk)
    (hX.FinSeq_subset hl hB s hs) ⟨x, hx, (h2 x hx).1 h⟩
  exact ⟨y, hy, (h2 y (hX.1 y hy)).2 h3⟩

end Elem

theorem col_mem_clp {X x : V} (hx : x ∈ X) : col X x ∈ clp X := mem_clp.2 ⟨x, hx, rfl⟩

section Collapse

variable {l X : V} (hl : IsLim l) (hX : IsElemSub X (Vs l))

include hl hX

/-- Distinct elements of an elementary submodel of `V_l` differ on the submodel. -/
theorem _root_.Larson2012.IsElemSub.isExt_Vs : IsExt X := fun x y hx hy h => by
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, ¬ (z ∈ x ↔ z ∈ y) := by
    by_contra hcon
    push Not at hcon
    exact hne (ext hcon)
  have hz' : z ∈ Vs l := by
    by_contra h1
    exact hz (iff_of_false (fun h2 => h1 (isTrans_Vs hl.1 _ (hX.1 x hx) z h2)) fun h2 =>
      h1 (isTrans_Vs hl.1 _ (hX.1 y hy) z h2))
  obtain ⟨w, hw, h1⟩ := hX.exists_mem (P := fun z => ¬ (z ∈ x ↔ z ∈ y))
    (by prove_in) ⟨z, hz', hz⟩
  exact h1 (h w hw)

theorem _root_.Larson2012.IsElemSub.empty_mem' : ∅ ∈ X :=
  hX.app_mem_of_defF hl (F := fun _ => ∅) (by prove_in) (nonempty_iff.1 hX.2.1).choose_spec

/-- The collapse of an elementary submodel is an isomorphism, so that it preserves satisfaction. -/
theorem _root_.Larson2012.IsElemSub.mem_Sat_clp {c s : V} (hc : c ∈ Vs (omega : V))
    (hs : s ∈ FinSeq X) : cmp (lam X (col X)) s ∈ Sat (clp X) c ↔ s ∈ Sat X c := by
  have hE := hX.isExt_Vs hl
  have hj : ∀ {x}, x ∈ X → app (lam X (col X)) x = col X x := fun hx => app_lam hx
  refine mem_Sat_iso ((isFn_lam _).isFunc fun x hx => by rw [hj hx]; exact col_mem_clp hx)
    (fun y hy => ?_) (fun x y hx hy => by rw [hj hx, hj hy, hE.col_mem_iff hx])
    (fun x y hx hy h4 => hE.col_inj hx hy (by rwa [hj hx, hj hy] at h4)) (hX.empty_mem' hl) ?_ c hc
    s hs
  · obtain ⟨x, hx, rfl⟩ := mem_clp.1 hy
    exact ⟨x, hx, hj hx⟩
  · rw [hj (hX.empty_mem' hl)]
    exact eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_col.1 hz
      exact notMem_empty y hy

/-- The collapse of an elementary submodel of `V_l` preserves pairs. -/
theorem _root_.Larson2012.IsElemSub.col_opair {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    col X (opair x y) = opair (col X x) (col X y) := by
  have h1 : ∀ {a b : V}, a ∈ X → b ∈ X → col X (upair a b) = upair (col X a) (col X b) :=
    fun ha hb => ext fun z => by
      rw [mem_col, mem_upair]
      constructor
      · rintro ⟨w, hw, -, rfl⟩
        exact (mem_upair.1 hw).imp (congrArg _) (congrArg _)
      · rintro (rfl | rfl)
        · exact ⟨_, by simp, ha, rfl⟩
        · exact ⟨_, by simp, hb, rfl⟩
  have h2 : ∀ {a b : V}, a ∈ X → b ∈ X → upair a b ∈ X := fun {a b} ha hb => by
    have h3 := hX.app_mem_of_defF hl (F := fun p => upair (pfst p) (psnd p)) (by prove_in)
      (hX.opair_mem hl ha hb)
    rwa [pfst_opair, psnd_opair] at h3
  rw [opair, h1 (h2 hx hx) (h2 hx hy), h1 hx hx, h1 hx hy, opair]

/-- **Definability over the collapse.** Let `X` be an elementary submodel of `V_l` with the
transitive collapse `M`, and let the predicate `P` be defined over `(V_l, ∈)` with a parameter in
`X`. The same formula defines a subset `C` of `M` over `(M, ∈)`. This set belongs to `L(M)`, and the
collapse of `z ∈ X` belongs to `C` if and only if `P(z)`. -/
theorem _root_.Larson2012.IsElemSub.exists_inL_col {P : V → Prop} (hP : DefP (Vs l) X P) :
    ∃ C, InL (clp X) C ∧ C ⊆ clp X ∧ ∀ z, z ∈ X → (col X z ∈ C ↔ P z) := by
  obtain ⟨r, hr, h⟩ := hP
  obtain ⟨c, hc, h1⟩ := h ∅ empty_mem_omega
  let j : V := lam X (col X)
  have hj : ∀ {x}, x ∈ X → app j x = col X x := fun hx => app_lam hx
  have key : ∀ z, z ∈ X → (snoc (snoc ∅ (col X r)) (col X z) ∈ Sat (clp X) c ↔ P z) :=
      fun z hz => by
    have h4 : ∀ {N : V}, IsFunc ∅ ∅ N :=
      ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩
    have h5 := isFunc_snoc (h4 (N := X)) hr
    have h6 := hX.mem_Sat_clp hl hc (mem_FinSeq.2
      ⟨_, succ_mem_omega (succ_mem_omega empty_mem_omega), isFunc_snoc h5 hz⟩)
    rw [cmp_snoc h5 hz, cmp_snoc (h4 (N := X)) hr, hj hr, hj hz] at h6
    rw [← h1 ∅ h4 z (hX.1 z hz), ← hX.2.2 c hc _ (mem_FinSeq.2 ⟨_, succ_mem_omega
      (succ_mem_omega empty_mem_omega), isFunc_snoc h5 hz⟩), ← h6]
    rw [show cmp j ∅ = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨i, hi, -⟩ := (isFn_cmp (j := j) (h4 (N := X))).mem_iff.1 hz
      exact notMem_empty i hi]
  let e := InL.emb (clp X)
  obtain ⟨r', hr'⟩ : ∃ r', e r' = col X r := ⟨⟨_, (inL_self (clp X)).mem (col_mem_clp hr)⟩, rfl⟩
  obtain ⟨c', -, hc'⟩ := e.mem_map.1 ((e.map_Vs_omega).symm ▸ hc)
  let C := sep (InL.base (clp X)) fun z => snoc (snoc ∅ r') z ∈ Sat (InL.base (clp X)) c'
  have hC : e C = sep (clp X) fun z => snoc (snoc ∅ (col X r)) z ∈ Sat (clp X) c :=
    e.map_sep (P' := fun z => snoc (snoc ∅ (col X r)) z ∈ Sat (clp X) c) fun z _ => by
      rw [← hr', hc', ← e.map_empty, ← e.map_snoc, ← e.map_snoc]
      exact (e.map_Sat (InL.base (clp X)) c').symm ▸ e.mem_iff
  refine ⟨e C, C.property, ?_⟩
  rw [hC]
  exact ⟨fun z hz => ((mem_sep).1 hz).1, fun z hz => by
    rw [mem_sep, and_iff_right (col_mem_clp hz), key z hz]⟩

end Collapse

end SetModel
