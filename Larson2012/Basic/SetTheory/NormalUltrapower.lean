module

public import SetModel.SetTheory.Measures
public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.LeastLevel
public import SetModel.UniversallyBaire.Trees
public import Larson2012.Basic.SetTheory.FiniteSequences

/-!
# The ultrapower of a transitive set by a normal measure

Let `U` be a normal measure on `Pk δ X` and `M` a nonempty transitive set. The ultrapower of `M` by
`U` consists of the classes of the functions from `Pk δ X` to `M`. `IsMeasureUltMap U δ X M c` says
that `c` is its transitive collapse: `c(f)` is the element of the collapse that the function `f`
represents.

* `exists_isMeasureUltMap`: the collapse exists, because `U` is countably complete.
* `IsMeasureUltMap.mem_iff`, `IsMeasureUltMap.eq_iff`, `IsMeasureUltMap.los`: Łoś's theorem.
* `IsMeasureUltMap.isElemEmb`: the constant functions give an elementary embedding of `M`.
* `IsMeasureUltMap.app_ot`: if `X` is an ordinal, then `s ↦ ot (s ∩ ξ)` represents `ξ`, for `ξ ≤ X`.
* `IsMeasureUltMap.mem_of_isFunc`: in this case, the ultrapower is closed under sequences of length
  `X`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {U δ X M c f g t s : V}

theorem IsNormalMeasure.ae_congr (hU : IsNormalMeasure U δ X) {P Q : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0)) (hQ : DP fun c : Fin 1 → V => Q (c 0))
    (h : ∀ s, s ∈ Pk δ X → (P s ↔ Q s)) : AEs U δ X P ↔ AEs U δ X Q :=
  ⟨fun h' => hU.ae_mono hP hQ h' fun s hs => (h s hs).1,
    fun h' => hU.ae_mono hQ hP h' fun s hs => (h s hs).2⟩

/-- The function `c` on the set of the functions from `Pk δ X` to `M` is the transitive collapse of
the ultrapower of `M` by `U`. -/
def IsMeasureUltMap (U δ X M c : V) : Prop :=
  ∀ f, f ∈ funcs (Pk δ X) M → ∀ z, z ∈ app c f ↔
    ∃ g, g ∈ funcs (Pk δ X) M ∧ AEs U δ X (fun s => app g s ∈ app f s) ∧ z = app c g

/-- The ultrapower of `M` by a normal measure is well-founded, so that it has a transitive
collapse. -/
theorem exists_isMeasureUltMap (hU : IsNormalMeasure U δ X) (hω : omega ∈ δ) (M : V) :
    ∃ c, IsMeasureUltMap U δ X M c := by
  refine exists_collapse (R := fun g f => AEs U δ X fun s => app g s ∈ app f s) (by prove_def)
    fun B hB h0 => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨t, ht, -, h1⟩ := exists_dc (S := B)
    (R := fun _ f g => AEs U δ X fun s => app g s ∈ app f s) (by prove_def) hx₀ fun _ _ => hcon
  obtain ⟨s, -, h2⟩ := hU.ae_exists (by prove_def) (hU.ae_ball ⟨omega, hω, .refl _⟩
    (R := fun i s => app (app t (succ i)) s ∈ app (app t i) s) (by prove_def) h1)
  exact not_descending_from (F := fun i => app (app t i) s) (by prove_def) empty_mem_omega
    fun i hi _ => h2 i hi

private theorem app_of_notMem_dom {i : V} (h : i ∉ dom f) : app f i = ∅ :=
  eq_empty_iff.2 fun z hz => by
    obtain ⟨y, hy, -⟩ := mem_app.1 hz
    exact h (mem_dom.2 ⟨y, hy⟩)

/-- The values at `s` of the functions in the finite sequence `t`. -/
noncomputable def evq (t s : V) : V := lam (dom t) fun i => app (app t i) s

@[defn] protected theorem DT.evq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => evq (f c) (g c) := by unfold SetModel.evq; prove_def

theorem app_evq (i : V) : app (evq t s) i = app (app t i) s := by
  by_cases hi : i ∈ dom t
  · exact app_lam hi
  · rw [app_of_notMem_dom hi, app_of_notMem_dom (by rwa [evq, (isFn_lam _).dom_eq]),
      app_of_notMem_dom (by simp [mem_dom])]

theorem evq_mem_FinSeq (hf : t ∈ FinSeq (funcs (Pk δ X) M)) (hs : s ∈ Pk δ X) :
    evq t s ∈ FinSeq M := by
  obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 hf
  refine mem_FinSeq.2 ⟨k, hk, ?_⟩
  rw [evq, ht.dom_eq]
  exact (isFn_lam k).isFunc fun i hi => by
    rw [app_lam hi]; exact (mem_funcs.1 (ht.app_mem hi)).app_mem hs

/-- The values of the function `F` on the sequence `t` followed by `f`. -/
theorem lam_dom_snoc {A : V} (ht : t ∈ FinSeq A) (hf : f ∈ A) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    lam (dom (snoc t f)) (fun i => F (app (snoc t f) i)) =
      snoc (lam (dom t) fun i => F (app t i)) (F f) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
  rw [(isFunc_snoc ht hf).dom_eq, ht.dom_eq]
  have h1 : IsFunc (lam k fun i => F (app t i)) k (repl A F) := (isFn_lam k).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_repl_of_mem (ht.app_mem hi) hF
  refine (isFn_lam _).ext (isFunc_snoc h1 (mem_repl_of_mem hf hF)).isFn fun i hi => ?_
  rw [app_lam hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem ht hf hi, app_snoc_of_mem h1 (mem_repl_of_mem hf hF) hi, app_lam hi]
  · rw [app_snoc_last ht hf, app_snoc_last h1 (mem_repl_of_mem hf hF)]

namespace IsMeasureUltMap

variable (hc : IsMeasureUltMap U δ X M c) (hU : IsNormalMeasure U δ X) (hω : omega ∈ δ)
  (hM : IsTrans M)

include hU hω hM in
/-- Functions that differ almost everywhere are separated by the elements of a third function. -/
theorem _root_.SetModel.IsNormalMeasure.exists_separating (hf : f ∈ funcs (Pk δ X) M)
    (hg : g ∈ funcs (Pk δ X) M) (hne : ¬ AEs U δ X fun s => app f s = app g s) :
    ∃ d, d ∈ funcs (Pk δ X) M ∧
      ((AEs U δ X (fun s => app d s ∈ app f s) ∧ ¬ AEs U δ X fun s => app d s ∈ app g s) ∨
        (AEs U δ X (fun s => app d s ∈ app g s) ∧ ¬ AEs U δ X fun s => app d s ∈ app f s)) := by
  have hf := mem_funcs.1 hf
  have hg := mem_funcs.1 hg
  let Q : V → V → Prop := fun s y =>
    (y ∈ app f s ∧ y ∉ app g s) ∨ (y ∈ app g s ∧ y ∉ app f s)
  obtain ⟨d, hd, h1⟩ := exists_fn (R := fun s y => y ∈ M ∧ (app f s ≠ app g s → Q s y)) (Pk δ X)
    fun s hs => by
      by_cases h : app f s = app g s
      · exact ⟨_, hf.app_mem hs, fun h' => (h' h).elim⟩
      · by_contra hcon
        push Not at hcon
        refine h (ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
        · by_contra h2
          exact (hcon y (hM _ (hf.app_mem hs) y hy)).2 (.inl ⟨hy, h2⟩)
        · by_contra h2
          exact (hcon y (hM _ (hg.app_mem hs) y hy)).2 (.inr ⟨hy, h2⟩)
  have h2 : AEs U δ X fun s => Q s (app d s) :=
    hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) hne) fun s hs h =>
      (h1 s hs).2 h
  refine ⟨d, mem_funcs.2 (hd.isFunc fun s hs => (h1 s hs).1), ?_⟩
  by_cases h3 : AEs U δ X fun s => app d s ∈ app f s
  · refine .inl ⟨h3, fun h4 => ?_⟩
    obtain ⟨s, -, h5, h6, h7⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def)
      (by prove_def) h2 (hU.ae_and hω (by prove_def) (by prove_def) h3 h4))
    exact h5.elim (fun h => h.2 h7) fun h => h.2 h6
  · refine .inr ⟨hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def)
      (by prove_def) h2 (hU.ae_not (by prove_def) h3)) fun s _ h => ?_, h3⟩
    exact h.1.elim (fun h' => (h.2 h'.1).elim) fun h' => h'.1

include hc hU hω hM

theorem eq_iff (hf : f ∈ funcs (Pk δ X) M) (hg : g ∈ funcs (Pk δ X) M) :
    app c f = app c g ↔ AEs U δ X fun s => app f s = app g s := by
  constructor
  · -- by induction on the value
    refine fun h => ?_
    obtain ⟨x, hx⟩ : ∃ x, x = app c f := ⟨_, rfl⟩
    refine mem_induction (P := fun x => ∀ f, f ∈ funcs (Pk δ X) M → ∀ g, g ∈ funcs (Pk δ X) M →
      app c f = app c g → x = app c f → AEs U δ X fun s => app f s = app g s) (by prove_def)
      (fun x ih f hf g hg h hx => ?_) x f hf g hg h hx
    by_contra hne
    obtain ⟨d, hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hU.exists_separating hω hM hf hg hne
    · have h3 := (hc f hf _).2 ⟨d, hd, h1, rfl⟩
      obtain ⟨d', hd', h4, h5⟩ := (hc g hg _).1 (h ▸ h3)
      exact h2 (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def)
        (by prove_def) h4 (ih _ (hx ▸ h3) d hd d' hd' h5 rfl)) fun s _ h6 => h6.2 ▸ h6.1)
    · have h3 := (hc g hg _).2 ⟨d, hd, h1, rfl⟩
      rw [← h] at h3
      obtain ⟨d', hd', h4, h5⟩ := (hc f hf _).1 h3
      exact h2 (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def)
        (by prove_def) h4 (ih _ (hx ▸ h3) d hd d' hd' h5 rfl)) fun s _ h6 => h6.2 ▸ h6.1)
  · refine fun h => ext fun z => ?_
    rw [hc f hf, hc g hg]
    refine exists_congr fun d => and_congr_right fun hd => and_congr_left fun _ => ?_
    exact ⟨fun h1 => hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def)
      (by prove_def) h h1) fun s _ h2 => h2.1 ▸ h2.2, fun h1 => hU.ae_mono (by prove_def)
      (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h h1) fun s _ h2 =>
        h2.1.symm ▸ h2.2⟩

theorem mem_iff (hf : f ∈ funcs (Pk δ X) M) (hg : g ∈ funcs (Pk δ X) M) :
    app c f ∈ app c g ↔ AEs U δ X fun s => app f s ∈ app g s := by
  rw [hc g hg]
  refine ⟨fun ⟨h, hh, h1, h2⟩ => ?_, fun h => ⟨f, hf, h, rfl⟩⟩
  exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def)
    ((hc.eq_iff hU hω hM hf hh).1 h2) h1) fun s _ h3 => h3.1 ▸ h3.2

/-- **Łoś's theorem** for the internal satisfaction relation. -/
theorem los (h0 : ∅ ∈ M) (k : V) : k ∈ Vs (omega : V) → ∀ t, t ∈ FinSeq (funcs (Pk δ X) M) →
    (cmp c t ∈ Sat (repl (funcs (Pk δ X) M) (app c)) k ↔
      AEs U δ X fun s => evq t s ∈ Sat M k) := by
  let F : V := funcs (Pk δ X) M
  let N : V := repl F (app c)
  have hN : ∀ {x}, x ∈ N ↔ ∃ f, f ∈ F ∧ x = app c f := mem_repl (by prove_def)
  have hcF : ∀ f, f ∈ F → app c f ∈ N := fun f hf => hN.2 ⟨f, hf, rfl⟩
  refine tc_induction (P := fun k => k ∈ Vs (omega : V) → ∀ t, t ∈ FinSeq F →
    (cmp c t ∈ Sat N k ↔ AEs U δ X fun s => evq t s ∈ Sat M k)) (fun k ih hk t ht => ?_) k
    (by prove_def)
  have ih' : ∀ a, a ∈ tc k → ∀ t, t ∈ FinSeq F →
      (cmp c t ∈ Sat N a ↔ AEs U δ X fun s => evq t s ∈ Sat M a) := fun a ha =>
    ih a ha (tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega _ hk) a ha)
  have hct : cmp c t ∈ FinSeq N := cmp_mem_FinSeq ht hcF
  have het : ∀ s, s ∈ Pk δ X → evq t s ∈ FinSeq M := fun s => evq_mem_FinSeq ht
  -- each variable has a value in the ultrapower
  have hv : ∀ i, ∃ f, f ∈ F ∧ app (cmp c t) i = app c f ∧ ∀ s, s ∈ Pk δ X →
      app (evq t s) i = app f s := fun i => by
    by_cases hi : i ∈ dom t
    · obtain ⟨m, hm, h1⟩ := mem_FinSeq.1 ht
      refine ⟨app t i, h1.app_mem (h1.dom_eq ▸ hi), app_lam hi, fun s _ => app_evq i⟩
    · refine ⟨lam (Pk δ X) fun _ => ∅, mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
        rwa [app_lam hs]), ?_, fun s hs => ?_⟩
      · rw [app_of_notMem_dom (by rwa [cmp, (isFn_lam _).dom_eq])]
        refine (eq_empty_iff.2 fun z hz => ?_).symm
        obtain ⟨g, -, h1, -⟩ := (hc _ (mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
          rwa [app_lam hs])) z).1 hz
        obtain ⟨s, hs, h2⟩ := hU.ae_exists (by prove_def) h1
        rw [app_lam hs] at h2
        exact absurd h2 (by simp)
      · rw [app_lam hs, app_of_notMem_dom (by rwa [evq, (isFn_lam _).dom_eq])]
  by_cases hsh : (∃ i j, k = opair ∅ (opair i j)) ∨ (∃ i j, k = opair (succ ∅) (opair i j)) ∨
    (∃ a b, k = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, k = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨f, hf, h1, h2⟩ := hv i
      obtain ⟨g, hg, h3, h4⟩ := hv j
      rw [mem_Sat_eq hct, h1, h3, hc.eq_iff hU hω hM hf hg]
      exact hU.ae_congr (by prove_def) (by prove_def) fun s hs => by
        rw [mem_Sat_eq (het s hs), h2 s hs, h4 s hs]
    · obtain ⟨f, hf, h1, h2⟩ := hv i
      obtain ⟨g, hg, h3, h4⟩ := hv j
      rw [mem_Sat_mem hct, h1, h3, hc.mem_iff hU hω hM hf hg]
      exact hU.ae_congr (by prove_def) (by prove_def) fun s hs => by
        rw [mem_Sat_mem (het s hs), h2 s hs, h4 s hs]
    · rw [mem_Sat_imp hct, ih' _ mem_tc_opair_left t ht, ih' _ mem_tc_opair_right t ht]
      rw [hU.ae_congr (Q := fun s => evq t s ∈ Sat M a → evq t s ∈ Sat M b) (by prove_def)
        (by prove_def) fun s hs => mem_Sat_imp (het s hs)]
      refine ⟨fun h1 => ?_, fun h1 h2 => hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_and hω (by prove_def) (by prove_def) h1 h2) fun s _ h3 => h3.1 h3.2⟩
      by_cases h2 : AEs U δ X fun s => evq t s ∈ Sat M a
      · exact hU.ae_mono (by prove_def) (by prove_def) (h1 h2) fun s _ h3 _ => h3
      · exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) h2)
          fun s _ h3 h4 => (h3 h4).elim
    · rw [mem_Sat_all hct, hU.ae_congr (Q := fun s => ∀ x, x ∈ M → snoc (evq t s) x ∈ Sat M a)
        (by prove_def) (by prove_def) fun s hs => mem_Sat_all (het s hs)]
      have h1 : ∀ f, f ∈ F → (snoc (cmp c t) (app c f) ∈ Sat N a ↔
          AEs U δ X fun s => snoc (evq t s) (app f s) ∈ Sat M a) := fun f hf => by
        have h2 := ih' _ mem_tc_opair _ (snoc_mem_FinSeq ht hf)
        rw [cmp, lam_dom_snoc ht hf (F := app c)] at h2
        refine h2.trans (hU.ae_congr (by prove_def) (by prove_def) fun s _ => ?_)
        rw [evq, lam_dom_snoc ht hf (F := fun x => app x s), evq]
      constructor
      · intro h2
        by_contra hcon
        obtain ⟨f, hf, h3⟩ := exists_fn (R := fun s x => x ∈ M ∧
          ((∃ x, x ∈ M ∧ snoc (evq t s) x ∉ Sat M a) → snoc (evq t s) x ∉ Sat M a)) (Pk δ X)
          fun s _ => by
            by_cases h : ∃ x, x ∈ M ∧ snoc (evq t s) x ∉ Sat M a
            · obtain ⟨x, hx, h4⟩ := h
              exact ⟨x, hx, fun _ => h4⟩
            · exact ⟨∅, h0, fun h' => (h h').elim⟩
        have hfF : f ∈ F := mem_funcs.2 (hf.isFunc fun s hs => (h3 s hs).1)
        obtain ⟨s, hs, h4, h5⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def)
          (by prove_def) (hU.ae_not (by prove_def) hcon) ((h1 f hfF).1 (h2 _ (hcF f hfF))))
        push Not at h4
        exact (h3 s hs).2 h4 h5
      · intro h2 x hx
        obtain ⟨f, hf, rfl⟩ := hN.1 hx
        exact (h1 f hf).2 (hU.ae_mono (by prove_def) (by prove_def) h2 fun s hs h3 =>
          h3 _ ((mem_funcs.1 hf).app_mem hs))
  · refine iff_of_false (fun h => hsh (shape_of_mem_Sat h)) fun h => ?_
    obtain ⟨s, -, hs⟩ := hU.ae_exists (by prove_def) h
    exact hsh (shape_of_mem_Sat hs)

/-- The constant functions give an elementary embedding of `M` in the collapse of the
ultrapower. -/
theorem isElemEmb (h0 : ∅ ∈ M) :
    IsElemEmb (lam M fun x => app c (lam (Pk δ X) fun _ => x)) M
      (repl (funcs (Pk δ X) M) (app c)) := by
  have hF : ∀ x, x ∈ M → (lam (Pk δ X) fun _ => x) ∈ funcs (Pk δ X) M := fun x hx =>
    mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by rwa [app_lam hs])
  refine ⟨(isFn_lam M).isFunc fun x hx => ?_, fun k hk t ht => ?_⟩
  · rw [app_lam hx]; exact mem_repl_of_mem (hF x hx) (by prove_def)
  · obtain ⟨m, hm, ht'⟩ := mem_FinSeq.1 ht
    -- the sequence of the constant functions
    let t' : V := lam m fun i => lam (Pk δ X) fun _ => app t i
    have h1 : IsFunc t' m (funcs (Pk δ X) M) := (isFn_lam m).isFunc fun i hi => by
      rw [app_lam hi]; exact hF _ (ht'.app_mem hi)
    have h2 := hc.los hU hω hM h0 k hk t' (mem_FinSeq.2 ⟨m, hm, h1⟩)
    rw [show cmp c t' = cmp (lam M fun x => app c (lam (Pk δ X) fun _ => x)) t from
      (isFn_cmp h1).ext (isFn_cmp ht') fun i hi => by
        rw [app_cmp h1 hi, app_cmp ht' hi, app_lam (ht'.app_mem hi), app_lam hi]] at h2
    rw [h2, hU.ae_congr (Q := fun _ => t ∈ Sat M k) (by prove_def) (by prove_def) fun s hs => ?_]
    · refine ⟨fun h => hU.ae_of_forall (by prove_def) fun _ _ => h, fun h => ?_⟩
      obtain ⟨_, -, h3⟩ := hU.ae_exists (by prove_def) h
      exact h3
    · rw [show evq t' s = t from ?_]
      rw [evq, h1.dom_eq]
      exact (isFn_lam m).ext ht'.isFn fun i hi => by rw [app_lam hi, app_lam hi, app_lam hs]

omit hU hω hM in
/-- The collapse of the ultrapower is transitive. -/
theorem isTrans : IsTrans (repl (funcs (Pk δ X) M) (app c)) := fun x hx z hz => by
  obtain ⟨f, hf, rfl⟩ := (mem_repl (by prove_def)).1 hx
  obtain ⟨g, hg, -, rfl⟩ := (hc f hf z).1 hz
  exact mem_repl_of_mem hg (by prove_def)

/-- An ordinal less than `δ` is represented by its constant function. -/
theorem app_const_of_mem (hδ : IsOrd δ) (hδM : δ ⊆ M) {α : V} (hα : α ∈ δ) :
    app c (lam (Pk δ X) fun _ => α) = α := by
  have hF : ∀ x, x ∈ δ → (lam (Pk δ X) fun _ => x) ∈ funcs (Pk δ X) M := fun x hx =>
    mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hδM x hx)
  refine mem_induction (P := fun α => α ∈ δ → app c (lam (Pk δ X) fun _ => α) = α) (by prove_def)
    (fun α ih hα => ext fun z => ?_) α hα
  rw [hc _ (hF α hα)]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨β, hβ, h2⟩ := hU.ae_const hω ⟨α, hα, .refl _⟩ (F := app g) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) h1 fun s hs h => by rwa [app_lam hs] at h)
    have hβδ := hδ.trans hβ hα
    rw [(hc.eq_iff hU hω hM hg (hF β hβδ)).2 (hU.ae_mono (by prove_def) (by prove_def) h2
      fun s hs h => by rw [app_lam hs, h]), ih β hβ hβδ]
    exact hβ
  · intro hz
    have hzδ := hδ.trans hz hα
    exact ⟨_, hF z hzδ, hU.ae_of_forall (by prove_def) fun s hs => by
      rwa [app_lam hs, app_lam hs], (ih z hz hzδ).symm⟩

/-- For a normal measure on `Pk δ X`, where `X` is an ordinal, the function `s ↦ ot (s ∩ ξ)`
represents `ξ`, for all `ξ ≤ X`. -/
theorem app_ot (hX : IsOrd X) (hXM : succ X ⊆ M) (ξ : V) : ξ ∈ succ X →
    (lam (Pk δ X) fun s => ot (s ∩ ξ)) ∈ funcs (Pk δ X) M ∧
      app c (lam (Pk δ X) fun s => ot (s ∩ ξ)) = ξ := by
  have hF : ∀ ξ, ξ ∈ succ X → (lam (Pk δ X) fun s => ot (s ∩ ξ)) ∈ funcs (Pk δ X) M :=
    fun ξ hξ => mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
      have hξO := hX.succ.mem hξ
      have h1 : s ∩ ξ ⊆ ξ := fun z hz => (mem_inter.1 hz).2
      rw [app_lam hs]
      exact hXM _ ((isOrd_ot fun x hx => hξO.mem (h1 x hx)).mem_of_subset_of_mem hX.succ
        (ot_subset_ord hξO h1) hξ))
  refine mem_induction (P := fun ξ => ξ ∈ succ X → (lam (Pk δ X) fun s => ot (s ∩ ξ)) ∈
    funcs (Pk δ X) M ∧ app c (lam (Pk δ X) fun s => ot (s ∩ ξ)) = ξ) (by prove_def)
    (fun ξ ih hξ => ⟨hF ξ hξ, ext fun z => ?_⟩) ξ
  have hξO := hX.succ.mem hξ
  have hξX : ξ ⊆ X := fun η hη => (mem_succ.1 hξ).elim (fun h => hX.trans hη h) fun h => h ▸ hη
  have hsO : ∀ s, ∀ x, x ∈ s ∩ ξ → IsOrd x := fun s x hx => hξO.mem (mem_inter.1 hx).2
  have hsη : ∀ s η, η ∈ ξ → s ∩ ξ ∩ η = s ∩ η := fun s η hη => ext fun x => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hξO.trans h.2 hη⟩, h.2⟩⟩
  rw [hc _ (hF ξ hξ)]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨η, hηX, h2⟩ := hU.ae_normal hω (R := fun η s => η ∈ ξ ∧ app g s = ot (s ∩ η))
      (by prove_def) (hU.ae_mono (by prove_def) (by prove_def) h1 fun s hs h => by
        rw [app_lam hs, mem_ot_iff (hsO s)] at h
        obtain ⟨η, hη, h3⟩ := h
        have hηξ := (mem_inter.1 hη).2
        exact ⟨η, (mem_inter.1 hη).1, hηξ, by rw [h3, hsη s η hηξ]⟩)
    obtain ⟨_, -, hη, -⟩ := hU.ae_exists (by prove_def) h2
    have hη' := mem_succ.2 (.inl hηX)
    rwa [(hc.eq_iff hU hω hM hg (hF η hη')).2 (hU.ae_mono (by prove_def) (by prove_def) h2
      fun s hs h => by rw [app_lam hs, h.2]), (ih η hη hη').2]
  · intro hz
    have hz' := mem_succ.2 (.inl (hξX z hz))
    refine ⟨_, hF z hz', ?_, (ih z hz hz').2.symm⟩
    exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine (hξX z hz)) fun s hs h => by
      rw [app_lam hs, app_lam hs, ← hsη s z hz]
      exact ot_inter_mem (hsO s) (mem_inter.2 ⟨h, hz⟩)

/-- A function whose values are unordered pairs represents an unordered pair. -/
theorem app_upair (hMu : ∀ x y, x ∈ M → y ∈ M → upair x y ∈ M) (hf : f ∈ funcs (Pk δ X) M)
    (hg : g ∈ funcs (Pk δ X) M) :
    (lam (Pk δ X) fun s => upair (app f s) (app g s)) ∈ funcs (Pk δ X) M ∧
      app c (lam (Pk δ X) fun s => upair (app f s) (app g s)) = upair (app c f) (app c g) := by
  have h1 : (lam (Pk δ X) fun s => upair (app f s) (app g s)) ∈ funcs (Pk δ X) M :=
    mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
      rw [app_lam hs]
      exact hMu _ _ ((mem_funcs.1 hf).app_mem hs) ((mem_funcs.1 hg).app_mem hs))
  refine ⟨h1, ext fun z => ?_⟩
  rw [hc _ h1, mem_upair]
  constructor
  · rintro ⟨d, hd, h2, rfl⟩
    rw [hc.eq_iff hU hω hM hd hf, hc.eq_iff hU hω hM hd hg]
    refine or_iff_not_imp_left.2 fun h3 => hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h2 (hU.ae_not (by prove_def) h3))
      fun s hs h4 => ?_
    rw [app_lam hs, mem_upair] at h4
    exact h4.1.resolve_left h4.2
  · rintro (rfl | rfl)
    · exact ⟨f, hf, hU.ae_of_forall (by prove_def) fun s hs => by rw [app_lam hs]; simp, rfl⟩
    · exact ⟨g, hg, hU.ae_of_forall (by prove_def) fun s hs => by rw [app_lam hs]; simp, rfl⟩

/-- A function whose values are ordered pairs represents an ordered pair. -/
theorem app_opair (hMu : ∀ x y, x ∈ M → y ∈ M → upair x y ∈ M) (hf : f ∈ funcs (Pk δ X) M)
    (hg : g ∈ funcs (Pk δ X) M) :
    (lam (Pk δ X) fun s => opair (app f s) (app g s)) ∈ funcs (Pk δ X) M ∧
      app c (lam (Pk δ X) fun s => opair (app f s) (app g s)) = opair (app c f) (app c g) := by
  obtain ⟨h1, h2⟩ := hc.app_upair hU hω hM hMu hf hf
  obtain ⟨h3, h4⟩ := hc.app_upair hU hω hM hMu hf hg
  obtain ⟨h5, h6⟩ := hc.app_upair hU hω hM hMu h1 h3
  rw [h2, h4] at h6
  rw [lam_congr (F' := fun s => opair (app f s) (app g s)) fun s hs => by
    rw [app_lam hs, app_lam hs]; rfl] at h5 h6
  exact ⟨h5, h6⟩

/-- **The ultrapower is closed under sequences of length `X`**, for a normal measure on `Pk δ X`,
where `X` is an ordinal: if `f(ξ)` is represented by `g_ξ` for `ξ < X`, then `f` is represented by
the function that maps `s` to the set of the pairs `(ot (s ∩ ξ), g_ξ(s))` for `ξ ∈ s`. -/
theorem mem_of_isFunc (hX : IsOrd X) (hXM : succ X ⊆ M)
    (hMu : ∀ x y, x ∈ M → y ∈ M → upair x y ∈ M) (hMs : ∀ x, x ⊆ M → SizeLt x δ → x ∈ M)
    (hf : IsFunc f X (repl (funcs (Pk δ X) M) (app c))) :
    f ∈ repl (funcs (Pk δ X) M) (app c) := by
  obtain ⟨r, hr, h1⟩ := exists_fn (R := fun ξ g => g ∈ funcs (Pk δ X) M ∧ app f ξ = app c g) X
    fun ξ hξ => (mem_repl (by prove_def)).1 (hf.app_mem hξ)
  let q : V → V := fun ξ => lam (Pk δ X) fun s => opair (ot (s ∩ ξ)) (app (app r ξ) s)
  have hq : ∀ ξ, ξ ∈ X → q ξ ∈ funcs (Pk δ X) M ∧ app c (q ξ) = opair ξ (app f ξ) :=
    fun ξ hξ => by
      obtain ⟨h2, h3⟩ := hc.app_ot hU hω hM hX hXM ξ (mem_succ.2 (.inl hξ))
      obtain ⟨h4, h5⟩ := hc.app_opair hU hω hM hMu h2 (h1 ξ hξ).1
      rw [h3, ← (h1 ξ hξ).2] at h5
      rw [lam_congr (F' := fun s => opair (ot (s ∩ ξ)) (app (app r ξ) s)) fun s hs => by
        rw [app_lam hs]] at h4 h5
      exact ⟨h4, h5⟩
  let p : V := lam (Pk δ X) fun s => repl s fun ξ => opair (ot (s ∩ ξ)) (app (app r ξ) s)
  have hp : p ∈ funcs (Pk δ X) M := mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
    rw [app_lam hs]
    refine hMs _ (fun z hz => ?_) ?_
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
      have h2 := (mem_funcs.1 (hq ξ ((mem_Pk.1 hs).1 ξ hξ)).1).app_mem hs
      rwa [app_lam hs] at h2
    · obtain ⟨α, hα, h2⟩ := (mem_Pk.1 hs).2
      exact ⟨α, hα, (repl_leC _ (by prove_def)).trans h2⟩)
  refine (mem_repl (by prove_def)).2 ⟨p, hp, ext fun z => ?_⟩
  rw [hf.isFn.mem_iff, hc p hp]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨q ξ, (hq ξ hξ).1, ?_, (hq ξ hξ).2.symm⟩
    exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine hξ) fun s hs h => by
      rw [app_lam hs, app_lam hs]; exact mem_repl_of_mem h (by prove_def)
  · rintro ⟨g, hg, h2, rfl⟩
    obtain ⟨ξ, hξ, h3⟩ := hU.ae_normal hω (R := fun ξ s => app g s =
      opair (ot (s ∩ ξ)) (app (app r ξ) s)) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) h2 fun s hs h => by
        rw [app_lam hs, mem_repl (by prove_def)] at h; exact h)
    refine ⟨ξ, hξ, ?_⟩
    rw [← (hq ξ hξ).2, hc.eq_iff hU hω hM hg (hq ξ hξ).1]
    exact hU.ae_mono (by prove_def) (by prove_def) h3 fun s hs h => by rw [app_lam hs, h]

end IsMeasureUltMap

end SetModel
