module

public import Larson2012.Basic.SetTheory.ElementaryModels
public import SetModel.Determinacy.RepresentedOrdinals

/-!
# Hulls of definable elements

Let `M` be a set and `S ⊆ M`. The hull `dhull M S` consists of the elements of `M` that are
definable in `(M, ∈)` from finite sequences of elements of `S`.

* `mem_dhull_of_defBy`: an element that is definable from elements of the hull belongs to the hull.
* `mem_dhull_of_up`: if `M` is a transitive model of ZF, then the hull is closed under the uniformly
  definable operations. It contains its finite sequences and the hereditarily finite sets.
* `exists_defBy_of_up`: an element of a model of ZF that is uniquely determined by a uniformly
  definable property is defined by a formula.
* `exists_code_at`: a formula of set theory with chosen variables has a code.
* `Cor.of_iso`: an isomorphism for the membership relation is an elementary correspondence.
* `cor_col`: the transitive collapse of an elementary submodel `H` of a transitive set `M` is an
  elementary correspondence of `M` with the collapse of `H`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M S T c d s t x y : V}

/-- The set of the elements of `M` that are definable in `M` from finite sequences of elements of
`S`. -/
noncomputable def dhull (M S : V) : V :=
  sep M fun x => ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq S ∧ DefBy M d s x

@[defn] protected theorem DT.dhull {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => dhull (f c) (g c) := by unfold SetModel.dhull; prove_def

theorem mem_dhull : x ∈ dhull M S ↔ ∃ d s, d ∈ Vs (omega : V) ∧ s ∈ FinSeq S ∧ DefBy M d s x := by
  rw [dhull, mem_sep]
  exact ⟨fun h => h.2, fun ⟨d, s, hd, hs, h⟩ => ⟨h.1, d, s, hd, hs, h⟩⟩

theorem dhull_subset : dhull M S ⊆ M := fun x hx => by
  obtain ⟨_, _, _, _, h⟩ := mem_dhull.1 hx; exact h.1

theorem dhull_mono (h : S ⊆ T) : dhull M S ⊆ dhull M T := fun x hx => by
  obtain ⟨d, s, hd, hs, h1⟩ := mem_dhull.1 hx
  exact mem_dhull.2 ⟨d, s, hd, FinSeq_mono h _ hs, h1⟩

theorem subset_dhull (hS : S ⊆ M) : S ⊆ dhull M S := fun x hx => by
  have hs := snoc_mem_FinSeq (empty_mem_FinSeq S) hx
  have h0 : (∅ : V) ∈ dom (snoc ∅ x) := by
    rw [dom_snoc (empty_mem_FinSeq S) hx, dom_empty_eq]; exact mem_succ.2 (.inr rfl)
  have h1 := defBy_var (FinSeq_mono hS _ hs) h0
  rw [app_snoc_empty hx] at h1
  exact mem_dhull.2 ⟨_, _, cEq_mem (mem_Vs_omega_of_mem_omega (mem_FinSeq_dom hs).1)
    (mem_Vs_omega_of_mem_omega empty_mem_omega), hs, h1⟩

/-- Adding a definable element to the parameters does not change the hull. -/
theorem dhull_insert (hS : S ⊆ M) (hx : x ∈ dhull M S) :
    dhull M (S ∪ upair x x) ⊆ dhull M S := fun y hy => by
  obtain ⟨d, q, hd, hq, hdx⟩ := mem_dhull.1 hx
  obtain ⟨c, t, hc, ht, hcy⟩ := mem_dhull.1 hy
  have hSx : S ∪ upair x x ⊆ M := fun z hz => (mem_union.1 hz).elim (hS z) fun h => by
    rw [mem_upair, or_self] at h; exact h ▸ hdx.1
  obtain ⟨u, hu, h1, h2⟩ := exists_merge hq ht
  have htd := mem_FinSeq_dom ht
  have hud := mem_FinSeq_dom hu
  have hself : ∀ i : V, i ∈ succ i := fun i => mem_succ.2 (.inr rfl)
  have hup : ∀ {i j : V}, i ∈ j → i ∈ succ j := fun h => mem_succ.2 (.inl h)
  obtain ⟨f, hf, hf'⟩ := exists_fn_of_mem_omega (R := fun i j => j ∈ dom u ∧ app u j = app q i)
    (mem_FinSeq_dom hq).1 h1
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_mem_omega (R := fun i j =>
    (i ∈ dom t ∧ ((j ∈ dom u ∧ app u j = app t i) ∨ (j = succ (dom u) ∧ app t i = x))) ∨
      (i = dom t ∧ j = dom u)) (succ_mem_omega htd.1) fun i hi => by
        rcases mem_succ.1 hi with hi | rfl
        · rcases mem_union.1 (htd.2.app_mem hi) with h3 | h3
          · obtain ⟨j, hj⟩ := h2 i hi h3
            exact ⟨j, .inl ⟨hi, .inl hj⟩⟩
          · rw [mem_upair, or_self] at h3
            exact ⟨_, .inl ⟨hi, .inr ⟨rfl, h3⟩⟩⟩
        · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨c', hc', h3⟩ := exists_subst hc hd (succ_mem_omega htd.1) (mem_FinSeq_dom hq).1
    (succ_mem_omega hud.1) (hf.isFunc fun i hi => hup (hf' i hi).1) (hg.isFunc fun i hi => by
      rcases hg' i hi with ⟨-, h | h⟩ | h
      exacts [hup (hup h.1), h.1 ▸ hself _, h.2 ▸ hup (hself _)])
  have huM := FinSeq_mono hS _ hu
  have htM := FinSeq_mono hSx _ ht
  refine mem_dhull.2 ⟨c', u, hc', hu, hcy.1, fun z hz => ?_⟩
  have huz := snoc_mem_FinSeq huM hz
  have hduz : dom (snoc u z) = succ (dom u) := dom_snoc huM hz
  rw [← hcy.2 z hz]
  refine h3 M (snoc u z) q (snoc t z) x huz (FinSeq_mono hS _ hq) (snoc_mem_FinSeq htM hz) hduz rfl
    (dom_snoc htM hz) (fun i hi => ?_) (fun i hi => ?_) hdx
  · rw [app_snoc huM hz (hf' i hi).1, (hf' i hi).2]
  · rcases hg' i hi with ⟨h4, ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ | ⟨h4, h5⟩
    · rw [app_snoc huz hdx.1 (hduz ▸ hup h5), app_snoc huM hz h5, h6, app_snoc htM hz h4]
    · rw [h5, ← hduz, app_snoc_dom huz hdx.1, app_snoc htM hz h4, h6]
    · rw [h5, h4, app_snoc huz hdx.1 (hduz ▸ hself _), app_snoc_dom huM hz, app_snoc_dom htM hz]

/-- **The hull is closed under definability.** -/
theorem mem_dhull_of_defBy (hS : S ⊆ M) (hd : d ∈ Vs (omega : V)) (ht : t ∈ FinSeq (dhull M S))
    (hx : DefBy M d t x) : x ∈ dhull M S := by
  obtain ⟨T, -, h1, h2, h3⟩ := FinSeq_induction_mem
    (Q := fun t => ∃ T, S ⊆ T ∧ T ⊆ M ∧ dhull M T ⊆ dhull M S ∧ t ∈ FinSeq T)
    ⟨S, Subset.refl _, hS, Subset.refl _, empty_mem_FinSeq _⟩
    (fun t y _ hy ⟨T, h1, h2, h3, h4⟩ => ⟨T ∪ upair y y, fun z hz => mem_union.2 (.inl (h1 z hz)),
      fun z hz => (mem_union.1 hz).elim (h2 z) fun h => by
        rw [mem_upair, or_self] at h; exact h ▸ dhull_subset _ hy,
      Subset.trans (dhull_insert h2 (dhull_mono h1 _ hy)) h3,
      snoc_mem_FinSeq (FinSeq_mono (fun z hz => mem_union.2 (.inl hz)) _ h4)
        (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))⟩) ht
  exact h2 _ (mem_dhull.2 ⟨d, t, hd, h3, hx⟩)

/-! ### Formulas of set theory with chosen variables -/

/-- A formula of set theory, for the variables with the numbers `v(i) < m`, has a code. -/
theorem exists_code_at (φ : L.BoundedFormula Empty n) {m : V} (hm : m ∈ (omega : V))
    {v : Fin n → V} (hv : ∀ i, v i ∈ m) : ∃ e, e ∈ Vs (omega : V) ∧ ∀ M t, t ∈ FinSeq M →
      dom t = m → (t ∈ Sat M e ↔ RIn M φ fun i => app t (v i)) := by
  obtain ⟨e, he, h1⟩ := exists_rename (code φ) (code_mem_Vs φ) (num n) m (sq v)
    (num_mem_omega n) hm (isFunc_sq hv)
  refine ⟨e, he, fun M t ht hdt => ?_⟩
  have hp : ∀ i, app t (v i) ∈ M := fun i => (mem_FinSeq_dom ht).2.app_mem (hdt ▸ hv i)
  rw [← h1 M (sq fun i => app t (v i)) t (sq_mem_FinSeq hp) ht (dom_sq hp) hdt fun i hi => ?_,
    sq_mem_Sat φ hp]
  obtain ⟨k, rfl⟩ := exists_eq_num hi
  rw [app_sq hv, app_sq hp]

/-! ### Hulls in transitive models of ZF -/

section Model

variable (hZ : IsZFs M) (hS : S ⊆ M)
include hZ hS

omit hZ in
/-- **The hull is closed under uniformly definable operations**: an element of `M` that is the only
one with a uniformly definable property with parameters in the hull belongs to the hull. -/
theorem mem_dhull_of_up [IsZF (setSub M)] {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hP : UP P) {v : Fin n → setSub M} (hv : ∀ i, (v i : V) ∈ dhull M S) {x : setSub M}
    (h : ∀ z : setSub M, P ⟨setSub M⟩ (Fin.snoc v z) ↔ z = x) : (x : V) ∈ dhull M S := by
  obtain ⟨φ, hφ⟩ := hP
  refine mem_dhull_of_defBy hS (code_mem_Vs φ) (sq_mem_FinSeq hv) ⟨x.2, fun z hz => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z' : setSub M, (z' : V) = z := ⟨⟨z, hz⟩, rfl⟩
  have h1 : snoc (sq fun i => (v i : V)) z =
      sq fun i => ((Fin.snoc v z : Fin (n + 1) → setSub M) i : V) := by
    rw [sq]
    simp
  rw [h1]
  refine (sq_mem_Sat φ fun i =>
    ((Fin.snoc v z : Fin (n + 1) → setSub M) i).property).trans ?_
  rw [SetModel.rIn_iff, ← hφ ⟨setSub M⟩, h, Subtype.ext_iff]

theorem snoc_mem_dhull (hs : s ∈ dhull M S) (hx : x ∈ dhull M S) : snoc s x ∈ dhull M S := by
  have := hZ.isZF
  let s' : setSub M := ⟨s, dhull_subset _ hs⟩
  let x' : setSub M := ⟨x, dhull_subset _ hx⟩
  have h1 := mem_dhull_of_up hS (P := fun _ v => v 2 = snoc (v 0) (v 1)) (by prove_up)
    (v := ![s', x']) (fun i => by fin_cases i <;> [exact hs; exact hx]) (x := snoc s' x')
    fun z => Iff.rfl
  rwa [show ((snoc s' x' : setSub M) : V) = snoc s x from (setEmb hZ.1).map_snoc s' x'] at h1

theorem opair_mem_dhull (hs : s ∈ dhull M S) (hx : x ∈ dhull M S) : opair s x ∈ dhull M S := by
  have := hZ.isZF
  let s' : setSub M := ⟨s, dhull_subset _ hs⟩
  let x' : setSub M := ⟨x, dhull_subset _ hx⟩
  have h1 := mem_dhull_of_up hS (P := fun _ v => v 2 = opair (v 0) (v 1)) (by prove_up)
    (v := ![s', x']) (fun i => by fin_cases i <;> [exact hs; exact hx]) (x := opair s' x')
    fun z => Iff.rfl
  rwa [show ((opair s' x' : setSub M) : V) = opair s x from (setEmb hZ.1).map_opair s' x'] at h1

theorem empty_mem_dhull : ∅ ∈ dhull M S := by
  have := hZ.isZF
  have h1 := mem_dhull_of_up hS (n := 0) (P := fun _ v => v 0 = ∅) (by prove_up)
    (v := ![]) (fun i => i.elim0) (x := ∅) fun z => Iff.rfl
  rwa [show ((∅ : setSub M) : V) = ∅ from (setEmb hZ.1).map_empty] at h1

theorem omega_mem_dhull : omega ∈ dhull M S := by
  have := hZ.isZF
  have h1 := mem_dhull_of_up hS (n := 0) (P := fun _ v => v 0 = omega) (by prove_up)
    (v := ![]) (fun i => i.elim0) (x := omega) fun z => Iff.rfl
  rwa [show ((omega : setSub M) : V) = omega from (setEmb hZ.1).map_omega] at h1

/-- The finite sequences of elements of the hull belong to the hull. -/
theorem FinSeq_subset_dhull : FinSeq (dhull M S) ⊆ dhull M S := fun _ hs =>
  FinSeq_induction_mem (Q := fun s => s ∈ dhull M S) (empty_mem_dhull hZ hS)
    (fun _ _ _ hx ih => snoc_mem_dhull hZ hS ih hx) hs

theorem omega_subset_dhull : omega ⊆ dhull M S := fun n hn => by
  have := hZ.isZF
  refine omega_induction (P := fun n => n ∈ dhull M S) (by prove_def) (empty_mem_dhull hZ hS)
    (fun n _ ih => ?_) hn
  let n' : setSub M := ⟨n, dhull_subset _ ih⟩
  have h1 := mem_dhull_of_up hS (P := fun _ v => v 1 = succ (v 0)) (by prove_up)
    (v := ![n']) (fun i => by fin_cases i; exact ih) (x := succ n') fun z => Iff.rfl
  rwa [show ((succ n' : setSub M) : V) = succ n from (setEmb hZ.1).map_succ n'] at h1

/-- The hereditarily finite sets belong to the hull. -/
theorem Vs_omega_subset_dhull : Vs omega ⊆ dhull M S := fun x hx => by
  have := hZ.isZF
  let x' : setSub M := ⟨x, hZ.Vs_omega_subset _ hx⟩
  have h1 : x' ∈ Vs (omega : setSub M) := by
    rw [← (setEmb hZ.1).mem_iff, (setEmb hZ.1).map_Vs_omega]; exact hx
  obtain ⟨n, hn, h2⟩ := exists_hfe h1
  have h3 : (n : V) ∈ dhull M S := omega_subset_dhull hZ hS _ (by
    have h4 := (setEmb hZ.1).mem_iff.2 hn
    rwa [(setEmb hZ.1).map_omega] at h4)
  exact mem_dhull_of_up hS (P := fun _ v => v 1 = hfe (v 0)) (by prove_up) (v := ![n])
    (fun i => by fin_cases i; exact h3) (x := x') fun z => by rw [← h2]; exact Iff.rfl

end Model

/-! ### The collapse of an elementary submodel -/

/-- **An isomorphism for the membership relation is an elementary correspondence.** The pair
`⟨∅, ∅⟩` is needed because the variables outside the domain of an assignment have the value `∅`. -/
theorem Cor.of_iso {H N ρ : V} (hρ : ρ ⊆ prod H N) (h0 : opair ∅ ∅ ∈ ρ)
    (h1 : ∀ x, x ∈ H → ∃ y, opair x y ∈ ρ) (h2 : ∀ y, y ∈ N → ∃ x, opair x y ∈ ρ)
    (heq : ∀ x x' y y', opair x y ∈ ρ → opair x' y' ∈ ρ → (x = x' ↔ y = y'))
    (hmem : ∀ x x' y y', opair x y ∈ ρ → opair x' y' ∈ ρ → (x ∈ x' ↔ y ∈ y')) : Cor H N ρ := by
  have hN : ∀ {q i : V}, q ∈ FinSeq ρ → opair (app (fsq q) i) (app (snq q) i) ∈ ρ :=
    fun {q i} hq => by
      by_cases hi : i ∈ dom q
      · have h3 := (mem_FinSeq_dom hq).2.app_mem hi
        obtain ⟨x, y, -, -, h4⟩ := mem_prod.1 (hρ _ h3)
        rw [app_fsq_of_mem hi, app_snq_of_mem hi, h4, pfst_opair, psnd_opair, ← h4]; exact h3
      · rwa [app_eq_empty_of_notMem (by rwa [dom_fsq]), app_eq_empty_of_notMem (by rwa [dom_snq])]
  refine ⟨hρ, fun c => ?_⟩
  refine tc_induction (P := fun c =>
    c ∈ Vs (omega : V) → ∀ q, q ∈ FinSeq ρ → (fsq q ∈ Sat H c ↔ snq q ∈ Sat N c))
    (fun c ih hc q hq => ?_) c (by prove_def)
  have hf := fsq_mem_FinSeq hρ hq
  have hs := snq_mem_FinSeq hρ hq
  have ih' : ∀ a, a ∈ tc c → ∀ q, q ∈ FinSeq ρ → (fsq q ∈ Sat H a ↔ snq q ∈ Sat N a) := fun a ha =>
    ih a ha (tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega _ hc) a ha)
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · rw [mem_Sat_eq hf, mem_Sat_eq hs]; exact heq _ _ _ _ (hN hq) (hN hq)
    · rw [mem_Sat_mem hf, mem_Sat_mem hs]; exact hmem _ _ _ _ (hN hq) (hN hq)
    · rw [mem_Sat_imp hf, mem_Sat_imp hs, ih' _ mem_tc_opair_left q hq,
        ih' _ mem_tc_opair_right q hq]
    · rw [mem_Sat_all hf, mem_Sat_all hs]
      have key : ∀ x y, opair x y ∈ ρ → (snoc (fsq q) x ∈ Sat H a ↔ snoc (snq q) y ∈ Sat N a) :=
        fun x y hxy => by
          rw [← fsq_snoc_pair hρ hq hxy, ← snq_snoc_pair hρ hq hxy]
          exact ih' _ mem_tc_opair _ (snoc_mem_FinSeq hq hxy)
      constructor
      · intro h y hy
        obtain ⟨x, hx⟩ := h2 y hy
        exact (key x y hx).1 (h x (opair_mem_prod.1 (hρ _ hx)).1)
      · intro h x hx
        obtain ⟨y, hy⟩ := h1 x hx
        exact (key x y hy).2 (h y (opair_mem_prod.1 (hρ _ hy)).2)
  · exact iff_of_false (fun h => hsh (shape_of_mem_Sat h)) fun h => hsh (shape_of_mem_Sat h)

/-- An elementary submodel of a transitive set is extensional. -/
theorem isExt_of_elem {H : V} (hM : IsTrans M) (hHM : H ⊆ M)
    (h : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat M c)) : IsExt H := by
  intro x y hx hy hxy
  let φ : L.BoundedFormula Empty 2 :=
    ∀' ((Term.var (.inr 2) ∈' Term.var (.inr 0)) ⇔ (Term.var (.inr 2) ∈' Term.var (.inr 1)))
  have h1 : ∀ {K : V}, x ∈ K → y ∈ K →
      (sq ![x, y] ∈ Sat K (code φ) ↔ ∀ z, z ∈ K → (z ∈ x ↔ z ∈ y)) := fun {K} hx hy => by
    have hK : ∀ i, (![x, y] : Fin 2 → V) i = ((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → setSub K) i : V) :=
      fun i => by fin_cases i <;> rfl
    rw [sq_mem_Sat φ fun i => by fin_cases i <;> assumption, funext hK, rIn_iff]
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_memF,
      Term.realize_var, Sum.elim_inr]
    refine ⟨fun h z hz => ?_, fun h z => ?_⟩
    · have := h ⟨z, hz⟩
      rwa [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe] at this
    · rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
      exact h z z.2
  have h2 := (h1 (hHM _ hx) (hHM _ hy)).1 ((h _ (code_mem_Vs φ) _ (sq_mem_FinSeq fun i => by
    fin_cases i <;> assumption)).1 ((h1 hx hy).2 hxy))
  exact ext fun z => ⟨fun hz => (h2 z (hM _ (hHM _ hx) _ hz)).1 hz,
    fun hz => (h2 z (hM _ (hHM _ hy) _ hz)).2 hz⟩

/-- **The transitive collapse of an elementary submodel is elementary.** For an elementary submodel
`H` of a transitive set `M` with `∅ ∈ H`, the pairs `⟨x, π(x)⟩` of the elements of `H` and their
values under the collapse are an elementary correspondence. -/
theorem cor_col {H : V} (hM : IsTrans M) (hHM : H ⊆ M) (h0 : ∅ ∈ H)
    (h : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat M c)) :
    IsTrans (repl H (col H)) ∧ Cor M (repl H (col H)) (repl H fun x => opair x (col H x)) := by
  have hX := isExt_of_elem hM hHM h
  have hρ : ∀ {x y : V}, opair x y ∈ repl H (fun x => opair x (col H x)) ↔ x ∈ H ∧ y = col H x :=
    fun {x y} => by
      rw [mem_repl (by prove_def)]
      constructor
      · rintro ⟨z, hz, h1⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact ⟨hz, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hsub : ∀ {K : V}, H ⊆ K →
      repl H (fun x => opair x (col H x)) ⊆ prod K (repl H (col H)) := fun hK w hw => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hw
    exact opair_mem_prod.2 ⟨hK _ hx, mem_repl_of_mem hx (by prove_def)⟩
  have h1 : Cor H (repl H (col H)) (repl H fun x => opair x (col H x)) := by
    refine .of_iso (hsub (Subset.refl _)) (hρ.2 ⟨h0, ?_⟩) (fun x hx => ⟨_, hρ.2 ⟨hx, rfl⟩⟩)
      (fun y hy => ?_) (fun x x' y y' hx hx' => ?_) fun x x' y y' hx hx' => ?_
    · refine (eq_empty_iff.2 fun z hz => ?_).symm
      obtain ⟨y, hy, -⟩ := mem_col.1 hz
      exact notMem_empty _ hy
    · obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
      exact ⟨x, hρ.2 ⟨hx, rfl⟩⟩
    · obtain ⟨h1, rfl⟩ := hρ.1 hx
      obtain ⟨h2, rfl⟩ := hρ.1 hx'
      exact ⟨fun h => h ▸ rfl, hX.col_inj h1 h2⟩
    · obtain ⟨h1, rfl⟩ := hρ.1 hx
      obtain ⟨-, rfl⟩ := hρ.1 hx'
      exact (hX.col_mem_iff h1).symm
  refine ⟨fun y hy z hz => ?_, hsub hHM, fun c hc q hq => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_repl (by prove_def)).1 hy
    obtain ⟨w, -, hw, rfl⟩ := mem_col.1 hz
    exact mem_repl_of_mem hw (by prove_def)
  · rw [← h1.2 c hc q hq, h c hc _ (fsq_mem_FinSeq h1.1 hq)]

/-- An element of a model of ZF that is uniquely determined by a uniformly definable property with
parameters is defined by a formula. -/
theorem exists_defBy_of_up {P : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop} (hP : UP P) :
    ∃ c : V, c ∈ Vs (omega : V) ∧ ∀ (M : V) (_ : IsZFs M) [IsZF (setSub M)] (v : Fin n → setSub M)
      (x : setSub M), (∀ z : setSub M, P ⟨setSub M⟩ (Fin.snoc v z) ↔ z = x) →
        DefBy M c (sq fun i => (v i : V)) x := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨code φ, code_mem_Vs φ, fun M _ _ v x h => ⟨x.2, fun z hz => ?_⟩⟩
  obtain ⟨z, rfl⟩ : ∃ z' : setSub M, (z' : V) = z := ⟨⟨z, hz⟩, rfl⟩
  have h1 : snoc (SetModel.sq fun i => (v i : V)) z =
      SetModel.sq fun i => ((Fin.snoc v z : Fin (n + 1) → setSub M) i : V) := by
    rw [SetModel.sq]
    simp
  rw [h1]
  refine (sq_mem_Sat φ fun i =>
    ((Fin.snoc v z : Fin (n + 1) → setSub M) i).property).trans ?_
  rw [SetModel.rIn_iff, ← hφ ⟨setSub M⟩, h, Subtype.ext_iff]

end SetModel
