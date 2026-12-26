module

public import Larson2012.Basic.SetTheory.DefinableIn
public import SetModel.SetTheory.RankAlgebra
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Elementary submodels of the levels of the cumulative hierarchy

Let `l` be a limit ordinal and `X ≺ V_l`. The usual operations of set theory are defined in `V_l` by
the same conditions as in the universe, so `X` is closed under them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Larson2012

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M X l : V}

section Calculus

variable (hl : IsLim l) (hX : IsElemSub X (Vs l)) {P Q : V → Prop} {F G H : V → V}

include hl hX

/-! ### Operations and relations of several variables -/

theorem DefF.op₂ {K : V → V → V} (h : DefF (Vs l) X fun p => K (pfst p) (psnd p))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) : DefF (Vs l) X fun z => K (F z) (G z) := by
  simpa using h.comp hl hX (hF.pair hl hX hG)

theorem DefP.rel₂ {R : V → V → Prop} (h : DefP (Vs l) X fun p => R (pfst p) (psnd p))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) : DefP (Vs l) X fun z => R (F z) (G z) := by
  simpa using h.comp hl hX (hF.pair hl hX hG)

theorem DefP.rel₃ {R : V → V → V → Prop}
    (h : DefP (Vs l) X fun p => R (pfst p) (pfst (psnd p)) (psnd (psnd p)))
    (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) (hH : DefF (Vs l) X H) :
    DefP (Vs l) X fun z => R (F z) (G z) (H z) := by
  simpa using h.comp hl hX (hF.pair hl hX (hG.pair hl hX hH))

/-! ### Basic operations -/

@[defnIn] protected theorem DefP.subset (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z ⊆ G z :=
  (by prove_in : DefP (Vs l) X fun z => ∀ y, y ∈ F z → y ∈ G z)

@[defnIn] protected theorem DefF.empty : DefF (Vs l) X fun _ => ∅ :=
  .of_mem hl hX (fun _ _ => ord_mem_Vs hl (empty_mem_lim hl))
    ((DefP.const hX False).congr fun _ _ => by simp)

@[defnIn] protected theorem DefF.upair (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => upair (F z) (G z) :=
  .of_mem hl hX (fun z hz => upair_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p = F (pfst p) ∨ psnd p = G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] protected theorem DefF.union (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z ∪ G z :=
  .of_mem hl hX (fun z hz => union_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∨ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] protected theorem DefF.inter (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z ∩ G z :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => (mem_inter.1 h).1) (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] protected theorem DefF.sdiff (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => F z \ G z :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => (mem_sdiff.1 h).1) (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ∈ F (pfst p) ∧ ¬ psnd p ∈ G (pfst p)).congr
      fun _ _ => by simp)

@[defnIn] protected theorem DefF.succ (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => succ (F z) :=
  (by prove_in : DefF (Vs l) X fun z => F z ∪ upair (F z) (F z))

@[defnIn] protected theorem DefF.sUnion (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => sUnion (F z) :=
  .of_mem hl hX (fun z hz => sUnion_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ y, y ∈ F (pfst p) ∧ psnd p ∈ y).congr
      fun _ _ => by simp)

@[defnIn] protected theorem DefF.power (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => power (F z) :=
  .of_mem hl hX (fun z hz => power_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ⊆ F (pfst p)).congr fun _ _ => by simp)

@[defnIn] protected theorem DefF.prod (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => prod (F z) (G z) :=
  .of_mem hl hX (fun z hz => prod_mem_Vs hl (hF.1 z hz) (hG.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ a, a ∈ F (pfst p) ∧ ∃ b, b ∈ G (pfst p) ∧
      psnd p = opair a b).congr fun _ _ => by
        rw [mem_prod]
        exact ⟨fun ⟨a, b, h1, h2, h3⟩ => ⟨a, h1, b, h2, h3⟩,
          fun ⟨a, h1, b, h2, h3⟩ => ⟨a, b, h1, h2, h3⟩⟩)

omit hX in
theorem dom_mem_Vs {f : V} (hf : f ∈ Vs l) : dom f ∈ Vs l :=
  isTrans_mem_Vs hl (fun _ h => by
    obtain ⟨b, h⟩ := mem_dom.1 h
    exact mem_sUnion_sUnion_left h) (sUnion_mem_Vs hl (sUnion_mem_Vs hl hf))

omit hX in
theorem mem_Vs_of_opair {a b : V} (h : opair a b ∈ Vs l) : a ∈ Vs l ∧ b ∈ Vs l := by
  have h1 := pfst_mem_Vs hl h
  have h2 := psnd_mem_Vs hl h
  rw [pfst_opair] at h1
  rw [psnd_opair] at h2
  exact ⟨h1, h2⟩

omit hX in
theorem mem_Vs_of_opair_mem {a b f : V} (hf : f ∈ Vs l) (h : opair a b ∈ f) :
    a ∈ Vs l ∧ b ∈ Vs l := mem_Vs_of_opair hl (isTrans_Vs hl.1 _ hf _ h)

@[defnIn] protected theorem DefF.dom (hF : DefF (Vs l) X F) : DefF (Vs l) X fun z => dom (F z) :=
  .of_mem hl hX (fun z hz => dom_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ b, b ∈ Vs l ∧ opair (psnd p) b ∈ F (pfst p)).congr
      fun p hp => by
        rw [mem_dom]
        exact exists_congr fun b => ⟨fun h =>
          ⟨(mem_Vs_of_opair_mem hl (hF.1 _ (pfst_mem_Vs hl hp)) h).2, h⟩, fun h => h.2⟩)

@[defnIn] protected theorem DefF.app (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => app (F z) (G z) :=
  .of_mem hl hX (fun z hz => app_mem_Vs hl (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ y, y ∈ Vs l ∧ (opair (G (pfst p)) y ∈ F (pfst p) ∧
      psnd p ∈ y)).congr fun p hp => by
        rw [mem_app]
        exact exists_congr fun b => ⟨fun h =>
          ⟨(mem_Vs_of_opair_mem hl (hF.1 _ (pfst_mem_Vs hl hp)) h.1).2, h⟩, fun h => h.2⟩)

@[defnIn] protected theorem DefF.snoc (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => snoc (F z) (G z) := by
  unfold snoc; prove_in

@[defnIn] protected theorem DefP.isTrans (hF : DefF (Vs l) X F) :
    DefP (Vs l) X fun z => IsTrans (F z) :=
  (by prove_in : DefP (Vs l) X fun z => ∀ y, y ∈ F z → y ⊆ F z)

@[defnIn] protected theorem DefP.isOrd (hF : DefF (Vs l) X F) :
    DefP (Vs l) X fun z => IsOrd (F z) :=
  (by prove_in : DefP (Vs l) X fun z => IsTrans (F z) ∧ ∀ y, y ∈ F z → IsTrans y)

@[defnIn] protected theorem DefP.isFunc (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G)
    (hH : DefF (Vs l) X H) : DefP (Vs l) X fun z => IsFunc (F z) (G z) (H z) :=
  (by prove_in : DefP (Vs l) X fun z => F z ⊆ prod (G z) (H z) ∧ ∀ a, a ∈ G z →
    ∃ b, b ∈ H z ∧ (opair a b ∈ F z ∧ ∀ b', b' ∈ H z → opair a b' ∈ F z → b' = b)).congr
      fun z _ => by
        refine and_congr_right fun h => forall_congr' fun a => forall_congr' fun _ =>
          exists_congr fun b => ?_
        have h1 : ∀ b, opair a b ∈ F z → b ∈ H z := fun b hb => (opair_mem_prod.1 (h _ hb)).2
        exact ⟨fun h2 => ⟨h1 b h2.1, h2.1, fun b' _ => h2.2 b'⟩,
          fun h2 => ⟨h2.2.1, fun b' hb' => h2.2.2 b' (h1 b' hb') hb'⟩⟩

/-! ### Operations defined by recursion -/

omit hX in
theorem rk_mem_lim {x : V} (hx : x ∈ Vs l) : rk x ∈ l := (mem_Vs hl.1).1 hx

omit hX in
theorem Vs_succ_rk_mem_Vs {x : V} (hx : x ∈ Vs l) : Vs (succ (rk x)) ∈ Vs l :=
  Vs_mem_Vs hl (hl.2.2 _ (rk_mem_lim hl hx))

/-- An operation `K p a` that is defined by recursion along the transitive closure of `a`, from a
condition `Φ p b g w` for `w ∈ K p b`, where `g` is a function with the values of `K p` below
`b`. -/
theorem DefF.of_rec {K : V → V → V} (hK : DT fun c : Fin 2 → V => K (c 0) (c 1))
    (hKM : ∀ p a, p ∈ Vs l → a ∈ Vs l → K p a ∈ Vs l)
    (hW : ∀ p a, p ∈ Vs l → a ∈ Vs l → ∃ W, W ∈ Vs l ∧ ∀ b, b ∈ Vs (succ (rk a)) → K p b ∈ W)
    {Φ : V → V → V → V → Prop} (hΦ : DefP (Vs l) X fun z => Φ (pfst z) (pfst (psnd z))
      (pfst (psnd (psnd z))) (psnd (psnd (psnd z))))
    (hs : ∀ p b g, (∀ c, c ∈ tc b → app g c = K p c) → ∀ w, Φ p b g w ↔ w ∈ K p b) :
    DefF (Vs l) X fun z => K (pfst z) (psnd z) := by
  have hK' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => K (f c) (g c) :=
    fun {n f g} hf hg => hK.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
  have hM := isTrans_Vs hl.1
  refine .of_mem hl hX (fun z hz => hKM _ _ (pfst_mem_Vs hl hz) (psnd_mem_Vs hl hz)) ?_
  have hΦ' : ∀ {A B C D : V → V}, DefF (Vs l) X A → DefF (Vs l) X B → DefF (Vs l) X C →
      DefF (Vs l) X D → DefP (Vs l) X fun z => Φ (A z) (B z) (C z) (D z) := fun hA hB hC hD => by
    simpa using hΦ.comp hl hX (hA.pair hl hX (hB.pair hl hX (hC.pair hl hX hD)))
  refine (by prove_in : DefP (Vs l) X fun q => ∃ T, T ∈ Vs l ∧ ∃ W, W ∈ Vs l ∧ ∃ g, g ∈ Vs l ∧
    (((IsTrans T ∧ psnd (pfst q) ∈ T) ∧ (IsFunc g T W ∧ ∀ b, b ∈ T → ∀ w, w ∈ Vs l →
      (w ∈ app g b ↔ Φ (pfst (pfst q)) b g w))) ∧
        psnd q ∈ app g (psnd (pfst q)))).congr fun q hq => ?_
  have hp := pfst_mem_Vs hl (pfst_mem_Vs hl hq)
  have ha := psnd_mem_Vs hl (pfst_mem_Vs hl hq)
  generalize pfst (pfst q) = p at hp ⊢
  generalize psnd (pfst q) = a at ha ⊢
  constructor
  · intro h
    obtain ⟨W, hW, hW'⟩ := hW p a hp ha
    have hT := Vs_succ_rk_mem_Vs hl ha
    have hT' := isTrans_Vs (isOrd_rk a).succ
    have hg : IsFunc (lam (Vs (succ (rk a))) (K p)) (Vs (succ (rk a))) W :=
      (isFn_lam _ (by prove_def)).isFunc fun b hb => by
        rw [app_lam hb (by prove_def)]; exact hW' b hb
    refine ⟨_, hT, W, hW, _, isTrans_mem_Vs hl hg.1 (prod_mem_Vs hl hT hW),
      ⟨⟨hT', mem_Vs_succ_rk a⟩, hg, fun b hb w _ => ?_⟩, ?_⟩
    · rw [app_lam hb (by prove_def), hs p b _ fun c hc =>
        app_lam (tc_subset hT' (hT' b hb) c hc) (by prove_def)]
    · rw [app_lam (mem_Vs_succ_rk a) (by prove_def)]; exact h
  · rintro ⟨T, hT, W, hW, g, hg, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    have key : ∀ b, b ∈ T → app g b = K p b := fun b => by
      refine tc_induction (P := fun b => b ∈ T → app g b = K p b) (fun b ih hb => ?_) b
        (by prove_def)
      have h6 := hs p b g fun c hc => ih c hc (tc_subset h1 (h1 b hb) c hc)
      refine ext fun w => ?_
      by_cases hw : w ∈ Vs l
      · rw [h4 b hb w hw, h6]
      · exact iff_of_false (fun h => hw (hM _ (app_mem_Vs hl hg) w h))
          fun h => hw (hM _ (hKM p b hp (hM _ hT b hb)) w h)
    rwa [key a h2] at h5

omit hl hX in
theorem Vs_subset_Vs_rk (x : V) : Vs x ⊆ Vs (rk x) := by
  refine mem_induction (P := fun x => Vs x ⊆ Vs (rk x)) (by prove_def) (fun x ih z hz => ?_) x
  obtain ⟨y, hy, h⟩ := mem_Vs'.1 hz
  exact mem_Vs'.2 ⟨rk y, rk_mem hy, Subset.trans h (ih y hy)⟩

omit hX in
theorem Vs_mem_Vs' {x : V} (hx : x ∈ Vs l) : Vs x ∈ Vs l :=
  isTrans_mem_Vs hl (Vs_subset_Vs_rk x) (Vs_mem_Vs hl (rk_mem_lim hl hx))

omit hX in
theorem rk_mem_Vs {x : V} (hx : x ∈ Vs l) : rk x ∈ Vs l := ord_mem_Vs hl (rk_mem_lim hl hx)

omit hX in
/-- A subset of `V_{rk a + 1}`, for each `b ∈ V_{rk a + 1}`: this is the bound in the recursions for
`V_a` and for the rank. -/
private theorem rec_bound {K : V → V} (h : ∀ b, K b ⊆ Vs (rk b)) {a : V} (ha : a ∈ Vs l) :
    ∃ W, W ∈ Vs l ∧ ∀ b, b ∈ Vs (succ (rk a)) → K b ∈ W := by
  refine ⟨_, power_mem_Vs hl (Vs_succ_rk_mem_Vs hl ha), fun b hb => mem_power.2 ?_⟩
  have h1 := (isOrd_rk a).succ
  exact Subset.trans (h b) (Vs_mono (isOrd_rk b) h1 (h1.1 _ ((mem_Vs h1).1 hb)))

@[defnIn] protected theorem DefF.Vs (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => Vs (F z) := by
  have h : DefF (Vs l) X fun z => Vs (psnd z) := by
    refine .of_rec hl hX (K := fun _ a => Vs a) (Φ := fun _ b g w =>
      ∃ c, c ∈ b ∧ w ⊆ app g c) (by prove_def) (fun _ a _ ha => Vs_mem_Vs' hl ha)
      (fun _ a _ ha => rec_bound hl (Vs_subset_Vs_rk) ha) (by prove_in) fun _ b g hg w => ?_
    rw [mem_Vs']
    exact exists_congr fun c => and_congr_right fun hc => by rw [hg c (subset_tc _ c hc)]
  simpa using h.comp hl hX (hF.pair hl hX hF)

@[defnIn] protected theorem DefF.rk (hF : DefF (Vs l) X F) : DefF (Vs l) X fun z => rk (F z) := by
  have h : DefF (Vs l) X fun z => rk (psnd z) := by
    refine .of_rec hl hX (K := fun _ a => rk a) (Φ := fun _ b g w =>
      ∃ c, c ∈ b ∧ w ∈ succ (app g c)) (by prove_def)
      (fun _ a _ ha => rk_mem_Vs hl ha) (fun _ a _ ha => rec_bound hl (fun b z hz => ?_) ha)
      (by prove_in) fun _ b g hg w => ?_
    · rwa [mem_Vs (isOrd_rk b), rk_ord ((isOrd_rk b).mem hz)]
    · rw [mem_rk]
      exact exists_congr fun c => and_congr_right fun hc => by rw [hg c (subset_tc _ c hc)]
  simpa using h.comp hl hX (hF.pair hl hX hF)

/-! ### Natural numbers, finite sequences and satisfaction -/

/-- The set `ω` is a definable constant. -/
protected theorem DefF.omega (hω : (omega : V) ∈ l) : DefF (Vs l) X fun _ => omega := by
  refine .of_mem hl hX (fun _ _ => ord_mem_Vs hl hω) ?_
  refine (by prove_in : DefP (Vs l) X fun p => ∀ w, w ∈ Vs l → (∅ ∈ w ∧ ∀ x, x ∈ w →
    succ x ∈ w) → psnd p ∈ w).congr fun p hp => ?_
  refine ⟨fun h w _ hw => mem_omega.1 h w hw, fun h => h _ (ord_mem_Vs hl hω)
    ⟨empty_mem_omega, fun x => succ_mem_omega⟩⟩

variable (hω : (omega : V) ∈ l)

include hω

theorem _root_.Larson2012.IsElemSub.omega_mem : (omega : V) ∈ X := by
  obtain ⟨x, hx⟩ := nonempty_iff.1 hX.2.1
  exact hX.app_mem_of_defF hl (DefF.omega hl hX hω) hx

@[defnIn] protected theorem DefF.FinSeq (hF : DefF (Vs l) X F) :
    DefF (Vs l) X fun z => FinSeq (F z) := by
  have h1 := hX.omega_mem hl hω
  exact .of_mem hl hX (fun z hz => FinSeq_mem_Vs hl hω (hF.1 z hz))
    ((by prove_in : DefP (Vs l) X fun p => ∃ k, k ∈ (omega : V) ∧
      IsFunc (psnd p) k (F (pfst p))).congr fun _ _ => by rw [mem_FinSeq])

/-- An elementary submodel of `V_l` contains all hereditarily finite sets. -/
theorem _root_.Larson2012.IsElemSub.Vs_omega_subset : Vs (omega : V) ⊆ X := by
  have h1 := hX.omega_mem hl hω
  -- the levels `V_k` are finite, and each finite set of elements of `X` is an element of `X`
  have h0 : ∅ ∈ X := hX.app_mem_of_defF hl (DefF.empty hl hX) h1
  have h2 : ∀ s, s ∈ fins X → s ∈ X := fun s hs => by
    refine fins_induction (P := fun s => s ∈ X) h0 (fun s x _ hx ih => ?_) hs
    have h3 : DefF (Vs l) X fun z => z ∪ upair x x := by prove_in
    exact hX.app_mem_of_defF hl h3 ih
  have h3 : ∀ k, k ∈ (omega : V) → Vs k ⊆ X := fun k hk => by
    refine omega_induction (P := fun k => Vs k ⊆ X) (by prove_def) (fun z hz => ?_)
      (fun k hk ih z hz => ?_) hk
    · obtain ⟨β, hβ, -⟩ := mem_Vs'.1 hz
      exact (notMem_empty β hβ).elim
    · rw [Vs_succ (isOrd_of_mem_omega hk), mem_power] at hz
      exact h2 z (mem_fins_of_subset (fins_of_subset (Vs_mem_fins hk) hz) (Subset.trans hz ih))
  intro z hz
  obtain ⟨k, hk, hz⟩ := mem_Vs'.1 hz
  exact h3 _ (succ_mem_omega hk) z (by rw [Vs_succ (isOrd_of_mem_omega hk)]; exact mem_power.2 hz)

omit hω in
@[defnIn] protected theorem DefP.leC (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => F z ≼ᶜ G z :=
  (by prove_in : DefP (Vs l) X fun z => ∃ f, f ∈ Vs l ∧ (IsFunc f (F z) (G z) ∧
    ∀ a, a ∈ F z → ∀ b, b ∈ F z → app f a = app f b → a = b)).congr fun z hz => by
      refine exists_congr fun f => ⟨fun h => ⟨?_, h.1, fun a ha b hb => h.2 a b ha hb⟩,
        fun h => ⟨h.2.1, fun a b ha hb => h.2.2 a ha b hb⟩⟩
      exact isTrans_mem_Vs hl h.1.1 (prod_mem_Vs hl (hF.1 z hz) (hG.1 z hz))

omit hω in
@[defnIn] protected theorem DefP.sizeLt (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => SizeLt (F z) (G z) :=
  (by prove_in : DefP (Vs l) X fun z => ∃ α, α ∈ G z ∧ F z ≼ᶜ α)

omit hω in
@[defnIn] protected theorem DefF.Pk (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => Pk (F z) (G z) :=
  .of_mem hl hX (fun z hz => isTrans_mem_Vs hl (fun _ h => mem_power.2 (mem_Pk.1 h).1)
    (power_mem_Vs hl (hG.1 z hz)))
    ((by prove_in : DefP (Vs l) X fun p => psnd p ⊆ G (pfst p) ∧ SizeLt (psnd p) (F (pfst p))).congr
      fun _ _ => by rw [mem_Pk])

@[defnIn] protected theorem DefP.closedSeq (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => ClosedSeq (F z) (G z) :=
  (by prove_in : DefP (Vs l) X fun z => ∀ s, s ∈ FinSeq (G z) → app (F z) s ∈ G z)

omit hl hX hω in
/-- The step of the definition of satisfaction, without quantifiers over the parts of the code. -/
private theorem satStep_iff' {N b g s : V} (hg : ∀ c, c ∈ tc b → app g c = Sat N c) :
    (s ∈ FinSeq N ∧ (b = opair ∅ (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        app s (pfst (psnd b)) = app s (psnd (psnd b)) ∨
      b = opair (succ ∅) (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        app s (pfst (psnd b)) ∈ app s (psnd (psnd b)) ∨
      b = opair (succ (succ ∅)) (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        (s ∈ app g (pfst (psnd b)) → s ∈ app g (psnd (psnd b))) ∨
      b = opair (succ (succ (succ ∅))) (psnd b) ∧ ∀ x, x ∈ N → snoc s x ∈ app g (psnd b))) ↔
    s ∈ Sat N b := by
  rw [mem_Sat_iff]
  refine and_congr_right fun _ => or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · refine ⟨fun h => ⟨_, _, h⟩, ?_⟩
    rintro ⟨i, j, rfl, h⟩
    simpa using h
  · refine ⟨fun h => ⟨_, _, h⟩, ?_⟩
    rintro ⟨i, j, rfl, h⟩
    simpa using h
  · constructor
    · rintro ⟨h, h'⟩
      refine ⟨_, _, h, ?_⟩
      have h1 : pfst (psnd b) ∈ tc b := by
        have := mem_tc_opair_left (t := succ (succ ∅)) (a := pfst (psnd b)) (b := psnd (psnd b))
        rwa [← h] at this
      have h2 : psnd (psnd b) ∈ tc b := by
        have := mem_tc_opair_right (t := succ (succ ∅)) (a := pfst (psnd b)) (b := psnd (psnd b))
        rwa [← h] at this
      rw [← hg _ h1, ← hg _ h2]; exact h'
    · rintro ⟨i, j, rfl, h⟩
      simpa [hg _ mem_tc_opair_left, hg _ mem_tc_opair_right] using h
  · constructor
    · rintro ⟨h, h'⟩
      refine ⟨_, h, ?_⟩
      have h1 : psnd b ∈ tc b := by
        have := mem_tc_opair (t := succ (succ (succ ∅))) (a := psnd b)
        rwa [← h] at this
      rw [← hg _ h1]; exact h'
    · rintro ⟨i, rfl, h⟩
      simpa [hg _ mem_tc_opair] using h

@[defnIn] protected theorem DefF.Sat (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => Sat (F z) (G z) := by
  have hsub : ∀ {p : V}, p ∈ Vs l → ∀ a, Sat p a ∈ power (FinSeq p) := fun _ a =>
    mem_power.2 (Sat_subset _ a)
  have hW : ∀ {p : V}, p ∈ Vs l → power (FinSeq p) ∈ Vs l := fun hp =>
    power_mem_Vs hl (FinSeq_mem_Vs hl hω hp)
  refine DefF.op₂ hl hX (K := Sat) (.of_rec hl hX (by prove_def)
    (fun p a hp _ => isTrans_Vs hl.1 _ (hW hp) _ (hsub hp a))
    (fun p a hp _ => ⟨_, hW hp, fun b _ => hsub hp b⟩) (Φ := fun N b g s =>
      s ∈ FinSeq N ∧ (b = opair ∅ (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        app s (pfst (psnd b)) = app s (psnd (psnd b)) ∨
      b = opair (succ ∅) (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        app s (pfst (psnd b)) ∈ app s (psnd (psnd b)) ∨
      b = opair (succ (succ ∅)) (opair (pfst (psnd b)) (psnd (psnd b))) ∧
        (s ∈ app g (pfst (psnd b)) → s ∈ app g (psnd (psnd b))) ∨
      b = opair (succ (succ (succ ∅))) (psnd b) ∧ ∀ x, x ∈ N → snoc s x ∈ app g (psnd b)))
    (by prove_in) fun p b g hg w => satStep_iff' hg) hF hG

/-! ### Elementary submodels and semi-properness -/

@[defnIn] protected theorem DefP.isElemSub (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => IsElemSub (F z) (G z) := by
  have h1 := hX.omega_mem hl hω
  exact (by prove_in : DefP (Vs l) X fun z => F z ⊆ G z ∧ F z ≠ ∅ ∧ ∀ c, c ∈ Vs (omega : V) →
    ∀ s, s ∈ FinSeq (F z) → (s ∈ Sat (F z) c ↔ s ∈ Sat (G z) c))

omit hω in
@[defnIn] protected theorem DefP.endExtends (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefP (Vs l) X fun z => EndExtends (F z) (G z) :=
  (by prove_in : DefP (Vs l) X fun z => G z ⊆ F z ∧ G z = F z ∩ Vs (rk (G z)))

@[defnIn] protected theorem DefF.sp (hF : DefF (Vs l) X F) (hG : DefF (Vs l) X G) :
    DefF (Vs l) X fun z => sp (F z) (G z) := by
  refine .of_mem hl hX (fun z hz => isTrans_mem_Vs hl
    (fun _ h => mem_power.2 (mem_sp.1 h).1.1) (power_mem_Vs hl (Vs_mem_Vs' hl
      (isTrans_mem_Vs hl (fun _ h => h) ((DefF.succ hl hX hF).1 z hz))))) ?_
  refine (by prove_in : DefP (Vs l) X fun p => psnd p ∈ Pk (F (pfst p)) (Vs (succ (F (pfst p)))) ∧
    IsElemSub (psnd p) (Vs (succ (F (pfst p)))) ∧ G (pfst p) ∈ psnd p ∧
      ∃ Y, Y ∈ power (Vs (succ (F (pfst p)))) ∧ (IsElemSub Y (Vs (succ (F (pfst p)))) ∧
        psnd p ⊆ Y ∧ EndExtends (Y ∩ Vs (F (pfst p))) (psnd p ∩ Vs (F (pfst p))) ∧
          ∃ d, d ∈ G (pfst p) ∧ d ∈ Y ∧ Y ∩ sUnion d ∈ d)).congr fun p _ => ?_
  rw [mem_sp, mem_Pk]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun Y => ⟨fun h => ⟨mem_power.2 h.1.1, h⟩, fun h => h.2⟩

end Calculus

/-! ### Restriction of elementary submodels -/

section Restrict

variable (hl : IsLim l) (hω : (omega : V) ∈ l) (hX : IsElemSub X (Vs l))

include hl hω hX

/-- A finite sequence of elements of `X ≺ V_l` is an element of `X`. -/
theorem _root_.Larson2012.IsElemSub.finSeq_mem {s : V} (hs : s ∈ FinSeq X) : s ∈ X := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  -- the restrictions of `s` to the natural numbers below `k`
  have key : ∀ j, j ∈ (omega : V) → ∀ t, IsFunc t j X → t ∈ X := fun j hj => by
    refine omega_induction (P := fun j => ∀ t, IsFunc t j X → t ∈ X) (by prove_def)
      (fun t ht => ?_) (fun j hj ih t ht => ?_) hj
    · rw [show t = ∅ from eq_empty_iff.2 fun p hp => by
        obtain ⟨a, b, ha, -⟩ := mem_prod.1 (ht.1 p hp)
        exact notMem_empty a ha]
      exact hX.Vs_omega_subset hl hω _ (ord_mem_Vs isLim_omega empty_mem_omega)
    · have h1 : j ⊆ succ j := fun z hz => mem_succ.2 (.inl hz)
      have h2 : j ∈ succ j := mem_succ.2 (.inr rfl)
      have h3 := ht.rst h1
      have h4 := ih _ h3
      have h5 := ht.app_mem h2
      have h6 : DefF (Vs l) X fun z => snoc z (app t j) := by prove_in
      have h7 := hX.app_mem_of_defF hl h6 h4
      rwa [show snoc (rst t j) (app t j) = t from (isFunc_snoc h3 h5).ext ht fun i hi => by
        rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc_of_mem h3 h5 hi, ht.app_rst h1 hi]
        · rw [app_snoc_last h3 h5] ] at h7
  exact key k hk s hs

/-- If `X ≺ V_l` and `N ∈ X` is nonempty, then `X ∩ N ≺ N`. -/
theorem _root_.Larson2012.IsElemSub.inter {N : V} (hN : N ∈ X) (h0 : N ≠ ∅) :
    IsElemSub (X ∩ N) N := by
  have hω' := hX.Vs_omega_subset hl hω
  refine isElemSub_of_exists (fun z hz => (mem_inter.1 hz).2) ?_ fun c hc s hs x hx h => ?_
  · obtain ⟨z, hz⟩ := nonempty_iff.1 h0
    obtain ⟨u, hu, h⟩ := hX.exists_mem (P := fun u => u ∈ N) (by prove_in)
      ⟨z, isTrans_Vs hl.1 _ (hX.1 N hN) z hz, hz⟩
    exact nonempty_iff.2 ⟨u, mem_inter.2 ⟨hu, h⟩⟩
  · have h1 := hX.finSeq_mem hl hω (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
    have h2 := hω' c hc
    obtain ⟨u, hu, h3, h4⟩ := hX.exists_mem (P := fun u => u ∈ N ∧ snoc s u ∈ Sat N c)
      (by prove_in) ⟨x, isTrans_Vs hl.1 _ (hX.1 N hN) x hx, hx, h⟩
    exact ⟨u, mem_inter.2 ⟨hu, h3⟩, h4⟩

end Restrict

end SetModel
