module

public import Larson2012.ForcingApplications.LiftedGenerics
public import Larson2012.ForcingApplications.TowerFilters
public import Larson2012.StationaryTower.ConstructibleUltrapower
public import SetModel.StationaryTower.ImageOfTrees

/-!
# Factoring a forcing notion (Section 4, 4.1 to 4.4)

In 4.1 and 4.2, `(B, R)` and `(C, S)` are complete Boolean algebras of `V`, and `σ` is a name for a
`V`-generic filter on `C`, for the forcing notion of the nonzero elements of `B`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.QuotientForcing

namespace Larson2012

universe u v w

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- `σ` is a `ℚ`-name for a `V`-generic filter on `ℙ`, and every condition of `ℙ` is forced by some
condition of `ℚ` to be in this filter. -/
structure IsGenName (ℚ ℙ : ForcingNotion V) (σ : V) : Prop where
  gen : ∀ H : Generic ℚ, ∃ g : Generic ℙ, ∀ x, x ∈ H.val σ ↔ ∃ p, p ∈ g ∧ x = H.chkEmb p
  forced : ∀ p, p ∈ ℙ.P → ∃ q, q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → H.chkEmb p ∈ H.val σ

section Boolean

variable {B R C S σ : V} (hB : IsCBA B R) (hC : IsCBA C S)

/-- The Boolean value `[[Ǎ ∈ σ]]` in `B`: the least upper bound of the conditions that force
`Ǎ ∈ σ`. It is the value at `A` of the embedding `π` of Remark 4.1. -/
noncomputable def bval (hB : IsCBA B R) (σ A : V) : V :=
  lubOf B R (sep (cbaP B R) fun b => ∀ H : Generic (cbaF B R hB), b ∈ H → H.chkEmb A ∈ H.val σ)

/-- `E ≤ F` in the quotient of `B` by the `π`-image of the complement of the generic filter `g` on
`C`: the difference `E ∖ F` is below `π(A)` for some `A ∈ C ∖ g`. -/
def QuoLe (hB : IsCBA B R) (hC : IsCBA C S) (σ : V) (g : Generic (cbaF C S hC)) (E F : V) : Prop :=
  ∃ A, A ∈ C ∧ A ∉ g ∧ Le B R (bmeet B R E (bcompl B R F)) (bval hB σ A)

omit [Countable V] in
theorem IsGenName.names {ℚ ℙ : ForcingNotion V} {σ : V} (h : IsGenName ℚ ℙ σ) :
    NamesGen ℚ ℙ σ := h.gen

theorem IsGenName.exists_mem {ℚ ℙ : ForcingNotion V} {σ : V} (h : IsGenName ℚ ℙ σ) (p : V)
    (hp : p ∈ ℙ.P) : ∃ H : Generic ℚ, H.chkEmb p ∈ H.val σ :=
  let ⟨_, hq, h1⟩ := h.forced p hp; let ⟨H, hH⟩ := exists_generic ℚ hq; ⟨H, h1 H hH⟩

theorem bval_eq (A : V) : bval hB σ A =
    lubOf B R (sep (cbaP B R) fun b => QuotientForcing.In (cbaF B R hB) σ b A) := by
  have h : ∀ b, (b ∈ cbaP B R → QuotientForcing.In (cbaF B R hB) σ b A) ↔
      ∀ H : Generic (cbaF B R hB), b ∈ H → H.chkEmb A ∈ H.val σ := fun b =>
    ⟨fun h H hH => (h (H.mem_P hH)).2 H hH, fun h hb => ⟨hb, h⟩⟩
  have h1 : sep (cbaP B R) (fun b => ∀ H : Generic (cbaF B R hB), b ∈ H →
      H.chkEmb A ∈ H.val σ) = sep (cbaP B R) fun b => QuotientForcing.In (cbaF B R hB) σ b A := by
    refine SetModel.ext fun b => ?_
    rw [mem_sep ((by prove_def : DP fun c : Fin 1 → V => c 0 ∈ cbaP B R →
      QuotientForcing.In (cbaF B R hB) σ (c 0) A).congr fun c => (h (c 0)).symm), mem_sep]
    exact and_congr_right fun hb => (h b).symm.trans ⟨fun h1 => h1 hb, fun h1 _ => h1⟩
  rw [bval, h1]

@[defn] protected theorem DT.bval {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => bval hB σ (f c) := by simp only [bval_eq]; prove_def

variable {hB} {hC} in
/-- The generic filter `H` on `B` contains `[[Ǎ ∈ σ]]` if and only if `A ∈ σ_H`. -/
theorem mem_bval {A : V} {H : Generic (cbaF B R hB)} : bval hB σ A ∈ H ↔ H.chkEmb A ∈ H.val σ := by
  rw [bval_eq, hB.gen_lub fun b hb => (mem_cbaP.1 ((mem_sep).1 hb).1).1]
  refine ⟨fun ⟨b, hb, h⟩ => ((mem_sep).1 hb).2.2 H h, fun h => ?_⟩
  obtain ⟨b, hb, h1⟩ := QuotientForcing.exists_in H h
  exact ⟨b, (mem_sep).2 ⟨H.mem_P hb, h1⟩, hb⟩

theorem bval_mem (A : V) : bval hB σ A ∈ B := by
  rw [bval_eq]; exact hB.lub_mem fun b hb => (mem_cbaP.1 ((mem_sep).1 hb).1).1

variable {hB} {hC} in
/-- The preorder of the quotient in terms of the complements: `E ∖ F ≤ π(A)` for some `A ∈ C ∖ g` if
and only if `E ∧ π(A) ≤ F` for some `A ∈ g`. -/
theorem quoLe_iff (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {g : Generic (cbaF C S hC)}
    {E F : V} : QuoLe hB hC σ g E F ↔ QLe hB σ g E F := by
  have h : ∀ {H : Generic (cbaF B R hB)} {A : V}, H.chkEmb (bcompl C S A) ∈ H.val σ ↔
      H.chkEmb A ∉ H.val σ := fun {H A} => by
    rw [← hσ.names.mem_gen, hC.gen_bcompl, hσ.names.mem_gen]
  constructor
  · rintro ⟨A, hA, hAg, h1⟩
    refine ⟨bcompl C S A, hC.gen_bcompl.2 hAg, fun H hE h2 => ?_⟩
    by_contra h3
    exact h.1 h2 (mem_bval.1 (hB.gen_up (hB.gen_bmeet.2 ⟨hE, hB.gen_bcompl.2 h3⟩) h1))
  · rintro ⟨p, hp, h1⟩
    refine ⟨bcompl C S p, hC.bcompl_mem, fun h2 => hC.gen_bcompl.1 h2 hp,
      (hB.le_iff hB.bmeet_mem (bval_mem hB _)).2 fun H h2 => mem_bval.2 (h.2 fun h3 => ?_)⟩
    obtain ⟨h4, h5⟩ := hB.gen_bmeet.1 h2
    exact hB.gen_bcompl.1 h5 (h1 H h4 h3)

/-- **Remark 4.1** (`rem:4.1-embedding`). The map `π(A) = [[Ǎ ∈ σ]]` is an embedding of `C` in `B`:
it preserves the order in both directions, complements and all least upper bounds. Each of these
holds because the generic filter `H` on `B` contains `π(A)` if and only if the generic filter `σ_H`
on `C` contains `A`. -/
theorem remark4_1_embedding (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    (∀ A, A ∈ C → bval hB σ A ∈ B) ∧
    (∀ A A', A ∈ C → A' ∈ C → (Le B R (bval hB σ A) (bval hB σ A') ↔ Le C S A A')) ∧
    (∀ A, A ∈ C → bval hB σ (bcompl C S A) = bcompl B R (bval hB σ A)) ∧
    ∀ T, T ⊆ C → bval hB σ (lubOf C S T) = lubOf B R (repl T (bval hB σ)) := by
  have h : ∀ {H : Generic (cbaF B R hB)} {A : V}, bval hB σ A ∈ H ↔ A ∈ hσ.names.gen H :=
    mem_bval.trans (hσ.names.mem_gen).symm
  have hT : ∀ T, repl T (bval hB σ) ⊆ B := fun T x hx => by
    obtain ⟨A, -, rfl⟩ := (mem_repl).1 hx; exact bval_mem hB A
  refine ⟨fun A _ => bval_mem hB A, fun A A' hA hA' => ⟨fun h1 => ?_, fun h1 =>
    (hB.le_iff (bval_mem hB A) (bval_mem hB A')).2 fun H h2 => h.2 (hC.gen_up (h.1 h2) h1)⟩,
    fun A _ => hB.eq_of_gen (bval_mem hB _) hB.bcompl_mem fun H => by
      rw [h, hC.gen_bcompl, hB.gen_bcompl, h], fun T hT' =>
    hB.eq_of_gen (bval_mem hB _) (hB.lub_mem (hT T)) fun H => ?_⟩
  · -- a nonzero element below `A` and disjoint from `A'` belongs to some `σ_H`
    by_contra h2
    have h3 : bmeet C S A (bcompl C S A') ∈ cbaP C S := by
      rw [hC.le_iff hA hA'] at h2
      push Not at h2
      obtain ⟨g, h3, h4⟩ := h2
      exact g.mem_P (hC.gen_bmeet.2 ⟨h3, hC.gen_bcompl.2 h4⟩)
    obtain ⟨H, hH⟩ := hσ.exists_mem _ h3
    obtain ⟨h4, h5⟩ := hC.gen_bmeet.1 ((hσ.names.mem_gen).2 hH)
    exact hC.gen_bcompl.1 h5 (h.1 (hB.gen_up (h.2 h4) h1))
  · rw [h, hC.gen_lub hT', hB.gen_lub (hT T)]
    constructor
    · rintro ⟨A, hA, h1⟩; exact ⟨_, (mem_repl).2 ⟨A, hA, rfl⟩, h.2 h1⟩
    · rintro ⟨x, hx, h1⟩
      obtain ⟨A, hA, rfl⟩ := (mem_repl).1 hx
      exact ⟨A, hA, h.1 h1⟩

/-- The name `τ = (A, Q)` of Remark 4.1: for every generic filter `g` on `C`, `(A_g, Q_g)` is the
complete Boolean algebra of the classes `k(E)` of the elements `E` of `B` for the relation `∼`,
where `E ∼ F` if and only if `E △ F ≤ π(A)` for some `A ∈ C ∖ g`. The map `k` that sends each
element of `B` to its class is an element of `V[g]`. -/
def IsQuoName (hB : IsCBA B R) (hC : IsCBA C S) (σ A Q : V) : Prop :=
  ∀ g : Generic (cbaF C S hC), IsCBA (g.val A) (g.val Q) ∧ ∃ k : g.Ext, IsFn k (g.chkEmb B) ∧
    (∀ u, u ∈ g.val A ↔ ∃ E, E ∈ B ∧ u = app k (g.chkEmb E)) ∧
    ∀ E F, E ∈ B → F ∈ B →
      (Le (g.val A) (g.val Q) (app k (g.chkEmb E)) (app k (g.chkEmb F)) ↔ QuoLe hB hC σ g E F)

variable {hB} {hC} in
theorem isQuoName_iff (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A Q : V} :
    IsQuoName hB hC σ A Q ↔ ∀ g : Generic (cbaF C S hC),
      ∃ k, IsQuoAt hB σ g (g.val A) (g.val Q) k := by
  simp only [IsQuoName, IsQuoAt, quoLe_iff hσ, exists_and_left]

/-- **Remark 4.1** (`rem:4.1`). If `B` and `C` are complete Boolean algebras and `σ` is a `B`-name
for a `V`-generic filter on `C` such that `[[Ǎ ∈ σ]] ≠ 0` for each nonzero `A ∈ C`, then there is a
`C`-name `τ` for a complete Boolean algebra, the quotient of `B` by the image of the complement of
the generic filter, such that `B` is forcing equivalent to `C ∗ τ`. The paper omits "nonzero", and
`[[0 ∈ σ]] = 0` for every such name `σ`.

The forcing equivalence is given by a dense embedding of `C ∗ τ` in `B` (`isDenseEmb_iter`). Its
value at `(D, s)` is the least upper bound of the elements `E ∧ π(D')`, for `D' ≤ D` and `E ∈ B`
such that `D'` forces `s = ρ_E`, where `ρ_E` is a name for the class of `E`. At a condition that is
given by a pair `(D, ρ_E)` it has the value `ν(D, ρ_E) = E ∧ π(D)` of the paper
(`iterVal_eq_nu`). -/
theorem remark4_1 (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    ∃ A Q A' Q', IsQuoName hB hC σ A Q ∧
      (∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q) ∧
        g.val Q' = cbaR (g.val A) (g.val Q)) ∧
      ∃ h, ForcEquiv (iterF (cbaF C S hC) A' Q' h) (cbaF B R hB) := by
  obtain ⟨A, Q, A', Q', h⟩ := exists_quo_names hσ.names hσ.exists_mem
  obtain ⟨K, hK⟩ := exists_classMap_name fun g => (h g).1
  exact ⟨A, Q, A', Q', (isQuoName_iff hσ).2 fun g => (h g).1, fun g => (h g).2, fun g => by
    rw [(h g).2.1, (h g).2.2]; exact (hK g).1.isPoset_cba,
    (isDenseEmb_iter hσ.names hK (fun g => (h g).2.1) (fun g => (h g).2.2) _).forcEquiv⟩

/-- The set of the pairs `(A, E)` that represent the conditions `(A, ρ_E)` of `C ∗ τ` in Remark 4.1:
`A ∈ C` is not zero, `E ∈ B`, and `E ∧ π(A') ≠ 0` for all nonzero `A' ≤ A`. The paper omits
"nonzero" for `A` and for `A'`. The conditions of `C` are its nonzero elements, and no `E` satisfies
the last clause for `A' = 0`, because `π(0) = 0`. -/
noncomputable def pairP (hB : IsCBA B R) (C S σ : V) : V :=
  sep (prod (cbaP C S) B) fun z => ∀ A, Le (cbaP C S) (cbaR C S) A (pfst z) →
    bmeet B R (psnd z) (bval hB σ A) ∈ cbaP B R

/-- The order of the pairs: `(A, E) ≤ (A', E')` if `A ≤ A'` and `A` forces `ρ_E ≤ ρ_{E'}`. -/
noncomputable def pairR (hB : IsCBA B R) (hC : IsCBA C S) (σ : V) : V :=
  sep (prod (pairP hB C S σ) (pairP hB C S σ)) fun w =>
    Le (cbaP C S) (cbaR C S) (pfst (pfst w)) (pfst (psnd w)) ∧
    ∀ g : Generic (cbaF C S hC), pfst (pfst w) ∈ g →
      QuoLe hB hC σ g (psnd (pfst w)) (psnd (psnd w))

variable {hB} {hC} in
theorem mem_pairP (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A E : V} :
    opair A E ∈ pairP hB C S σ ↔ A ∈ cbaP C S ∧ E ∈ B ∧ ∀ A', Le (cbaP C S) (cbaR C S) A' A →
      ∃ H : Generic (cbaF B R hB), E ∈ H ∧ A' ∈ hσ.names.gen H := by
  rw [pairP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun A' =>
    imp_congr_right fun _ => ?_
  rw [hB.mem_cbaP_iff_gen]
  exact exists_congr fun H => by rw [hB.gen_bmeet, mem_bval, hσ.names.mem_gen]

theorem exists_of_mem_pairP {z : V} (hz : z ∈ pairP hB C S σ) : ∃ A E, z = opair A E := by
  obtain ⟨A, E, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
  exact ⟨A, E, rfl⟩

variable {hB} {hC} in
/-- `A` forces `ρ_E ≤ ρ_F` if and only if `E ∧ π(A) ≤ F`. -/
theorem forces_quoLe_iff (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A E F : V} :
    (∀ g : Generic (cbaF C S hC), A ∈ g → QuoLe hB hC σ g E F) ↔
      QuoRel hB σ E F A := by
  refine ⟨fun h H hE hH => ?_, fun h g hg => (quoLe_iff hσ).2 ⟨A, hg, h⟩⟩
  exact ((quoLe_iff hσ).1 (h _ (hσ.names.mem_gen.2 hH))).mem hσ.names hE

variable {hB} {hC} in
theorem le_pairR (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A E A' E' : V} :
    Le (pairP hB C S σ) (pairR hB hC σ) (opair A E) (opair A' E') ↔
      opair A E ∈ pairP hB C S σ ∧ opair A' E' ∈ pairP hB C S σ ∧
        Le (cbaP C S) (cbaR C S) A A' ∧ QuoRel hB σ E E' A := by
  -- the relation is definable, by the description of `forces_quoLe_iff`
  have h : ∀ w, (Le (cbaP C S) (cbaR C S) (pfst (pfst w)) (pfst (psnd w)) ∧
      ∀ g : Generic (cbaF C S hC), pfst (pfst w) ∈ g →
        QuoLe hB hC σ g (psnd (pfst w)) (psnd (psnd w))) ↔
      Le (cbaP C S) (cbaR C S) (pfst (pfst w)) (pfst (psnd w)) ∧
        QuoRel hB σ (psnd (pfst w)) (psnd (psnd w)) (pfst (pfst w)) := fun w =>
    and_congr_right fun _ => forces_quoLe_iff hσ
  rw [Le, pairR, mem_sep ((by prove_def : DP fun c : Fin 1 → V =>
    Le (cbaP C S) (cbaR C S) (pfst (pfst (c 0))) (pfst (psnd (c 0))) ∧
      QuoRel hB σ (psnd (pfst (c 0))) (psnd (psnd (c 0))) (pfst (pfst (c 0)))).congr
        fun c => h (c 0)), h, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  tauto

variable {hB} {hC} in
/-- For an element `E` of `H` there is `A ∈ σ_H` such that `(A, E)` is one of the pairs. The set
`A` is a reduction of `E`. -/
theorem exists_mem_pairP (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ)
    {H : Generic (cbaF B R hB)} {E : V} (hE : E ∈ H) :
    ∃ A, A ∈ hσ.names.gen H ∧ opair A E ∈ pairP hB C S σ := by
  obtain ⟨A, hA, h1, h2⟩ := QuotientForcing.exists_red (h := hσ.names.gen H)
    (fun q => hσ.names.mem_gen.symm) hE
  refine ⟨A, hA, (mem_pairP hσ).2 ⟨h1, hB.gen_mem' hE, fun A' hA' => ?_⟩⟩
  obtain ⟨D, hD, h3⟩ := h2 A' hA'
  obtain ⟨H', hH'⟩ := exists_generic (cbaF B R hB) hD.1
  exact ⟨H', H'.up hH' hD, hσ.names.mem_gen.2 (h3.2 H' hH')⟩

/-- The forcing notion of the pairs. -/
noncomputable def pairF (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) : ForcingNotion V where
  P := pairP hB C S σ
  R := pairR hB hC σ
  isPoset := by
    refine ⟨?_, fun z hz => ?_, fun x y z h1 h2 => ?_⟩
    · obtain ⟨b, hb⟩ := (cbaF B R hB).isPoset.1
      obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) hb
      obtain ⟨A, -, h⟩ := exists_mem_pairP hσ hH
      exact ⟨_, h⟩
    · obtain ⟨A, E, rfl⟩ := exists_of_mem_pairP hB hz
      exact (le_pairR hσ).2 ⟨hz, hz, (cbaF C S hC).isPoset.refl ((mem_pairP hσ).1 hz).1,
        fun H hE _ => hE⟩
    · obtain ⟨A₁, E₁, rfl⟩ := exists_of_mem_pairP hB h1.1
      obtain ⟨A₂, E₂, rfl⟩ := exists_of_mem_pairP hB h1.2.1
      obtain ⟨A₃, E₃, rfl⟩ := exists_of_mem_pairP hB h2.2.1
      obtain ⟨h3, -, h4, h5⟩ := (le_pairR hσ).1 h1
      obtain ⟨-, h6, h7, h8⟩ := (le_pairR hσ).1 h2
      exact (le_pairR hσ).2 ⟨h3, h6, (cbaF C S hC).isPoset.trans h4 h7,
        fun H hE hA => h8.mono hσ.names h4 H (h5 H hE hA) hA⟩

/-- The map `ν(A, ρ_E) = E ∧ π(A)`. -/
noncomputable def nuMap (hB : IsCBA B R) (C S σ : V) : V :=
  lam (pairP hB C S σ) fun z => bmeet B R (psnd z) (bval hB σ (pfst z))

variable {hB} {hC} in
theorem app_nuMap {A E : V} (hz : opair A E ∈ pairP hB C S σ) :
    app (nuMap hB C S σ) (opair A E) = bmeet B R E (bval hB σ A) := by
  rw [nuMap, app_lam hz, pfst_opair, psnd_opair]

variable {hB} {hC} in
theorem mem_nuMap (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A E : V}
    (hz : opair A E ∈ pairP hB C S σ) {H : Generic (cbaF B R hB)} :
    app (nuMap hB C S σ) (opair A E) ∈ H ↔ E ∈ H ∧ A ∈ hσ.names.gen H := by
  rw [app_nuMap hz, hB.gen_bmeet, mem_bval, hσ.names.mem_gen]

variable {hB} {hC} in
/-- The map `ν` is a dense embedding of the pairs in `B`. -/
theorem isDenseEmb_nuMap (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    IsDenseEmb (pairF hB hC hσ) (cbaF B R hB) (nuMap hB C S σ) := by
  have hC' := (cbaF C S hC).isPoset
  have h0 : ∀ {A E}, opair A E ∈ pairP hB C S σ → app (nuMap hB C S σ) (opair A E) ∈ cbaP B R :=
    fun {A E} hz => by
      obtain ⟨hA, -, h1⟩ := (mem_pairP hσ).1 hz
      obtain ⟨H, h2⟩ := h1 A (hC'.refl hA)
      exact H.mem_P ((mem_nuMap hσ hz).2 h2)
  refine ⟨(isFn_lam _).isFunc fun z hz => ?_, fun z w hzw => ?_, fun z w hz hw hzw => ?_,
    fun b hb => ?_⟩
  · obtain ⟨A, E, rfl⟩ := exists_of_mem_pairP hB hz
    exact h0 hz
  · obtain ⟨A, E, rfl⟩ := exists_of_mem_pairP hB hzw.1
    obtain ⟨A', E', rfl⟩ := exists_of_mem_pairP hB hzw.2.1
    obtain ⟨hz, hw, h1, h2⟩ := (le_pairR hσ).1 hzw
    refine le_cbaR.2 ⟨h0 hz, h0 hw, (hB.le_iff (mem_cbaP.1 (h0 hz)).1 (mem_cbaP.1 (h0 hw)).1).2
      fun H hH => ?_⟩
    obtain ⟨h3, h4⟩ := (mem_nuMap hσ hz).1 hH
    exact (mem_nuMap hσ hw).2 ⟨h2 H h3 (hσ.names.mem_gen.1 h4), (hσ.names.gen H).up h4 h1⟩
  · obtain ⟨A, E, rfl⟩ := exists_of_mem_pairP hB hz
    obtain ⟨A', E', rfl⟩ := exists_of_mem_pairP hB hw
    obtain ⟨b, h1, h2⟩ := hzw
    obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) h1.1
    obtain ⟨hE, hA⟩ := (mem_nuMap hσ hz).1 (H.up hH h1)
    obtain ⟨hE', hA'⟩ := (mem_nuMap hσ hw).1 (H.up hH h2)
    obtain ⟨D, hD, h3, h4⟩ := hB.gen_dir hE hE'
    obtain ⟨A₁, hA₁, h5⟩ := exists_mem_pairP hσ hD
    obtain ⟨A₂, hA₂, h6, h7⟩ := (hσ.names.gen H).dir hA hA'
    obtain ⟨A₃, -, h8, h9⟩ := (hσ.names.gen H).dir hA₁ hA₂
    have h10 : opair A₃ D ∈ pairP hB C S σ := (mem_pairP hσ).2
      ⟨h8.1, hB.gen_mem' hD, fun A' hA' => ((mem_pairP hσ).1 h5).2.2 A' (hC'.trans hA' h8)⟩
    exact ⟨_, (le_pairR hσ).2 ⟨h10, hz, hC'.trans h9 h6, fun H' h _ => hB.gen_up h h3⟩,
      (le_pairR hσ).2 ⟨h10, hw, hC'.trans h9 h7, fun H' h _ => hB.gen_up h h4⟩⟩
  · obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) hb
    obtain ⟨A, hA, hz⟩ := exists_mem_pairP hσ hH
    exact ⟨_, hz, le_cbaR.2 ⟨h0 hz, hb, (hB.le_iff (mem_cbaP.1 (h0 hz)).1 (mem_cbaP.1 hb).1).2
      fun H' h => ((mem_nuMap hσ hz).1 h).1⟩⟩

/-- **Remark 4.1** (`rem:4.1-pairs`). The map `ν(A, ρ_E) = E ∧ π(A)` is a dense embedding of the
pairs `(A, ρ_E)` into `B`, and the partial order of the pairs is forcing equivalent to `C ∗ τ`. The
pairs represent the conditions of `C ∗ τ` by `remark4_1_pairs_dense`. -/
theorem remark4_1_pairs (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    IsDenseEmb (pairF hB hC hσ) (cbaF B R hB) (nuMap hB C S σ) ∧
    ∀ A Q A' Q', IsQuoName hB hC σ A Q →
      (∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q) ∧
        g.val Q' = cbaR (g.val A) (g.val Q)) →
      ∀ h, ForcEquiv (pairF hB hC hσ) (iterF (cbaF C S hC) A' Q' h) := by
  refine ⟨isDenseEmb_nuMap hσ, fun A Q A' Q' hQ hQ' h => ?_⟩
  obtain ⟨K, hK⟩ := exists_classMap_name ((isQuoName_iff hσ).1 hQ)
  exact ⟨_, _, _, isDenseEmb_nuMap hσ,
    isDenseEmb_iter hσ.names hK (fun g => (hQ' g).1) (fun g => (hQ' g).2) h⟩

/-- `K` is a name for the map that sends each element of `B` to its class, for the name `(A, Q)` of
the quotient algebra. The value of `K` at `E` is the value of the name `ρ_E` of Remark 4.1. -/
def IsClassMapName (hB : IsCBA B R) (hC : IsCBA C S) (σ A Q K : V) : Prop :=
  ∀ g : Generic (cbaF C S hC), IsFn (g.val K) (g.chkEmb B) ∧
    (∀ u, u ∈ g.val A ↔ ∃ E, E ∈ B ∧ u = app (g.val K) (g.chkEmb E)) ∧
    ∀ E F, E ∈ B → F ∈ B → (Le (g.val A) (g.val Q) (app (g.val K) (g.chkEmb E))
      (app (g.val K) (g.chkEmb F)) ↔ QuoLe hB hC σ g E F)

variable {hB} {hC} in
/-- The pairs `(D, E)` of Remark 4.1 are those for which `D` forces that the class of `E` is not
zero. -/
theorem mem_pairP_iff_class (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A Q A' K : V}
    (hK : ∀ g : Generic (cbaF C S hC), IsQuoAt hB σ g (g.val A) (g.val Q) (g.val K))
    (hA' : ∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q)) {D E : V} :
    opair D E ∈ pairP hB C S σ ↔ D ∈ cbaP C S ∧ E ∈ B ∧
      ∀ g : Generic (cbaF C S hC), D ∈ g → app (g.val K) (g.chkEmb E) ∈ g.val A' := by
  rw [mem_pairP hσ]
  refine and_congr_right fun hD => and_congr_right fun hE => ⟨fun h g hg => ?_,
    fun h D' hD' => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hK g
    rw [hA']
    refine mem_cbaP.2 ⟨(h1 _).2 ⟨E, hE, rfl⟩, _,
      (h1 _).2 ⟨bcompl B R E, hB.bcompl_mem, rfl⟩, fun h3 => ?_⟩
    obtain ⟨p, hp, h4⟩ := (h2 _ _ hE hB.bcompl_mem).1 h3
    obtain ⟨D', -, h5, h6⟩ := g.dir hg hp
    obtain ⟨H, hEH, hH⟩ := h D' h5
    exact hB.gen_bcompl.1 (h4.mono hσ.names h6 H hEH (hσ.names.mem_gen.1 hH)) hEH
  · obtain ⟨g, hg⟩ := exists_generic (cbaF C S hC) hD'.1
    obtain ⟨-, -, h1, h2⟩ := hK g
    have h3 := h g (g.up hg hD')
    rw [hA'] at h3
    obtain ⟨-, u, hu, h4⟩ := mem_cbaP.1 h3
    obtain ⟨F, hF, rfl⟩ := (h1 u).1 hu
    have h5 : ¬ QuoRel hB σ E F D' := fun h5 => h4 ((h2 E F hE hF).2 ⟨D', hg, h5⟩)
    unfold QuoRel at h5
    push Not at h5
    obtain ⟨H, hEH, hH, -⟩ := h5
    exact ⟨H, hEH, hσ.names.mem_gen.2 hH⟩

variable {hB} {hC} in
/-- **Remark 4.1** (`rem:4.1-pairs`). The conditions of `C ∗ τ` can be represented as pairs
`(D, ρ_E)`, where `ρ_E` is a name for the class of `E`. The condition `(D, s)` is given by the pair
`(D, E)` if `D` forces that `s = ρ_E` (`FCls`).

* The pairs `(D, E)` of the paper are those for which `D` forces that `ρ_E` is an element of `τ`.
* Below each condition `(D, s)` of `C ∗ τ` there is one that is given by a pair `(D', E)`, with
  `D' ≤ D` and the same `s`. So the conditions that are given by pairs are dense in `C ∗ τ`.
* Below each pair `(D, E)` there is a pair `(D', E)` that gives a condition of `C ∗ τ`.
* For conditions that are given by pairs, the order of `C ∗ τ` is the order of the pairs.

For a condition `(D, s)` the element `E` with `s = ρ_E` depends on the generic filter, so that `D`
has to be extended to a condition that decides it. In the other direction, the conditions of `C ∗ τ`
contain only the names `s` that occur in `τ`, and `D` has to be extended to a condition that decides
which of them is equal to `ρ_E`. -/
theorem remark4_1_pairs_dense (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A Q A' Q' : V}
    (hQ : IsQuoName hB hC σ A Q)
    (hQ' : ∀ g : Generic (cbaF C S hC), g.val A' = cbaP (g.val A) (g.val Q) ∧
      g.val Q' = cbaR (g.val A) (g.val Q)) :
    ∃ K, IsClassMapName hB hC σ A Q K ∧
      (∀ D E, opair D E ∈ pairP hB C S σ ↔ D ∈ cbaP C S ∧ E ∈ B ∧
        ∀ g : Generic (cbaF C S hC), D ∈ g → app (g.val K) (g.chkEmb E) ∈ g.val A') ∧
      (∀ D s, opair D s ∈ iterP (cbaF C S hC) A' → ∃ D' E, opair D' E ∈ pairP hB C S σ ∧
        Le (iterP (cbaF C S hC) A') (iterR (cbaF C S hC) A' Q') (opair D' s) (opair D s) ∧
        FCls (cbaF C S hC) K D' s E) ∧
      (∀ D E, opair D E ∈ pairP hB C S σ → ∃ D' s, opair D' s ∈ iterP (cbaF C S hC) A' ∧
        Le (pairP hB C S σ) (pairR hB hC σ) (opair D' E) (opair D E) ∧
        FCls (cbaF C S hC) K D' s E) ∧
      ∀ D s E D' s' E', opair D s ∈ iterP (cbaF C S hC) A' →
        opair D' s' ∈ iterP (cbaF C S hC) A' → E ∈ B → E' ∈ B →
        FCls (cbaF C S hC) K D s E → FCls (cbaF C S hC) K D' s' E' →
        (Le (iterP (cbaF C S hC) A') (iterR (cbaF C S hC) A' Q') (opair D s) (opair D' s') ↔
          Le (pairP hB C S σ) (pairR hB hC σ) (opair D E) (opair D' E')) := by
  obtain ⟨K, hK⟩ := exists_classMap_name ((isQuoName_iff hσ).1 hQ)
  have hC' := (cbaF C S hC).isPoset
  have hP := fun {D E} => mem_pairP_iff_class (D := D) (E := E) hσ hK fun g => (hQ' g).1
  have hU : UP.{u} fun _ (c : Fin 3 → _) => c 0 = app (c 1) (c 2) := by prove_up
  -- a condition of `C ∗ τ` whose name is the class of `E` is given by a pair
  have key : ∀ {D s E}, opair D s ∈ iterP (cbaF C S hC) A' → E ∈ B →
      FCls (cbaF C S hC) K D s E → opair D E ∈ pairP hB C S σ := fun hz hE h =>
    hP.2 ⟨h.1, hE, fun g hg => by rw [← h.2 g hg]; exact (mem_iterP.1 hz).2.2 g hg⟩
  have hmono : ∀ {D D' s}, opair D s ∈ iterP (cbaF C S hC) A' →
      Le (cbaP C S) (cbaR C S) D' D → opair D' s ∈ iterP (cbaF C S hC) A' := fun hz h =>
    mem_iterP.2 ⟨(mem_iterP.1 hz).1, h.1, fun g hg => (mem_iterP.1 hz).2.2 g (g.up hg h)⟩
  refine ⟨K, fun g => ⟨(hK g).2.1, (hK g).2.2.1, fun E F hE hF =>
    ((hK g).2.2.2 E F hE hF).trans (quoLe_iff hσ).symm⟩, fun D E => hP, fun D s hz => ?_,
    fun D E hz => ?_, fun D s E D' s' E' hz hz' hE hE' h h' => ?_⟩
  · obtain ⟨-, hD, h1⟩ := mem_iterP.1 hz
    obtain ⟨g, hg⟩ := exists_generic (cbaF C S hC) hD
    have h2 := h1 g hg
    rw [(hQ' g).1] at h2
    obtain ⟨E, hE, h3⟩ := ((hK g).2.2.1 _).1 (mem_cbaP.1 h2).1
    obtain ⟨q, hq, h4⟩ := hU.exists_forced g ![s, K, chk E] h3
    obtain ⟨D', -, h5, h6⟩ := g.dir hg hq
    have h7 : FCls (cbaF C S hC) K D' s E := ⟨h5.1, fun g' hg' => h4 g' (g'.up hg' h6)⟩
    have h8 := hmono hz h5
    refine ⟨D', E, key h8 hE h7, le_iterR.2 ⟨h8, hz, h5, h5.1, fun g' hg' => ?_⟩, h7⟩
    have h9 := (mem_iterP.1 h8).2.2 g' hg'
    rw [(hQ' g').1] at h9 ⊢
    rw [(hQ' g').2]
    exact (hK g').1.isPoset_cba.refl h9
  · obtain ⟨hD, hE, h1⟩ := hP.1 hz
    obtain ⟨g, hg⟩ := exists_generic (cbaF C S hC) hD
    obtain ⟨q, s, h2, hq, h3, h4⟩ := exists_mem_iterP g (h1 g hg) hg
    obtain ⟨r, hr, h5⟩ := hU.exists_forced g ![s, K, chk E] h4.symm
    obtain ⟨D', -, h6, h7⟩ := g.dir hq hr
    have h8 : FCls (cbaF C S hC) K D' s E := ⟨h6.1, fun g' hg' => h5 g' (g'.up hg' h7)⟩
    have h9 := hmono h2 h6
    exact ⟨D', s, h9, (le_pairR hσ).2 ⟨key h9 hE h8, hz, hC'.trans h6 h3, fun H h _ => h⟩, h8⟩
  · rw [le_iterR, le_pairR hσ, ← forces_quoLe_iff hσ]
    have h1 := key hz hE h
    have h2 := key hz' hE' h'
    refine ⟨fun ⟨_, _, h3, _, h4⟩ => ⟨h1, h2, h3, fun g hg => ?_⟩, fun ⟨_, _, h3, h4⟩ =>
      ⟨hz, hz', h3, h.1, fun g hg => ?_⟩⟩
    · have h5 := h4 g hg
      rw [(hQ' g).1, (hQ' g).2, h.2 g hg, h'.2 g (g.up hg h3), le_cbaR,
        (hK g).2.2.2 E E' hE hE', ← quoLe_iff hσ] at h5
      exact h5.2.2
    · have h5 := (hP.1 h1).2.2 g hg
      have h6 := (hP.1 h2).2.2 g (g.up hg h3)
      rw [(hQ' g).1] at h5 h6 ⊢
      rw [(hQ' g).2, h.2 g hg, h'.2 g (g.up hg h3), le_cbaR]
      exact ⟨h5, h6, ((hK g).2.2.2 E E' hE hE').2 ((quoLe_iff hσ).1 (h4 g hg))⟩

variable {hB} {hC} in
/-- The dense embedding of `C ∗ τ` in `B` of `isDenseEmb_iter` extends the map `ν`: at a condition
`(D, s)` that is given by the pair `(D, E)` its value is `ν(D, ρ_E) = E ∧ π(D)`. -/
theorem iterVal_eq_nu (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) {A Q K : V}
    (hK : ∀ g : Generic (cbaF C S hC), IsQuoAt hB σ g (g.val A) (g.val Q) (g.val K)) {D s E : V}
    (hE : E ∈ B) (h : FCls (cbaF C S hC) K D s E) :
    iterVal hB (cbaF C S hC) σ K D s = bmeet B R E (bval hB σ D) := by
  refine hB.eq_of_gen (hB.lub_mem iterSet_subset) hB.bmeet_mem fun H => ?_
  rw [mem_iterVal hσ.names, hB.gen_bmeet, mem_bval, ← hσ.names.mem_gen]
  refine ⟨fun ⟨hD, F, hF, h1⟩ => ⟨?_, hD⟩, fun ⟨hEH, hD⟩ => ⟨hD, E, hEH, h.2 _ hD⟩⟩
  obtain ⟨h2, -, h3, h4⟩ := hK (hσ.names.gen H)
  have hFB := hB.gen_mem' hF
  refine QLe.mem hσ.names ((h4 F E hFB hE).1 ?_) hF
  rw [← h1, ← h.2 _ hD]
  exact h2.poset.refl ((h3 _).2 ⟨E, hE, h.2 _ hD⟩)

/-- **Exercise 4.2** (`ex:4.2`). The embedding `ν` of Remark 4.1 maps `V`-generic filters for `C ∗
τ` to `V`-generic filters for `B`: the upward closure of the image is a generic filter. The inverse
`ν⁻¹` does the reverse. The argument is the one for all dense embeddings: `IsDenseEmb.push` and
`IsDenseEmb.pull`. -/
theorem exercise4_2 (hσ : IsGenName (cbaF B R hB) (cbaF C S hC) σ) :
    (∀ K : Generic (pairF hB hC hσ), ∃ H : Generic (cbaF B R hB),
      ∀ b, b ∈ H ↔ b ∈ B ∧ ∃ z, z ∈ K ∧ Le B R (app (nuMap hB C S σ) z) b) ∧
    ∀ H : Generic (cbaF B R hB), ∃ K : Generic (pairF hB hC hσ),
      ∀ z, z ∈ K ↔ z ∈ pairP hB C S σ ∧ app (nuMap hB C S σ) z ∈ H := by
  have h := isDenseEmb_nuMap hσ
  refine ⟨fun K => ⟨h.push K, fun b => h.mem_push.trans ⟨fun ⟨z, hz, h1⟩ => ?_,
    fun ⟨_, z, hz, h1⟩ => ⟨z, hz, ?_⟩⟩⟩, fun H => ⟨h.pull H, fun z => h.mem_pull⟩⟩
  · obtain ⟨-, h2, h3⟩ := le_cbaR.1 h1
    exact ⟨(mem_cbaP.1 h2).1, z, hz, h3⟩
  · have h2 := h.func.app_mem (K.mem_P hz)
    exact le_cbaR.2 ⟨h2, hB.cbaP_up h2 h1, h1⟩

end Boolean

omit [Countable V] in
/-- If a set that does not inject into the infinite set `P` is the union of countably many sets,
then `P` injects into one of them. -/
theorem exists_leC_part {P D : V} (hP : omega ≼ᶜ P) (hD : ¬ D ≼ᶜ P) {E : V → V → Prop}
    (hE : DP fun c : Fin 2 → V => E (c 0) (c 1))
    (h : ∀ x, x ∈ D → ∃ n, n ∈ (omega : V) ∧ E n x) :
    ∃ n, n ∈ (omega : V) ∧ P ≼ᶜ sep D (E n) := by
  have hE' : ∀ n, DP fun c : Fin 1 → V => E n (c 0) := fun n => DP.comp₂ hE (.const n) (.var 0)
  have hm : ∀ n x, x ∈ sep D (E n) ↔ x ∈ D ∧ E n x := fun n x => mem_sep (hE' n)
  have hF : DT fun c : Fin 1 → V => sep D (E (c 0)) :=
    DT.sep (.const D) (DP.comp₂ hE (.var 0) (.var 1))
  by_contra hcon
  push Not at hcon
  have h1 : bigU (omega : V) (fun n => sep D (E n)) ≼ᶜ card P :=
    bigU_leC_ord (isCard_card P).isOrd (omega_subset_card hP)
      (leC_of_subset (omega_subset_card hP)) hF fun n hn =>
        ((leC_total _ _).resolve_left (hcon n hn)).trans (leC_card P)
  refine hD ((leC_of_subset fun x hx => ?_).trans (h1.trans (card_leC P)))
  obtain ⟨n, hn, h2⟩ := h x hx
  exact (mem_bigU hF).2 ⟨n, hn, (hm n x).2 ⟨hx, h2⟩⟩

/-- `f` maps some natural number to each element of `D`. -/
def EnumOf {U : Type u} [L.Structure U] [IsZF U] (f D : U) : Prop :=
  ∀ x, x ∈ D → ∃ n, n ∈ (omega : U) ∧ app f n = x

theorem UP.enumOf : UP.{u} fun _ (c : Fin 2 → _) => EnumOf (c 0) (c 1) := by
  unfold EnumOf; prove_up

/-- `s` is a generic filter that contains the condition `t` with `i(t) = f(n)`, if there is one. -/
def GenWith {U : Type u} [L.Structure U] [IsZF U] (s P R 𝒟 f i n : U) : Prop :=
  GenIn P R 𝒟 s ∧ ∀ t, t ∈ P → app i t = app f n → t ∈ s

theorem UP.genWith : UP.{u} fun _ (c : Fin 7 → _) =>
    GenWith (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold GenWith GenIn; prove_up

/-- The condition `q` forces `f(n) = x`. -/
def EnF (ℚ : ForcingNotion V) (f q n x : V) : Prop :=
  q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → app (H.val f) (H.chkEmb n) = H.chkEmb x

@[defn] protected theorem DP.enF {ℚ : ForcingNotion V} {f : V} {m : ℕ} {q n x : (Fin m → V) → V}
    (hq : DT q) (hn : DT n) (hx : DT x) : DP fun c => EnF ℚ f (q c) (n c) (x c) := by
  have hU : UP.{u} fun _ (c : Fin 3 → _) => app (c 0) (c 1) = c 2 := by prove_up
  exact (hU.forced ℚ).subst (t := ![q, fun _ => f, fun c => chk (n c), fun c => chk (x c)])
    (Fin.cases hq (Fin.cases (.const f) (Fin.cases (.chk hn) (Fin.cases (.chk hx) (nofun)))))

/-- **Remark 4.3** (`rem:4.3-name`). If `ℙ` and `ℚ` are partial orders, `ℙ` is infinite, and forcing
with `ℚ` makes `P(ℙ)^V` countable, then there is a `ℚ`-name for a `V`-generic filter on `ℙ` with the
property that every condition of `ℙ` is forced by some condition of `ℚ` to be in this filter.

The paper does not say that `ℙ` is infinite. If `ℙ` consists of two incompatible conditions and `ℚ`
is trivial, the conclusion fails (`remark4_3_false_of_finite`).

The paper gives no proof. Let `f` be a name for a map from `ω` onto `P(ℙ)^V`. The sets `S_n` of the
`x` that some condition of `ℚ` forces to be `f(n)` have the union `P(ℙ)`, so there are an `n` and an
injection `i` of `ℙ` into `S_n`. The filter named by `σ` contains the condition `t` with
`i(t) = f(n)`, if there is one. -/
theorem remark4_3_name {ℙ ℚ : ForcingNotion V} (hP : omega ≼ᶜ ℙ.P)
    (hc : ∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) : ∃ σ, IsGenName ℚ ℙ σ := by
  -- a name of an enumeration of `P(ℙ)^V`
  obtain ⟨f, hf⟩ := exists_name_forall ℚ UP.enumOf ![chk (power ℙ.P)] fun H => by
    obtain ⟨f, -, -, h⟩ := exists_enum_omega ∅ (hc H)
    exact ⟨f, h⟩
  have hf : ∀ (H : Generic ℚ) x, x ∈ power ℙ.P → ∃ n, n ∈ (omega : V) ∧
      app (H.val f) (H.chkEmb n) = H.chkEmb x := fun H x hx => by
    obtain ⟨n, hn, h⟩ := hf H (H.chkEmb x) (H.chkEmb.mem_iff.2 hx)
    rw [← H.chkEmb.map_omega] at hn
    obtain ⟨n, hn', rfl⟩ := H.chkEmb.mem_map.1 hn
    exact ⟨n, hn', h⟩
  have hU : UP.{u} fun _ (c : Fin 3 → _) => app (c 0) (c 1) = c 2 := by prove_up
  obtain ⟨n, hn, i, hi⟩ := exists_leC_part (E := fun n x => ∃ q, EnF ℚ f q n x) hP
      (not_power_leC ℙ.P) (by prove_def) fun x hx => by
    obtain ⟨q, hq⟩ := ℚ.isPoset.1
    obtain ⟨H, -⟩ := exists_generic ℚ hq
    obtain ⟨n, hn, h⟩ := hf H x hx
    obtain ⟨q, hq, h1⟩ := hU.exists_forced H ![f, chk n, chk x] h
    exact ⟨n, hn, q, H.mem_P hq, h1⟩
  have hPc : ∀ H : Generic ℚ, H.chkEmb ℙ.P ≼ᶜ omega := fun H =>
    (H.chkEmb.leC (leC_power_self ℙ.P)).trans (hc H)
  -- the filter contains the condition `t` with `i(t) = f(n)`, if there is one
  obtain ⟨σ, hσ⟩ := exists_name_forall ℚ UP.genWith
      ![chk ℙ.P, chk ℙ.R, chk (power ℙ.P), f, chk i, chk n] fun H => by
    have hp : IsPoset (H.chkEmb ℙ.P) (H.chkEmb ℙ.R) := H.chkEmb.isPoset_iff.2 ℙ.isPoset
    have h1 := H.chkEmb.isInj_iff.2 hi
    by_cases h : ∃ t, t ∈ H.chkEmb ℙ.P ∧ app (H.chkEmb i) t = app (H.val f) (H.chkEmb n)
    · obtain ⟨t, ht, h2⟩ := h
      obtain ⟨s, hs, h3⟩ := exists_genIn hp (hPc H) (hc H) ht
      exact ⟨s, h3, fun t' ht' h4 => h1.2 t' t ht' ht (h4.trans h2.symm) ▸ hs⟩
    · obtain ⟨p, hp'⟩ := hp.1
      obtain ⟨s, hs, h3⟩ := exists_genIn hp (hPc H) (hc H) hp'
      exact ⟨s, h3, fun t ht h4 => (h ⟨t, ht, h4⟩).elim⟩
  refine ⟨σ, fun H => H.chkEmb.genIn_iff.1 (hσ H).1, fun p hp => ?_⟩
  obtain ⟨q, hq, h⟩ := ((mem_sep).1 (hi.1.app_mem hp)).2
  refine ⟨q, hq, fun H hH => (hσ H).2 _ (H.chkEmb.mem_iff.2 hp) ?_⟩
  exact (H.chkEmb.map_app i p).symm.trans (h H hH).symm

/-- The partial order on the set `P` in which different elements are incompatible. -/
noncomputable def discF (P : V) (hP : ∃ p, p ∈ P) : ForcingNotion V where
  P := P
  R := sep (prod P P) fun w => pfst w = psnd w
  isPoset := by
    have h : ∀ p q, Le P (sep (prod P P) fun w => pfst w = psnd w) p q ↔ p ∈ P ∧ q ∈ P ∧ p = q :=
      fun p q => le_sep_iff (Q := fun a b => a = b) (by prove_def)
    exact ⟨hP, fun p hp => (h p p).2 ⟨hp, hp, rfl⟩, fun p q r h1 h2 => by
      obtain ⟨-, -, rfl⟩ := (h p q).1 h1; exact h2⟩

/-- **Remark 4.3** (`rem:4.3-name`) fails for finite partial orders. The partial order `ℚ` has one
condition, so that this condition forces both elements of `ℙ` to be in the filter, and these are
incompatible. -/
theorem remark4_3_false_of_finite : ∃ ℙ ℚ : ForcingNotion V,
    (∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) ∧ ¬ ∃ σ, IsGenName ℚ ℙ σ := by
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  have h2 : succ (succ (∅ : V)) ∈ (omega : V) := succ_mem_omega (succ_mem_omega empty_mem_omega)
  let ℙ : ForcingNotion V := discF (succ (succ ∅)) ⟨∅, mem_succ.2 (.inl h0)⟩
  let ℚ : ForcingNotion V := discF (succ ∅) ⟨∅, h0⟩
  refine ⟨ℙ, ℚ, fun H => ?_, ?_⟩
  · have h1 := H.chkEmb.leC (countable_of_mem_Vs_omega
      (power_mem_Vs isLim_omega (ord_mem_Vs isLim_omega h2)))
    rwa [H.chkEmb.map_omega] at h1
  · rintro ⟨σ, hσ⟩
    obtain ⟨H, hH⟩ := exists_generic ℚ h0
    have h3 : ∀ p, p ∈ ℙ.P → p ∈ hσ.names.gen H := fun p hp => by
      obtain ⟨q, hq, h4⟩ := hσ.forced p hp
      obtain rfl : q = ∅ := (mem_succ.1 hq).resolve_left (notMem_empty q)
      exact hσ.names.mem_gen.2 (h4 H hH)
    obtain ⟨r, -, h4, h5⟩ := (hσ.names.gen H).dir (h3 ∅ (mem_succ.2 (.inl h0)))
      (h3 (succ ∅) (mem_succ.2 (.inr rfl)))
    have h6 : ∀ a b, Le ℙ.P ℙ.R a b → a = b := fun a b h =>
      ((le_sep_iff (Q := fun a b => a = b) (by prove_def)).1 h).2.2
    exact notMem_empty ∅ (((h6 _ _ h4).symm.trans (h6 _ _ h5)).symm ▸ h0)

/-- **Remark 4.3** (`rem:4.3`). Under the hypotheses of `remark4_3_name`, there is a `ℙ`-name `τ`
for a partial order such that `ℙ ∗ τ` is forcing equivalent to `ℚ`.

Departure from the paper: the paper applies Remark 4.1, which is stated for complete Boolean
algebras `B` and `C`. The proof here is the argument of Remark 4.1 for the regular open algebra `B`
of `ℚ`, with the partial order `ℙ` itself in place of `C`, so that `τ` is a `ℙ`-name: `ℚ` and
`ℙ ∗ τ` have dense embeddings in `B`. -/
theorem remark4_3 {ℙ ℚ : ForcingNotion V} (hP : omega ≼ᶜ ℙ.P)
    (hc : ∀ H : Generic ℚ, H.chkEmb (power ℙ.P) ≼ᶜ omega) :
    ∃ A R h, ForcEquiv (iterF ℙ A R h) ℚ := by
  have hQ := isDenseEmb_ro ℚ
  obtain ⟨σ, hσ⟩ := remark4_3_name (ℚ := roF ℚ) hP fun H => by
    obtain ⟨E, hE, -⟩ := hQ.exists_ext_pull H
    have h1 := E.leC (hc (hQ.pull H))
    rwa [hE, E.map_omega] at h1
  obtain ⟨A, Q, A', Q', h⟩ := exists_quo_names hσ.names hσ.exists_mem
  obtain ⟨K, hK⟩ := exists_classMap_name fun g => (h g).1
  exact ⟨A', Q', fun g => by rw [(h g).2.1, (h g).2.2]; exact (hK g).1.isPoset_cba, roF ℚ, _, _,
    isDenseEmb_iter hσ.names hK (fun g => (h g).2.1) (fun g => (h g).2.2) _, hQ⟩

omit [Countable V] in
/-- If almost all elements of `c ∈ G` have a countable trace on `X ⊆ ⋃ c`, then `X` is countable in
`V[G]`. For an injection `e(A)` of `A ∩ X` in `ω`, for each `A ∈ c`, the function `A ↦ e(A)(x)` is
constant on an element of `G`, and different `x ∈ X` have different constants. -/
theorem gen_countable {o : Option V} {α X c : V} {h : Suits o α} {G : Generic (towF o α h)}
    (hc : c ∈ G) (hX : X ⊆ sUnion c) (hω : ∀ A, A ∈ c → A ∩ X ≼ᶜ omega) :
    G.chkEmb X ≼ᶜ omega := by
  -- `e` maps each element `A` of `c` to an injection of `A ∩ X` in `ω`
  obtain ⟨e, -, he⟩ := exists_fn (R := fun A f => IsInj f (A ∩ X) omega) c hω
  let F : V := lam (prod X omega) fun z => sep c fun A =>
    pfst z ∈ A ∧ app (app e A) (pfst z) = psnd z
  have hF : ∀ {x n : V}, x ∈ X → n ∈ (omega : V) → app F (opair x n) =
      sep c fun A => x ∈ A ∧ app (app e A) x = n := fun hx hn => by
    refine (app_lam (opair_mem_prod.2 ⟨hx, hn⟩)).trans ?_
    simp only [pfst_opair, psnd_opair]
  have h1 : ∀ x, x ∈ X → ∃ n, n ∈ (omega : V) ∧ OnLevel G (sUnion c) (app F (opair x n)) :=
      fun x hx => by
    obtain ⟨hd, h2⟩ := gen_fine hc (hX x hx)
    have h3 : cl G (lam (sep c fun A => x ∈ A) fun A => app (app e A) x) ∈ (uf G).j omega := by
      rw [← cl_const hd]
      exact up_lam_of (P := fun _ (c : Fin 2 → _) => c 0 ∈ c 1) (by prove_up) hd
        (F := ![fun A => app (app e A) x, fun _ => omega])
        (Fin.cases (by simp; prove_def) (Fin.cases (.const _) nofun)) fun A hA =>
          (he A ((mem_sep).1 hA).1).1.app_mem (mem_inter.2 ⟨((mem_sep).1 hA).2, hx⟩)
    rw [← im_omega, mem_im (ord_mem_Vs h.lim h.omega_mem)] at h3
    obtain ⟨n, hn, h3⟩ := h3
    refine ⟨n, hn, ?_⟩
    rw [← cl_const hd] at h3
    have h4 : OnLevel G (sUnion (sep c fun A => x ∈ A))
        (sep (sep c fun A => x ∈ A) fun A => app (app e A) x = n) :=
      (up_lam_iff (P := fun _ (c : Fin 2 → _) => c 0 = c 1) (by prove_up) hd
        (F := ![fun A => app (app e A) x, fun _ => n])
        (Fin.cases (by simp; prove_def) (Fin.cases (.const _) nofun))).1 h3
    rw [hF hx hn]
    rw [h2] at h4
    convert h4 using 1
    refine SetModel.ext fun A => ?_
    rw [mem_sep, mem_sep, mem_sep, and_assoc]
  have h3 : ∀ {y n : V}, (app (G.chkEmb F) (opair (G.chkEmb y) (G.chkEmb n)) ∈ G.gen ∧
      sUnion (app (G.chkEmb F) (opair (G.chkEmb y) (G.chkEmb n))) = G.chkEmb (sUnion c)) ↔
      OnLevel G (sUnion c) (app F (opair y n)) := by
    intro y n
    rw [← G.chkEmb.map_opair, ← G.chkEmb.map_app, ← G.chkEmb.map_sUnion, G.chkEmb.eq_iff]
    exact and_congr_left fun _ => G.chk_mem_gen
  -- the number `n` is mapped to the `x ∈ X` with `F(x, n) ∈ G`
  refine leC_of_surj_ord isOrd_omega (F := fun n => sUnion (sep (G.chkEmb X) fun x =>
    app (G.chkEmb F) (opair x n) ∈ G.gen ∧
      sUnion (app (G.chkEmb F) (opair x n)) = G.chkEmb (sUnion c))) fun b hb => ?_
  obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 hb
  obtain ⟨n, hn, h2⟩ := h1 x hx
  refine ⟨G.chkEmb n, by rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hn, ?_⟩
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => mem_sUnion.2 ⟨_, (mem_sep).2
    ⟨hb, h3.2 h2⟩, hz⟩⟩
  obtain ⟨y', hy', hz⟩ := mem_sUnion.1 hz
  obtain ⟨hy', h4⟩ := (mem_sep).1 hy'
  obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 hy'
  -- two elements of `X` with the same number are equal, by the injectivity of `e(A)`
  obtain ⟨A, h5, h6⟩ := h2.exists_mem (h3.1 h4)
  rw [hF hx hn, mem_sep] at h5
  rw [hF hy hn, mem_sep] at h6
  rwa [(he A h5.1).2 x y (mem_inter.2 ⟨h5.2.1, hx⟩) (mem_inter.2 ⟨h6.2.1, hy⟩)
    (h5.2.2.trans h6.2.2.symm)]

omit [Countable V] in
theorem suits_countable {α : V} (hl : IsLim α) (hω : omega ∈ α) : Suits (some omega) α := by
  refine ⟨hl, hω, fun κ hκ => ?_⟩
  obtain rfl := Option.some.inj hκ
  refine ⟨isReg_omega.isCard, Subset.refl _, fun h => ?_⟩
  exact not_power_leC omega ((leC_of_subset fun x hx => (isTrans_Vs hl.1) _ (power_mem_Vs hl
    (ord_mem_Vs hl hω)) x hx).trans h)

omit [Countable V] in
/-- **Remark 4.3** (`rem:4.3-tower`). If `P ∈ V_α` for a limit ordinal `α > ω`, then forcing with
`ℚ_{<α}` makes `P(P)^V` countable, and so does forcing with `ℙ_{<α}` below the condition
`[P(P)]^{ℵ_0}`. The second claim is stated for infinite `P(P)`: otherwise `[P(P)]^{ℵ_0}` is empty,
and it is not a condition.

Departure from the paper: the paper refers to Exercise 1.20 or to the last part of Exercise 1.13.
The first needs `ω₁ < α`, and the second gives only that the ordinals below `α` are countable in
`Ult(V, G)`, while `|P(P)|` can be greater than `α`. The proof here is the argument of Exercise 1.20
for the set `P(P)`: almost all elements of a condition in `G` have a countable trace on it. -/
theorem remark4_3_tower {α P : V} (hP : P ∈ Vs α) :
    (∀ (h : Suits (some omega) α) (G : Generic (towF (some omega) α h)),
      G.chkEmb (power P) ≼ᶜ omega) ∧
    (omega ≼ᶜ power P → ∀ (h : Suits none α), pkEq (power P) omega ∈ tow none α ∧
      ∀ G : Generic (towF none α h), pkEq (power P) omega ∈ G → G.chkEmb (power P) ≼ᶜ omega) := by
  refine ⟨fun h G => ?_, fun hω h => ?_⟩
  · obtain ⟨a, ha, h1⟩ := gen_exists_subset G (power_mem_Vs h.lim hP)
    exact gen_countable ha h1 fun A hA =>
      (leC_of_subset fun x hx => (mem_inter.1 hx).1).trans (mem_pkEq.1 (gen_subset ha A hA)).2.1
  · have h' := suits_countable h.lim h.omega_mem
    have hF : Fits (some omega) (power P) := ⟨nonempty_iff.2 ⟨P, mem_power.2 (Subset.refl P)⟩,
      fun κ hκ => Option.some.inj hκ ▸ hω⟩
    have h1 : sUnion (pkEq (power P) omega) = power P := h'.sUnion_subs hF
    have h2 := mem_tow.1 (h'.subs_mem hF (power_mem_Vs h.lim hP))
    refine ⟨mem_tow_none.2 ⟨h2.1, h2.2.1⟩, fun G hG => gen_countable hG (h1.symm ▸ Subset.refl _)
      fun A hA => (leC_of_subset fun x hx => (mem_inter.1 hx).1).trans (mem_pkEq.1 hA).2.1⟩

omit [IsZFC V] [Countable V] in
/-- Two end embeddings of `W`, in `V` and in `U`, give an end embedding in `U` of every transitive
set of `V` that is contained in the range of the first one. It commutes with them. -/
theorem exists_endEmb_setSub [IsZF V] {W : Type v} {U : Type w} [L.Structure W] [L.Structure U]
    (e : EndEmb W V) (e' : EndEmb W U) {S : V} (hS : IsTrans S) (h : ∀ x, x ∈ S → ∃ y, x = e y) :
    ∃ i : EndEmb (setSub S) U, ∀ w (hw : e w ∈ S), i ⟨e w, hw⟩ = e' w := by
  choose f hf using fun x : setSub S => h x x.property
  refine ⟨{ toFun := fun x => e' (f x), mem_iff' := fun x y => ?_, inj := fun x y hxy => ?_,
            exists_eq' := fun x u hu => ?_ }, fun w hw => congrArg e' (e.inj (hf ⟨e w, hw⟩)).symm⟩
  · rw [e'.mem_iff, ← e.mem_iff, ← hf, ← hf, coe_mem_coe]
  · have h1 := e'.inj hxy
    exact Subtype.ext (by rw [hf x, hf y, h1])
  · obtain ⟨w, hw, rfl⟩ := e'.mem_map.1 hu
    have h1 : e w ∈ (x : V) := by rw [hf x]; exact e.mem_iff.2 hw
    exact ⟨⟨e w, hS _ x.property _ h1⟩, congrArg e' (e.inj (hf ⟨e w, _⟩))⟩

omit [Countable V] in
theorem exists_isLim_mem_Vs (x : V) : ∃ l : V, IsLim l ∧ x ∈ Vs l := by
  obtain ⟨l, hl, h, -⟩ := exists_add_omega (isOrd_rk x)
  exact ⟨l, hl, (mem_Vs hl.1).2 h⟩

/-- **Exercise 4.4** (`ex:4.4`). Assume `V = L`. Every set `x` that is generic over `V` exists, in a
forcing extension of `V[H]`, in a class-sized model of `V = L` that is wellfounded up to any given
ordinal `β`: the generic ultrapower `Ult(V, G)` for a tower `ℚ_{<α}` with `α > β`, whose wellfounded
part contains `V_α` by Lemma 1.11(2).

That `x` exists in the model means that the transitive closure of `{x}` is isomorphic to a
transitive set of the model, by a map `e` of the following form. It sends each `y ∈ V` to `wf G y`,
the element of the wellfounded part that is identified with `y`, so that for example a real `x` goes
to the same real. It is given by a function `s ∈ V[H]` whose values are functions of `V` that
represent the values of `e`, as in `IllFounded`, so that it can be computed in the forcing extension
of `V[H]` that contains `G`.

The argument: for a condition `p₀` of `ℙ` and `X = V_l`, choose for each countable `Y ⊆ X` a filter
`F(Y)` on `ℙ ∩ Y` that contains `p₀` and meets the dense sets in `Y`. Then `[F]_G` gives a
`V`-generic filter `σ_G` on `ℙ` that belongs to `Ult(V, G)`. By genericity of `H`, for some `p₀` and
`F` there is a `p₁ ∈ H` such that each `p ≤ p₁` is forced by some condition of `ℚ_{<α}` to be in
`σ`. Forcing over `V[H]` with the quotient of `ℚ_{<α}` gives `G` with `σ_G = H`, and `Ult(V, G)`
evaluates the name of `x` with the filter `H`. By Łoś's theorem, the value of a name `t ∈ X` is
represented by the function that maps `Y` to the value of the collapsed name for the collapse of
`F(Y)`. -/
theorem exercise4_4 (hL : ∀ x : V, InL ∅ x) {ℙ : ForcingNotion V} (H : Generic ℙ) (x : H.Ext)
    {β : V} (hβ : IsOrd β) :
    ∃ (α : V) (h : Suits (some omega) α) (G : Generic (towF (some omega) α h)), β ∈ α ∧
      (∀ y : (uf G).Ult, InL ∅ y) ∧
      (∃ e : EndEmb (setSub (tc (upair x x))) (uf G).Ult,
        (∀ (y : V) (hy : H.chkEmb y ∈ tc (upair x x)), e ⟨H.chkEmb y, hy⟩ = wf G y) ∧
        ∃ s : H.Ext, IsFn s (tc (upair x x)) ∧ ∀ (y : H.Ext) (hy : y ∈ tc (upair x x)),
          ∃ a f, a ∈ G ∧ IsFn f a ∧ app s y = H.chkEmb f ∧ e ⟨y, hy⟩ = cl G f) ∧
      ∃ (𝕋 : ForcingNotion H.Ext) (K : Generic 𝕋) (g : K.Ext),
        ∀ z, z ∈ g ↔ ∃ a, a ∈ G ∧ z = K.chkEmb (H.chkEmb a) := by
  obtain ⟨τ, rfl⟩ := H.val_surjective x
  -- the set `X = V_l` contains the subsets of `ℙ` and the name `τ`
  obtain ⟨l, hl, hωl, hPl, hRl, hτl⟩ : ∃ l : V, IsLim l ∧ omega ∈ l ∧ ℙ.P ∈ Vs l ∧ ℙ.R ∈ Vs l ∧
    τ ∈ Vs l := by
    obtain ⟨l, hl, h1⟩ := exists_isLim_mem_Vs (upair omega (upair ℙ.P (upair ℙ.R τ)))
    have h2 := isTrans_Vs hl.1
    have h3 := h2 _ h1 (upair ℙ.P (upair ℙ.R τ)) (by simp)
    have h4 := h2 _ h3 (upair ℙ.R τ) (by simp)
    exact ⟨l, hl, ord_of_mem_Vs hl isOrd_omega (h2 _ h1 _ (by simp)), h2 _ h3 _ (by simp),
      h2 _ h4 _ (by simp), h2 _ h4 _ (by simp)⟩
  obtain ⟨α, hα, hlα, hβα⟩ : ∃ α : V, IsLim α ∧ l ∈ α ∧ β ∈ α := by
    obtain ⟨α, hα, h1⟩ := exists_isLim_mem_Vs (upair l β)
    exact ⟨α, hα, ord_of_mem_Vs hα hl.1 (isTrans_Vs hα.1 _ h1 _ (by simp)),
      ord_of_mem_Vs hα hβ (isTrans_Vs hα.1 _ h1 _ (by simp))⟩
  have h : Suits (some omega) α := suits_countable hα (hα.1.1 _ hlα _ hωl)
  have hX : Vs l ∈ Vs α := Vs_mem_Vs hα hlα
  have ht : IsTrans (Vs l) := isTrans_Vs hl.1
  have hω : omega ≼ᶜ Vs l := leC_of_subset (ht _ (ord_mem_Vs hl hωl))
  have hP : power ℙ.P ⊆ Vs l := ht _ (power_mem_Vs hl hPl)
  have hPX : ℙ.P ⊆ Vs l := ht _ hPl
  -- a condition in `H` such that each condition below it is forced to be in the filter named by `σ`
  obtain ⟨p₁, hp₁, p₀, F, h0, hF, hc⟩ := H.meets' (D := fun p₁ => ∃ p₀ F, p₀ ∈ ℙ.P ∧
      IsFiltFn ℙ (Vs l) p₀ F ∧ ∀ p, Le ℙ.P ℙ.R p p₁ → ∃ q, In (towF (some omega) α h)
        (filtN ℙ α (Vs l) p₀ F) q p) (by prove_def) fun p₀ h0 => by
    obtain ⟨F, hF⟩ := exists_isFiltFn (Vs l) h0
    obtain ⟨hσ, h1, -⟩ := hF.exists_name (h := h) hX ht hω hP hPX h0
    obtain ⟨a, ha⟩ := (towF (some omega) α h).isPoset.1
    obtain ⟨G, -⟩ := exists_generic _ ha
    obtain ⟨p₁, h2, h3, h4⟩ := (hσ.gen G).meets_below (D := fun p₁ =>
        (∀ p, Le ℙ.P ℙ.R p p₁ → ∃ q, In (towF (some omega) α h) (filtN ℙ α (Vs l) p₀ F) q p) ∨
        ¬ ∃ q, In (towF (some omega) α h) (filtN ℙ α (Vs l) p₀ F) q p₁) (by prove_def) (h1 G)
        fun p hp => by
      by_cases h5 : ∀ p', Le ℙ.P ℙ.R p' p →
        ∃ q, In (towF (some omega) α h) (filtN ℙ α (Vs l) p₀ F) q p'
      · exact ⟨p, ℙ.isPoset.refl hp.1, .inl h5⟩
      · push Not at h5
        obtain ⟨p', h6, h7⟩ := h5
        exact ⟨p', h6, .inr fun ⟨q, hq⟩ => h7 q hq⟩
    obtain ⟨q, -, h5⟩ := exists_in G (hσ.mem_gen.1 h2)
    exact ⟨p₁, h3, p₀, F, h0, hF, h4.resolve_right fun h6 => h6 ⟨q, h5⟩⟩
  obtain ⟨hσ, -, h1⟩ := hF.exists_name (h := h) hX ht hω hP hPX h0
  obtain ⟨G, hG, h2⟩ := hσ.exists_lift H hp₁ hc
  obtain ⟨u, hu, hval⟩ := h1 G
  rw [hG] at hu
  refine ⟨α, h, G, hβα, (up_j_iff (P := fun M (_ : Fin 0 → M) => ∀ y : M, InL ∅ y) (by prove_up)
    (uf G) ![]).2 hL, ?_, h2⟩
  -- every element of `tc {x}` is the value of a name in `V_l`
  have hy : ∀ y, y ∈ tc (upair (H.val τ) (H.val τ)) → ∃ a, a ∈ Vs l ∧ y = H.val a := fun y hy => by
    have := isZT_Vs hl hωl
    refine H.mem_sExt.1 (tc_subset (H.isTrans_sExt ht hPl hRl) (fun z hz => ?_) y hy)
    rw [mem_upair, or_self] at hz
    exact hz ▸ H.mem_sExt.2 ⟨τ, hτl, rfl⟩
  -- the model `V_α[H]` has an end embedding in the ultrapower
  have := isZT_Vs h.lim h.omega_mem
  have hM : IsTrans (Vs α) := isTrans_Vs hα.1
  have hVs : Vs l ⊆ Vs α := hM _ hX
  let H₀ := H.setGen hM (hVs _ hPl) (hVs _ hRl)
  let i := H.setExt hM (hVs _ hPl) (hVs _ hRl)
  let i' : EndEmb H₀.Ext (uf G).Ult :=
    Generic.evEmb (g := u) (wfEmb G) fun q => hu q q.property
  have hi : ∀ a (ha : a ∈ Vs α), i (H₀.val ⟨a, ha⟩) = H.val a := fun a ha =>
    H.setExt_val hM (hVs _ hPl) (hVs _ hRl) ⟨a, ha⟩
  obtain ⟨e, he⟩ := exists_endEmb_setSub i i' (isTrans_tc _) fun y h3 => by
    obtain ⟨a, ha, h4⟩ := hy y h3
    exact ⟨H₀.val ⟨a, hVs _ ha⟩, h4.trans (hi _ _).symm⟩
  refine ⟨e, fun y h3 => ?_, ?_⟩
  · obtain ⟨a, ha, h4⟩ := hy _ h3
    have h5 := H.val_mem_Vs hl.1 ha
    rw [← h4, H.chkEmb.mem_Vs_iff hl.1] at h5
    have h6 : i (H₀.val (chk ⟨y, hVs _ h5⟩)) = H.chkEmb y := Generic.evEmb_chk _ _ _
    have h7 := he (H₀.val (chk ⟨y, hVs _ h5⟩)) (h6 ▸ h3)
    simp only [h6] at h7
    exact h7.trans (Generic.evEmb_chk _ _ _)
  · let Φ : V := lam (Vs l) (valFn ℙ (Vs l) p₀ F)
    obtain ⟨s, hs, h3⟩ := exists_fn (R := fun y z => ∃ a, a ∈ H.chkEmb (Vs l) ∧ y = ev H.gen a ∧
        z = app (H.chkEmb Φ) a) (tc (upair (H.val τ) (H.val τ))) fun y h3 => by
      obtain ⟨a, ha, h4⟩ := hy y h3
      exact ⟨_, H.chkEmb a, H.chkEmb.mem_iff.2 ha, h4.trans (H.ev_gen a).symm, rfl⟩
    refine ⟨s, hs, fun y h4 => ?_⟩
    obtain ⟨a, ha, h5, h6⟩ := h3 y h4
    obtain ⟨a, ha', rfl⟩ := H.chkEmb.mem_map.1 ha
    rw [H.ev_gen] at h5
    subst h5
    rw [← H.chkEmb.map_app, show app Φ a = valFn ℙ (Vs l) p₀ F a from app_lam ha'] at h6
    have h7 := he (H₀.val ⟨a, hVs _ ha'⟩) ((hi a _).symm ▸ h4)
    simp only [hi] at h7
    exact ⟨_, _, (onLevel_cntAt hX hω (hPX _ h0) G).1, isFn_lam _, h6, h7.trans (hval a ha')⟩

omit [Countable V] in
/-- **Exercise 4.4** (`ex:4.4-illfounded`). The model must be ill-founded if the set is not in `L`:
a transitive class of `V[H]` that satisfies `V = L` is contained in `V`. The levels `L_β` are the
same in the class, in `V[H]` and in `V`, and `V[H]` has the ordinals of `V`. The argument does not
use that `V` satisfies `V = L`, and the class need not contain all ordinals. -/
theorem exercise4_4_illfounded {ℙ : ForcingNotion V} (H : Generic ℙ) {M : H.Ext → Prop}
    (hM : ∀ x y, M x → y ∈ x → M y) [IsZF (classSub M)] (hML : ∀ y : classSub M, InL ∅ y)
    (x : H.Ext) (hx : M x) : ∃ y, x = H.chkEmb y := by
  obtain ⟨α, hα, h1⟩ := hML ⟨x, hx⟩
  have h2 := (classEmb hM).mem_iff.2 h1
  rw [(classEmb hM).map_Lv, (classEmb hM).map_empty] at h2
  refine H.chkEmb.exists_of_inL (X := ∅) (fun β hβ => H.exists_eq_chk_of_isOrd hβ) (u := x) ?_
  rw [H.chkEmb.map_empty]
  exact ⟨_, (classEmb hM).isOrd_iff.2 hα, h2⟩

omit [Countable V] in
/-- **Exercise 4.4** (`ex:4.4-omega1`). The `ω₁` of a generic ultrapower of `L` by a partial order
of the form `ℚ_{<α}` is ill-founded.

The argument is that of Remark 1.22, for a new subset `u` of `ω` that is found without the
hypothesis `ω₁ < α`: the set of the `j(x)` with `x ⊆ ω` is a countable element of `Ult(V, G)`,
because `Y ↦ P(ω) ∩ Y` represents it, so some `u ⊆ ω` in `Ult(V, G)` is no `j(x)`. In `Ult(V, G)`
it is constructed before `j(ω₁)`. If `j(ω₁)` is wellfounded, then `u` is constructed in `V[G]`, and
so it is in `V`. -/
theorem exercise4_4_omega1 (hL : ∀ x : V, InL ∅ x) {ω₁ α : V} (h1 : IsOmega1 ω₁)
    {h : Suits (some omega) α} (G : Generic (towF (some omega) α h)) :
    IllFounded G ((uf G).j ω₁) := by
  obtain rfl := isOmega1_iff.1 h1
  have hωα : (omega : V) ∈ Vs α := ord_mem_Vs h.lim h.omega_mem
  have hP : power (omega : V) ∈ Vs α := power_mem_Vs h.lim hωα
  have hF : Crit.Full (uf G) omega := fun z hz => (mem_im hωα).1 (im_omega (G := G) ▸ hz)
  obtain ⟨u, hu, h2⟩ : ∃ u : (uf G).Ult, u ⊆ (uf G).j omega ∧ ∀ x, u ≠ (uf G).j x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, h3⟩ := gen_exists_subset G hP
    -- otherwise the power set of `ω` in the ultrapower is countable there
    have h4 : im G (power omega) ≼ᶜ (uf G).j omega := by
      rw [im_eq ha h3, ← cl_const ha]
      exact up_lam_of (P := fun _ (c : Fin 2 → _) => c 0 ≼ᶜ c 1) (by prove_up) ha
        (F := ![fun Y => power omega ∩ Y, fun _ => omega])
        (Fin.cases (by simp; prove_def) (Fin.cases (.const _) nofun)) fun Y hY =>
          (leC_of_subset fun x hx => (mem_inter.1 hx).2).trans (mem_pkEq.1 (gen_subset ha Y hY)).2.1
    refine not_power_leC _ ((leC_of_subset fun u hu => ?_).trans h4)
    obtain ⟨x, rfl⟩ := hcon u (mem_power.1 hu)
    exact (j_mem_im hP).2 (mem_power.2 (j_subset_j_iff.1 (mem_power.1 hu)))
  by_contra hwf
  obtain ⟨A, g, r, hA⟩ := (up_j_iff (P := fun _ c => ∀ x, x ⊆ c 0 →
    ∃ A g r, Crit.IsCodedModel (c 0) x A g r) (by unfold Crit.IsCodedModel; prove_up) (uf G)
    ![omega]).2 (fun x hx => Crit.exists_coded_model hL isOrd_omega (Subset.refl _) hx) u hu
  obtain ⟨x, hx⟩ := Crit.exists_eq_j_of_isCodedModel isOrd_omega hF hu hA hwf
  exact h2 x hx

end Larson2012
