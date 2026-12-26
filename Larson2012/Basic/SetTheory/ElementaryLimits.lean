module

public import Larson2012.Basic.SetTheory.ElementaryModels
public import SetModel.SetTheory.Mostowski
public import SetModel.Reflection.PrikryTrees

/-!
# Direct limits of elementary embeddings between transitive sets

An elementary system (`ElemSys`) assigns a transitive set `M(D)` to each element `D` of a directed
set `P` of sets, ordered by inclusion, and an elementary embedding `J(D, D') : M(D) → M(D')` to each
pair `D ⊆ D'`, so that the embeddings commute. The points of the direct limit are the pairs
`(D, x)` with `x ∈ M(D)`.

* `ElemSys.exists_limit`: if the membership relation between the points is well-founded
  (`ElemSys.WF`), then the transitive collapse of the direct limit is a transitive set `N` with
  elementary embeddings `K(D) : M(D) → N` that commute with the maps `J(D, D')`, and every element
  of `N` is in the range of some `K(D)`. The embeddings are elementary by induction on the formulas.
* `ElemSys.wf_of_countable`: the direct limit is well-founded under dependent choice if every
  countable subset of `P` has an upper bound. An infinite descending sequence of points would give
  one in `M(D)`, for a common upper bound `D`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Two sequences of pairs with a common side are composed entry by entry. -/
theorem exists_factor {M N ρ σ σ' q : V} (hσ : σ ⊆ prod M N)
    (h : ∀ x y, opair x y ∈ σ → ∃ z, opair x z ∈ ρ ∧ opair z y ∈ σ') (hq : q ∈ FinSeq σ) :
    ∃ r q', r ∈ FinSeq ρ ∧ q' ∈ FinSeq σ' ∧ fsq r = fsq q ∧ snq r = fsq q' ∧ snq q' = snq q := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom hq
  obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun i z => opair (pfst (app q i)) z ∈ ρ ∧
    opair z (psnd (app q i)) ∈ σ') hd fun i hi => by
      obtain ⟨x, y, -, -, h1⟩ := mem_prod.1 (hσ _ (hq.app_mem hi))
      rw [h1, pfst_opair, psnd_opair]
      exact h x y (h1 ▸ hq.app_mem hi)
  have key : ∀ (F : V → V) (τ : V), (DT fun c : Fin 1 → V => F (c 0)) →
      (∀ i, i ∈ dom q → F i ∈ τ) → ∃ r, r ∈ FinSeq τ ∧ dom r = dom q ∧
        ∀ i, i ∈ dom q → app r i = F i := fun F τ hF h1 =>
    ⟨lam (dom q) F, mem_FinSeq_of_isFunc hd ((isFn_lam _ hF).isFunc fun i hi => by
      rw [app_lam hi hF]; exact h1 i hi), (isFn_lam _ hF).dom_eq, fun i hi => app_lam hi hF⟩
  obtain ⟨r, hr, hrd, hr1⟩ := key (fun i => opair (pfst (app q i)) (app g i)) ρ (by prove_def)
    fun i hi => (hg i hi).1
  obtain ⟨q', hq', hqd, hq1⟩ := key (fun i => opair (app g i) (psnd (app q i))) σ' (by prove_def)
    fun i hi => (hg i hi).2
  refine ⟨r, q', hr, hq', ?_, ?_, ?_⟩
  · refine (hrd ▸ isFn_fsq r).ext (isFn_fsq q) fun i hi => ?_
    rw [app_fsq_of_mem (hrd.symm ▸ hi), hr1 i hi, pfst_opair, app_fsq_of_mem hi]
  · refine (hrd ▸ isFn_snq r).ext (hqd ▸ isFn_fsq q') fun i hi => ?_
    rw [app_snq_of_mem (hrd.symm ▸ hi), hr1 i hi, psnd_opair, app_fsq_of_mem (hqd.symm ▸ hi),
      hq1 i hi, pfst_opair]
  · refine (hqd ▸ isFn_snq q').ext (isFn_snq q) fun i hi => ?_
    rw [app_snq_of_mem (hqd.symm ▸ hi), hq1 i hi, psnd_opair, app_snq_of_mem hi]

/-- The composition of two elementary correspondences. -/
theorem Cor.comp {M M' M'' ρ ρ' σ : V} (h : Cor M M' ρ) (h' : Cor M' M'' ρ') (hσ : σ ⊆ prod M M'')
    (h1 : ∀ x y, opair x y ∈ σ → ∃ z, opair x z ∈ ρ ∧ opair z y ∈ ρ') : Cor M M'' σ := by
  refine ⟨hσ, fun c hc q hq => ?_⟩
  obtain ⟨r, q', hr, hq', h2, h3, h4⟩ := exists_factor hσ h1 hq
  rw [← h2, ← h4, h.2 c hc r hr, h3, h'.2 c hc q' hq']

theorem Cor.right_unique {M M' ρ x y y' : V} (h : Cor M M' ρ) (h1 : opair x y ∈ ρ)
    (h2 : opair x y' ∈ ρ) : y = y' := (h.eq_iff h1 h2).1 rfl

theorem Cor.left_unique {M M' ρ x x' y : V} (h : Cor M M' ρ) (h1 : opair x y ∈ ρ)
    (h2 : opair x' y ∈ ρ) : x = x' := (h.eq_iff h1 h2).2 rfl

/-- A commuting system of elementary embeddings `J(D, D') : M(D) → M(D')` between transitive sets,
for `D ⊆ D'` in the directed set `P`. -/
structure ElemSys (P : V) (M : V → V) (J : V → V → V) : Prop where
  defM : DT fun c : Fin 1 → V => M (c 0)
  defJ : DT fun c : Fin 2 → V => J (c 0) (c 1)
  trans : ∀ D, D ∈ P → IsTrans (M D)
  cor : ∀ D D', D ∈ P → D' ∈ P → D ⊆ D' → Cor (M D) (M D') (J D D')
  total : ∀ D D', D ∈ P → D' ∈ P → D ⊆ D' → ∀ x, x ∈ M D → ∃ x', opair x x' ∈ J D D'
  comp : ∀ D D' D'', D ∈ P → D' ∈ P → D'' ∈ P → D ⊆ D' → D' ⊆ D'' → ∀ x x' x'',
    opair x x' ∈ J D D' → opair x' x'' ∈ J D' D'' → opair x x'' ∈ J D D''
  dir : ∀ D D', D ∈ P → D' ∈ P → D ∪ D' ∈ P

namespace ElemSys

variable {P : V} {M : V → V} {J : V → V → V} (h : ElemSys P M J)
include h

theorem dtM {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => M (f c) :=
  h.defM.subst (t := fun _ => _) fun _ => hf

theorem dtJ {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => J (f c) (g c) :=
  h.defJ.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption

/-- The map `J(D, D)` is the identity. -/
theorem self {D x x' : V} (hD : D ∈ P) (hx : opair x x' ∈ J D D) : x = x' := by
  have h1 := h.cor D D hD hD (Subset.refl _)
  obtain ⟨x'', h2⟩ := h.total D D hD hD (Subset.refl _) x' (h1.snd_mem hx)
  have h3 := h.comp D D D hD hD hD (Subset.refl _) (Subset.refl _) _ _ _ hx h2
  exact h1.left_unique hx (h1.right_unique hx h3 ▸ h2)

omit h in
/-- The membership relation of the direct limit, for the points `(D, x)` with `x ∈ M(D)`. -/
def Lt (P : V) (J : V → V → V) (w z : V) : Prop := ∃ D x y, D ∈ P ∧ pfst w ⊆ D ∧ pfst z ⊆ D ∧
  opair (psnd w) x ∈ J (pfst w) D ∧ opair (psnd z) y ∈ J (pfst z) D ∧ x ∈ y

/-- The membership relation can be read off in every common extension. -/
theorem lt_iff {D₁ D₂ D x₁ x₂ x y : V} (h1 : D₁ ∈ P) (h2 : D₂ ∈ P) (hD : D ∈ P) (h1D : D₁ ⊆ D)
    (h2D : D₂ ⊆ D) (hx : opair x₁ x ∈ J D₁ D) (hy : opair x₂ y ∈ J D₂ D) :
    Lt P J (opair D₁ x₁) (opair D₂ x₂) ↔ x ∈ y := by
  unfold Lt
  simp only [pfst_opair, psnd_opair]
  refine ⟨fun ⟨D', x', y', hD', h1', h2', hx', hy', hxy⟩ => ?_, fun hxy =>
    ⟨D, x, y, hD, h1D, h2D, hx, hy, hxy⟩⟩
  have hE := h.dir D D' hD hD'
  have hDE : D ⊆ D ∪ D' := fun z hz => mem_union.2 (.inl hz)
  have hDE' : D' ⊆ D ∪ D' := fun z hz => mem_union.2 (.inr hz)
  have c1 := h.cor D _ hD hE hDE
  have c2 := h.cor D' _ hD' hE hDE'
  -- the images in the union
  have key : ∀ {C a b b' : V}, C ∈ P → C ⊆ D → C ⊆ D' → opair a b ∈ J C D → opair a b' ∈ J C D' →
      ∃ e, opair b e ∈ J D (D ∪ D') ∧ opair b' e ∈ J D' (D ∪ D') := by
    intro C a b b' hC hCD hCD' hab hab'
    obtain ⟨e, he⟩ := h.total D _ hD hE hDE b ((h.cor C D hC hD hCD).snd_mem hab)
    obtain ⟨e', he'⟩ := h.total D' _ hD' hE hDE' b' ((h.cor C D' hC hD' hCD').snd_mem hab')
    have h3 := h.comp C D _ hC hD hE hCD hDE _ _ _ hab he
    have h4 := h.comp C D' _ hC hD' hE hCD' hDE' _ _ _ hab' he'
    exact ⟨e, he, (h.cor C _ hC hE (Subset.trans hCD hDE)).right_unique h3 h4 ▸ he'⟩
  obtain ⟨a, ha, ha'⟩ := key h1 h1D h1' hx hx'
  obtain ⟨b, hb, hb'⟩ := key h2 h2D h2' hy hy'
  exact (c1.mem_iff ha hb).2 ((c2.mem_iff ha' hb').1 hxy)

omit h in
/-- The membership relation of the direct limit is well-founded. -/
def WF (P : V) (M : V → V) (J : V → V → V) : Prop := ∀ B : V, (∀ z, z ∈ B → pfst z ∈ P ∧
  psnd z ∈ M (pfst z) ∧ z = opair (pfst z) (psnd z)) → (∃ z, z ∈ B) →
    ∃ z, z ∈ B ∧ ∀ w, w ∈ B → ¬ Lt P J w z

/-- **The direct limit is well-founded** if every countable subset of `P` has an upper bound. -/
theorem wf_of_countable (hDC : DC V) (hP : ∀ f, IsFunc f omega P → ∃ D, D ∈ P ∧
    ∀ n, n ∈ (omega : V) → app f n ⊆ D) : WF P M J := by
  intro B hB hne
  have dM : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => M (f c) := fun hf => h.dtM hf
  have dJ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => J (f c) (g c) :=
    fun hf hg => h.dtJ hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨f, hf, -, hf1⟩ := (hDC B).exists_seq (R := fun z w => Lt P J w z) hz₀ hcon
    (by unfold Lt; prove_def)
  have hPf : IsFunc (lam omega fun n => pfst (app f n)) omega P := (isFn_lam _).isFunc
    fun n hn => by rw [app_lam hn]; exact (hB _ (hf.app_mem hn)).1
  obtain ⟨D, hD, hDn⟩ := hP _ hPf
  -- the images of the points in `M(D)`
  have h1 : ∀ n, n ∈ (omega : V) → pfst (app f n) ⊆ D := fun n hn => by
    have := hDn n hn; rwa [app_lam hn] at this
  have h2 : ∀ n, n ∈ (omega : V) → ∃ x, opair (psnd (app f n)) x ∈ J (pfst (app f n)) D :=
    fun n hn => h.total _ D (hB _ (hf.app_mem hn)).1 hD (h1 n hn) _ (hB _ (hf.app_mem hn)).2.1
  obtain ⟨X, hX⟩ : ∃ X, X = sep (M D) fun x => ∃ n, n ∈ (omega : V) ∧
    opair (psnd (app f n)) x ∈ J (pfst (app f n)) D := ⟨_, rfl⟩
  have hmX : ∀ x, x ∈ X ↔ x ∈ M D ∧ ∃ n, n ∈ (omega : V) ∧
      opair (psnd (app f n)) x ∈ J (pfst (app f n)) D := fun x => by
    rw [hX, mem_sep (by prove_def)]
  have h3 : ∀ {n x : V}, n ∈ (omega : V) → opair (psnd (app f n)) x ∈ J (pfst (app f n)) D →
      x ∈ X := fun hn hx => (hmX _).2 ⟨(h.cor _ D (hB _ (hf.app_mem hn)).1 hD (h1 _ hn)).snd_mem hx,
    _, hn, hx⟩
  obtain ⟨x₀, hx₀⟩ := h2 ∅ empty_mem_omega
  obtain ⟨x, hx, hx1⟩ := exists_disjoint (x := X) fun h4 =>
    notMem_empty x₀ (h4 ▸ h3 empty_mem_omega hx₀)
  obtain ⟨-, n, hn, hxn⟩ := (hmX x).1 hx
  obtain ⟨y, hy⟩ := h2 _ (succ_mem_omega hn)
  refine hx1 y ?_ (h3 (succ_mem_omega hn) hy)
  have h5 := hf1 n hn
  have b1 := hB _ (hf.app_mem hn)
  have b2 := hB _ (hf.app_mem (succ_mem_omega hn))
  rw [b1.2.2, b2.2.2] at h5
  exact (h.lt_iff b2.1 b1.1 hD (h1 _ (succ_mem_omega hn)) (h1 n hn) hy hxn).1 h5

/-- The collapse of the direct limit: the values `C(D, x)` for `x ∈ M(D)` are invariant under the
maps `J(D, D')`, and `x ↦ C(D, x)` is an embedding for the relation `∈`. -/
theorem exists_collapse (hwf : WF P M J) : ∃ c : V,
    (∀ D x, D ∈ P → x ∈ M D → ∀ u, u ∈ app c (opair D x) → ∃ D' x', D' ∈ P ∧ x' ∈ M D' ∧
      u = app c (opair D' x')) ∧
    (∀ D D' x x', D ∈ P → D' ∈ P → D ⊆ D' → opair x x' ∈ J D D' →
      app c (opair D x) = app c (opair D' x')) ∧
    (∀ D x y, D ∈ P → x ∈ M D → y ∈ M D → (app c (opair D x) = app c (opair D y) ↔ x = y)) ∧
    ∀ D x y, D ∈ P → x ∈ M D → y ∈ M D → (app c (opair D x) ∈ app c (opair D y) ↔ x ∈ y) := by
  have dM : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => M (f c) := fun hf => h.dtM hf
  have dJ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => J (f c) (g c) :=
    fun hf hg => h.dtJ hf hg
  obtain ⟨T, hT⟩ : ∃ T, ∀ z, z ∈ T ↔ pfst z ∈ P ∧ psnd z ∈ M (pfst z) ∧
      z = opair (pfst z) (psnd z) := by
    refine ⟨bigU P fun D => prod (upair D D) (M D), fun z => ?_⟩
    rw [mem_bigU (by prove_def)]
    constructor
    · rintro ⟨D, hD, hz⟩
      obtain ⟨a, x, ha, hx, rfl⟩ := mem_prod.1 hz
      rw [mem_upair, or_self] at ha
      subst ha
      simp only [pfst_opair, psnd_opair]
      exact ⟨hD, hx, trivial⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨_, h1, h3 ▸ opair_mem_prod.2 ⟨by simp, by simpa using h2⟩⟩
  have hTo : ∀ {D x : V}, D ∈ P → x ∈ M D → opair D x ∈ T := fun hD hx =>
    (hT _).2 (by simpa using ⟨hD, hx⟩)
  obtain ⟨c, hc⟩ := SetModel.exists_collapse (S := T) (R := Lt P J) (by unfold Lt; prove_def)
    fun B hB hne => hwf B (fun z hz => (hT z).1 (hB z hz)) hne
  have hU : ∀ {D D' : V}, D ⊆ D ∪ D' ∧ D' ⊆ D ∪ D' := fun {D D'} =>
    ⟨fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
  have hmem : ∀ D x, D ∈ P → x ∈ M D → ∀ u, u ∈ app c (opair D x) ↔ ∃ D' x', D' ∈ P ∧ x' ∈ M D' ∧
      Lt P J (opair D' x') (opair D x) ∧ u = app c (opair D' x') := fun D x hD hx u => by
    rw [hc _ (hTo hD hx)]
    constructor
    · rintro ⟨z, hz, h1, h2⟩
      have h3 := (hT z).1 hz
      exact ⟨_, _, h3.1, h3.2.1, h3.2.2 ▸ h1, h3.2.2 ▸ h2⟩
    · rintro ⟨D', x', hD', hx', h1, h2⟩
      exact ⟨_, hTo hD' hx', h1, h2⟩
  -- invariance
  have hinv : ∀ D D' x x', D ∈ P → D' ∈ P → D ⊆ D' → opair x x' ∈ J D D' →
      app c (opair D x) = app c (opair D' x') := by
    intro D D' x x' hD hD' hDD hx
    have hxM := (h.cor D D' hD hD' hDD).fst_mem hx
    have hxM' := (h.cor D D' hD hD' hDD).snd_mem hx
    refine ext fun u => ?_
    rw [hmem D x hD hxM, hmem D' x' hD' hxM']
    refine exists_congr fun E => exists_congr fun w => and_congr_right fun hE =>
      and_congr_right fun hw => and_congr_left fun _ => ?_
    have hF := h.dir E D' hE hD'
    obtain ⟨w', hw'⟩ := h.total E _ hE hF hU.1 w hw
    obtain ⟨y, hy⟩ := h.total D' _ hD' hF hU.2 x' hxM'
    rw [h.lt_iff hE hD' hF hU.1 hU.2 hw' hy, h.lt_iff hE hD hF hU.1 (Subset.trans hDD hU.2) hw'
      (h.comp D D' _ hD hD' hF hDD hU.2 _ _ _ hx hy)]
  -- injectivity
  have hinj : ∀ u D x y, D ∈ P → x ∈ M D → y ∈ M D → u = app c (opair D x) →
      u = app c (opair D y) → x = y := by
    refine fun u => mem_induction (P := fun u => ∀ D x y, D ∈ P → x ∈ M D → y ∈ M D →
      u = app c (opair D x) → u = app c (opair D y) → x = y) (by prove_def) (fun u ih => ?_) u
    have key : ∀ D x y, D ∈ P → x ∈ M D → y ∈ M D → u = app c (opair D x) →
        u = app c (opair D y) → x ⊆ y := by
      intro D x y hD hx hy h1 h2 a ha
      have haM := h.trans D hD x hx a ha
      obtain ⟨a₀, ha₀⟩ := h.total D D hD hD (Subset.refl _) a haM
      obtain ⟨x₀, hx₀⟩ := h.total D D hD hD (Subset.refl _) x hx
      obtain ⟨y₀, hy₀⟩ := h.total D D hD hD (Subset.refl _) y hy
      have hau : app c (opair D a) ∈ u := by
        rw [h1, hmem D x hD hx]
        refine ⟨D, a, hD, haM, (h.lt_iff hD hD hD (Subset.refl _) (Subset.refl _) ha₀ hx₀).2 ?_,
          rfl⟩
        rwa [← h.self hD ha₀, ← h.self hD hx₀]
      have hau' := hau
      rw [h2, hmem D y hD hy] at hau'
      obtain ⟨E, b, hE, hb, h3, h4⟩ := hau'
      have hF := h.dir D E hD hE
      obtain ⟨a', ha'⟩ := h.total D _ hD hF hU.1 a haM
      obtain ⟨y', hy'⟩ := h.total D _ hD hF hU.1 y hy
      obtain ⟨b', hb'⟩ := h.total E _ hE hF hU.2 b hb
      have c1 := h.cor D _ hD hF hU.1
      have c2 := h.cor E _ hE hF hU.2
      have h5 := (h.lt_iff hE hD hF hU.2 hU.1 hb' hy').1 h3
      have h6 := ih _ hau _ a' b' hF (c1.snd_mem ha') (c2.snd_mem hb')
        (hinv D _ a a' hD hF hU.1 ha') (h4.trans (hinv E _ b b' hE hF hU.2 hb'))
      exact (c1.mem_iff ha' hy').2 (h6 ▸ h5)
    exact fun D x y hD hx hy h1 h2 => Subset.antisymm (key D x y hD hx hy h1 h2)
      (key D y x hD hy hx h2 h1)
  refine ⟨c, fun D x hD hx u hu => ?_, hinv, fun D x y hD hx hy =>
    ⟨fun h1 => hinj _ D x y hD hx hy rfl h1, fun h1 => h1 ▸ rfl⟩, fun D x y hD hx hy => ?_⟩
  · obtain ⟨D', x', hD', hx', -, h1⟩ := (hmem D x hD hx u).1 hu
    exact ⟨D', x', hD', hx', h1⟩
  · rw [hmem D y hD hy]
    constructor
    · rintro ⟨E, b, hE, hb, h3, h4⟩
      have hF := h.dir D E hD hE
      obtain ⟨x', hx'⟩ := h.total D _ hD hF hU.1 x hx
      obtain ⟨y', hy'⟩ := h.total D _ hD hF hU.1 y hy
      obtain ⟨b', hb'⟩ := h.total E _ hE hF hU.2 b hb
      have c1 := h.cor D _ hD hF hU.1
      have c2 := h.cor E _ hE hF hU.2
      have h5 := (h.lt_iff hE hD hF hU.2 hU.1 hb' hy').1 h3
      have h6 := hinj _ _ x' b' hF (c1.snd_mem hx') (c2.snd_mem hb') (hinv D _ x x' hD hF hU.1 hx')
        (h4.trans (hinv E _ b b' hE hF hU.2 hb'))
      exact (c1.mem_iff hx' hy').2 (h6 ▸ h5)
    · intro hxy
      obtain ⟨x₀, hx₀⟩ := h.total D D hD hD (Subset.refl _) x hx
      obtain ⟨y₀, hy₀⟩ := h.total D D hD hD (Subset.refl _) y hy
      refine ⟨D, x, hD, hx, (h.lt_iff hD hD hD (Subset.refl _) (Subset.refl _) hx₀ hy₀).2 ?_, rfl⟩
      rwa [← h.self hD hx₀, ← h.self hD hy₀]

/-- **The direct limit of an elementary system**, if it is well-founded. The limit `N` is a
transitive set, the maps `K(D) : M(D) → N` are elementary embeddings that commute with the maps
`J(D, D')`, and every element of `N` is in the range of one of them. -/
theorem exists_limit (hwf : WF P M J) : ∃ N k : V, IsTrans N ∧
    (∀ D, D ∈ P → Cor (M D) N (app k D)) ∧
    (∀ D, D ∈ P → ∀ x, x ∈ M D → ∃ y, opair x y ∈ app k D) ∧
    (∀ D D' x x' y, D ∈ P → D' ∈ P → D ⊆ D' → opair x x' ∈ J D D' →
      (opair x y ∈ app k D ↔ opair x' y ∈ app k D')) ∧
    ∀ y, y ∈ N → ∃ D x, D ∈ P ∧ opair x y ∈ app k D := by
  have dM : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => M (f c) := fun hf => h.dtM hf
  obtain ⟨c, h1, hinv, hinj, hmem⟩ := h.exists_collapse hwf
  obtain ⟨N, hN⟩ : ∃ N, ∀ y, y ∈ N ↔ ∃ D x, D ∈ P ∧ x ∈ M D ∧ y = app c (opair D x) := by
    refine ⟨bigU P fun D => repl (M D) fun x => app c (opair D x), fun y => ?_⟩
    rw [mem_bigU (by prove_def)]
    constructor
    · rintro ⟨D, hD, hy⟩
      obtain ⟨x, hx, rfl⟩ := (mem_repl (by prove_def)).1 hy
      exact ⟨D, x, hD, hx, rfl⟩
    · rintro ⟨D, x, hD, hx, rfl⟩
      exact ⟨D, hD, (mem_repl (by prove_def)).2 ⟨x, hx, rfl⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ D, D ∈ P → ∀ w, w ∈ app k D ↔
      ∃ x, x ∈ M D ∧ w = opair x (app c (opair D x)) := by
    refine ⟨lam P fun D => repl (M D) fun x => opair x (app c (opair D x)), fun D hD w => ?_⟩
    rw [app_lam hD, mem_repl (by prove_def)]
  have hkp : ∀ {D x y}, D ∈ P → (opair x y ∈ app k D ↔ x ∈ M D ∧ y = app c (opair D x)) := by
    intro D x y hD
    rw [hk D hD]
    constructor
    · rintro ⟨x', hx', h2⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
      exact ⟨hx', rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hNT : IsTrans N := fun y hy u hu => by
    obtain ⟨D, x, hD, hx, rfl⟩ := (hN y).1 hy
    exact (hN u).2 (h1 D x hD hx u hu)
  have hksub : ∀ D, D ∈ P → app k D ⊆ prod (M D) N := fun D hD w hw => by
    obtain ⟨x, hx, rfl⟩ := (hk D hD w).1 hw
    exact opair_mem_prod.2 ⟨hx, (hN _).2 ⟨D, x, hD, hx, rfl⟩⟩
  have hU : ∀ {D D' : V}, D ⊆ D ∪ D' ∧ D' ⊆ D ∪ D' := fun {D D'} =>
    ⟨fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
  have hcomm : ∀ D D' x x' y, D ∈ P → D' ∈ P → D ⊆ D' → opair x x' ∈ J D D' →
      (opair x y ∈ app k D ↔ opair x' y ∈ app k D') := fun D D' x x' y hD hD' hDD hx => by
    have c1 := h.cor D D' hD hD' hDD
    rw [hkp hD, hkp hD', hinv D D' x x' hD hD' hDD hx]
    exact and_congr_left fun _ => ⟨fun _ => c1.snd_mem hx, fun _ => c1.fst_mem hx⟩
  -- the empty set
  have hempty : ∀ D x, D ∈ P → x ∈ M D → opair ∅ ∅ ∈ app k D := by
    intro D x hD hx
    have h0 : (∅ : V) ∈ M D := (h.trans D hD).empty_mem ⟨x, hx⟩
    refine (hkp hD).2 ⟨h0, (eq_empty_iff.2 fun u hu => ?_).symm⟩
    obtain ⟨E, z, hE, hz, rfl⟩ := h1 D ∅ hD h0 u hu
    have hF := h.dir D E hD hE
    obtain ⟨e, he⟩ := h.total D _ hD hF hU.1 ∅ h0
    obtain ⟨z', hz'⟩ := h.total E _ hE hF hU.2 z hz
    have c1 := h.cor D _ hD hF hU.1
    have c2 := h.cor E _ hE hF hU.2
    obtain rfl : e = ∅ := c1.eq_of_fins (h.trans _ hF) (D := ∅)
      (fun y hy => (notMem_empty y hy).elim) (empty_mem_fins _) he
    rw [hinv D _ _ _ hD hF hU.1 he, hinv E _ _ _ hE hF hU.2 hz', hmem _ _ _ hF (c2.snd_mem hz')
      (c1.snd_mem he)] at hu
    exact notMem_empty _ hu
  -- elementarity
  have hel : ∀ d, d ∈ Vs (omega : V) → ∀ D, D ∈ P → ∀ q, q ∈ FinSeq (app k D) →
      (fsq q ∈ Sat (M D) d ↔ snq q ∈ Sat N d) := by
    refine fun d => tc_induction (P := fun d => d ∈ Vs (omega : V) → ∀ D, D ∈ P → ∀ q,
      q ∈ FinSeq (app k D) → (fsq q ∈ Sat (M D) d ↔ snq q ∈ Sat N d))
      (fun d ih hd D hD q hq => ?_) d (by prove_def)
    have hf := fsq_mem_FinSeq (hksub D hD) hq
    have hs := snq_mem_FinSeq (hksub D hD) hq
    have hqd := mem_FinSeq_dom hq
    have ih' : ∀ a, a ∈ tc d → ∀ D, D ∈ P → ∀ q, q ∈ FinSeq (app k D) →
        (fsq q ∈ Sat (M D) a ↔ snq q ∈ Sat N a) := fun a ha =>
      ih a ha (tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega _ hd) a ha)
    -- the values of the variables
    have hv : (∀ i, app (fsq q) i = ∅ ∧ app (snq q) i = ∅) ∨
        ∀ i, opair (app (fsq q) i) (app (snq q) i) ∈ app k D := by
      have h2 : ∀ i, i ∉ dom q → app (fsq q) i = ∅ ∧ app (snq q) i = ∅ := fun i hi =>
        ⟨app_eq_empty_of_notMem ((dom_fsq q).symm ▸ hi),
          app_eq_empty_of_notMem ((dom_snq q).symm ▸ hi)⟩
      by_cases h3 : ∃ x, x ∈ M D
      · obtain ⟨x, hx⟩ := h3
        refine .inr fun i => ?_
        by_cases hi : i ∈ dom q
        · obtain ⟨a, b, -, -, h4⟩ := mem_prod.1 (hksub D hD _ (hqd.2.app_mem hi))
          rw [app_fsq_of_mem hi, app_snq_of_mem hi, h4, pfst_opair, psnd_opair, ← h4]
          exact hqd.2.app_mem hi
        · rw [(h2 i hi).1, (h2 i hi).2]; exact hempty D x hD hx
      · refine .inl fun i => h2 i fun hi => h3 ?_
        obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (hksub D hD _ (hqd.2.app_mem hi))
        exact ⟨a, ha⟩
    by_cases hsh : (∃ i j, d = opair ∅ (opair i j)) ∨ (∃ i j, d = opair (succ ∅) (opair i j)) ∨
      (∃ a b, d = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, d = opair (succ (succ (succ ∅))) a
    · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · rw [mem_Sat_eq hf, mem_Sat_eq hs]
        rcases hv with hv | hv
        · rw [(hv i).1, (hv j).1, (hv i).2, (hv j).2]
        · obtain ⟨h2, h3⟩ := (hkp hD).1 (hv i)
          obtain ⟨h4, h5⟩ := (hkp hD).1 (hv j)
          rw [h3, h5, hinj D _ _ hD h2 h4]
      · rw [mem_Sat_mem hf, mem_Sat_mem hs]
        rcases hv with hv | hv
        · rw [(hv i).1, (hv j).1, (hv i).2, (hv j).2]
        · obtain ⟨h2, h3⟩ := (hkp hD).1 (hv i)
          obtain ⟨h4, h5⟩ := (hkp hD).1 (hv j)
          rw [h3, h5, hmem D _ _ hD h2 h4]
      · rw [mem_Sat_imp hf, mem_Sat_imp hs, ih' _ mem_tc_opair_left D hD q hq,
          ih' _ mem_tc_opair_right D hD q hq]
      · rw [mem_Sat_all hf, mem_Sat_all hs]
        have ha := ih' _ mem_tc_opair
        constructor
        · intro h2 y hy
          obtain ⟨E, x, hE, hx, rfl⟩ := (hN y).1 hy
          have hF := h.dir D E hD hE
          have c1 := h.cor D _ hD hF hU.1
          have c2 := h.cor E _ hE hF hU.2
          obtain ⟨x', hx'⟩ := h.total E _ hE hF hU.2 x hx
          -- the parameters are moved to the union
          obtain ⟨r, q', hr, hq', h3, h4, h5⟩ := exists_factor (hksub D hD) (ρ := J D (D ∪ E))
            (σ' := app k (D ∪ E)) (fun a b hab => by
              obtain ⟨a', ha'⟩ := h.total D _ hD hF hU.1 a ((hkp hD).1 hab).1
              exact ⟨a', ha', (hcomm D _ a a' b hD hF hU.1 ha').1 hab⟩) hq
          have h6 : fsq q' ∈ Sat (M (D ∪ E)) (opair (succ (succ (succ ∅))) a) := by
            rw [← h4, ← c1.2 _ hd r hr, h3, mem_Sat_all hf]; exact h2
          have hf' := fsq_mem_FinSeq (hksub _ hF) hq'
          have h7 : opair x' (app c (opair E x)) ∈ app k (D ∪ E) :=
            (hcomm E _ x x' _ hE hF hU.2 hx').1 ((hkp hE).2 ⟨hx, rfl⟩)
          have h8 := (mem_Sat_all hf').1 h6 x' (c2.snd_mem hx')
          rw [← fsq_snoc_pair (hksub _ hF) hq' h7, ha _ hF _ (snoc_mem_FinSeq hq' h7),
            snq_snoc_pair (hksub _ hF) hq' h7, h5] at h8
          exact h8
        · intro h2 x hx
          have h3 : opair x (app c (opair D x)) ∈ app k D := (hkp hD).2 ⟨hx, rfl⟩
          rw [← fsq_snoc_pair (hksub D hD) hq h3, ha D hD _ (snoc_mem_FinSeq hq h3),
            snq_snoc_pair (hksub D hD) hq h3]
          exact h2 _ ((hN _).2 ⟨D, x, hD, hx, rfl⟩)
    · exact iff_of_false (fun h => hsh (shape_of_mem_Sat h)) fun h => hsh (shape_of_mem_Sat h)
  refine ⟨N, k, hNT, fun D hD => ⟨hksub D hD, fun d hd q hq => hel d hd D hD q hq⟩,
    fun D hD x hx => ⟨_, (hkp hD).2 ⟨hx, rfl⟩⟩, hcomm, fun y hy => ?_⟩
  obtain ⟨D, x, hD, hx, rfl⟩ := (hN y).1 hy
  exact ⟨D, x, hD, (hkp hD).2 ⟨hx, rfl⟩⟩

end ElemSys

end SetModel
