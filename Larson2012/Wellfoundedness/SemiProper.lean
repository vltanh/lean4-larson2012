module

public import Larson2012.Basic.SetTheory.ElementarySubmodels
public import Larson2012.CompletelyJonsson.Antichains
public meta import Larson2012.Basic.SetTheory.DefinableInAttr

/-!
# Semi-proper sets of conditions (Section 3, 3.1 to 3.7)
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α κ D : V}

theorem IsBethFixed.isLim (hκ : IsBethFixed κ) : IsLim κ :=
  hκ.1.isLim (hκ.1.1.1 _ hκ.2.1)

/-- **After Definition 3.1** (`rem:3.1-subset`). `ℚ^γ_{<κ} ⊆ ℙ_{<κ}`. -/
theorem remark3_1_subset (γ κ : V) : tow (some γ) κ ⊆ tow none κ := fun _ ha =>
  mem_tow_none.2 ⟨(mem_tow.1 ha).1, (mem_tow.1 ha).2.1⟩

/-- **After Definition 3.1** (`rem:3.1-size`). For `D ⊆ ℚ^γ_{<κ}` and `X ∈ sp(D)` with `|X| ≥ γ`,
the set `Y` can be chosen of the same size as `X`. The hypothesis `|X| ≥ γ` is needed, because `Y`
contains a set of size `γ`. -/
theorem remark3_1_size (hκ : IsBethFixed κ) {γ X : V} (hD : D ⊆ tow (some γ) κ)
    (hX : X ∈ sp κ D) (hγ : γ ≼ᶜ X) (hω : omega ⊆ γ) :
    ∃ Y, CapturesBy κ (Vs (succ κ)) D X Y ∧ Y ≼ᶜ X ∧ X ≼ᶜ Y := by
  sorry

/-- **Exercise 3.2** (`ex:3.2`). If `α > ω` is a limit ordinal that is not a `ℶ`-fixed point, and
`ℙ_{<α}` contains an antichain not contained in `ℙ_{<β}` for any `β < α`, then some predense subset
of `ℙ_{<α}` is not semi-proper. The paper defines semi-proper sets only for `ℶ`-fixed points; here
the same definition is used for the limit ordinal `α`. -/
theorem exercise3_2 (h : Suits none α) (hα : ¬ IsBethFixed α)
    (hA : ∃ A, IsAnti (tow none α) A ∧ ∀ β, β ∈ α → ¬ A ⊆ Vs β) :
    ∃ D, Predense (tow none α) D ∧ ¬ IsSemiProper α D := by
  sorry

/-- **Exercise 3.3** (`ex:3.3`). Every semi-proper subset of `ℙ_{<κ}` is predense. -/
theorem exercise3_3 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) (hs : IsSemiProper κ D) :
    Predense (tow none κ) D := by
  sorry

/-- **Exercise 3.3** (`ex:3.3-size`) for the size-`γ` tower. -/
theorem exercise3_3_size {γ : V} (hκ : IsBethFixed κ) (h : Suits (some γ) κ) (hγ : γ ∈ κ)
    (hD : D ⊆ tow (some γ) κ) (hs : IsSemiProperFor (some γ) κ D) :
    PredenseIn (some γ) κ D := by
  sorry

/-- **Exercise 3.4** (`ex:3.4`). Every predense subset of `ℙ_{<κ}` in `V_κ` is semi-proper, and the
set `Y` in the definition can be `X` itself. -/
theorem exercise3_4 (hκ : IsBethFixed κ) (hD : Predense (tow none κ) D) (hDκ : D ∈ Vs κ) :
    IsSemiProper κ D ∧ ∃ c, IsClubIn (Pk κ (Vs (succ κ))) (Vs (succ κ)) c ∧
      ∀ X, X ∈ c → CapturesBy κ (Vs (succ κ)) D X X := by
  sorry

/-- **Exercise 3.4** (`ex:3.4-size`) for the size-`γ` tower. -/
theorem exercise3_4_size {γ : V} (hκ : IsBethFixed κ) (h : Suits (some γ) κ) (hγ : γ ∈ κ)
    (hD : PredenseIn (some γ) κ D) (hDκ : D ∈ Vs κ) : IsSemiProperFor (some γ) κ D := by
  sorry

/-- The property of the extension lemma 3.5 for `V_l`: every `X ≺ V_l` of size less than `κ` with
`κ, D ∈ X` has an extension `Y ≺ V_l` that end-extends it below `V_κ` and captures an element of
`D`. -/
def ExtendsIn (κ D l : V) : Prop := ∀ X, IsElemSub X (Vs l) → SizeLt X κ → κ ∈ X → D ∈ X →
  ∃ Y, CapturesBy κ (Vs l) D X Y

/-- The set `Y` in the proof of Lemma 3.5: the values `f(a)` of the functions `f ∈ X` with domain
`V_κ` at the elements `a` of `W ∩ V_κ`. -/
noncomputable def valuesAt (κ X W : V) : V :=
  bigU (sep X fun f => IsFn f (Vs κ)) fun f => repl (W ∩ Vs κ) (app f)

theorem mem_valuesAt {X W y : V} : y ∈ valuesAt κ X W ↔
    ∃ f, f ∈ X ∧ IsFn f (Vs κ) ∧ ∃ a, a ∈ W ∧ a ∈ Vs κ ∧ y = app f a := by
  rw [valuesAt, mem_bigU (by prove_def)]
  constructor
  · rintro ⟨f, hf, hy⟩
    rw [mem_sep] at hf
    rw [mem_repl] at hy
    obtain ⟨a, ha, hy⟩ := hy
    exact ⟨f, hf.1, hf.2, a, (mem_inter.1 ha).1, (mem_inter.1 ha).2, hy⟩
  · rintro ⟨f, hf, hf', a, ha, ha', rfl⟩
    refine ⟨f, ?_, ?_⟩
    · rw [mem_sep]; exact ⟨hf, hf'⟩
    · rw [mem_repl]; exact ⟨a, mem_inter.2 ⟨ha, ha'⟩, rfl⟩

/-- The values of the functions in `X` at the elements of `W` contain `X`. -/
theorem subset_valuesAt {l X W : V} (hl : IsLim l) (hκ : IsLim κ)
    (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X) (hW : IsElemSub W (Vs (succ κ))) :
    X ⊆ valuesAt κ X W := fun x hx => by
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl (.Vs hl hX (.id hl hX)) hκX
  obtain ⟨a, ha⟩ := nonempty_iff.1 (hW.inter_Vs hκ).2.1
  obtain ⟨f, hf, h1, h2⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
    app f a = x) (by prove_in) ⟨lam (Vs κ) fun _ => x, lam_mem_Vs hl (hX.1 _ hVX)
      (upair_mem_Vs hl (hX.1 x hx) (hX.1 x hx)) (by prove_def) fun a _ => by simp, isFn_lam _,
        fun a ha => app_lam ha⟩
  exact mem_valuesAt.2 ⟨f, hf, h1, a, (mem_inter.1 ha).1, (mem_inter.1 ha).2,
    (h2 a (mem_inter.1 ha).2).symm⟩

/-- **The theorem of Łoś** for the values of the functions of `X` at the elements of `W`: they form
an elementary submodel of `V_l`, if for each definable relation with a witness for `a ∈ V_κ` some
element of `X` contains a witness. By the criterion of Tarski and Vaught it is enough to find
witnesses, and a function in `X` chooses them for all arguments in `V_κ`. -/
theorem isElemSub_valuesAt {l X W : V} (hl : IsLim l) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X)
    (hb : ∀ P : V → V → Prop, (DP fun c : Fin 2 → V => P (c 0) (c 1)) →
      DefP (Vs l) X (fun p => P (pfst p) (psnd p)) → ∀ a, a ∈ Vs κ →
        (∃ x, x ∈ Vs l ∧ P a x) → ∃ B, B ∈ X ∧ ∃ x, x ∈ B ∧ P a x)
    (hW : IsElemSub W (Vs (succ κ))) : IsElemSub (valuesAt κ X W) (Vs l) := by
  have hWκ := hW.inter_Vs hκ
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl (.Vs hl hX (.id hl hX)) hκX
  have hκl : κ ∈ l := by
    have := (mem_Vs hl.1).1 (hX.1 κ hκX)
    rwa [rk_ord hκ.1] at this
  have hωl : omega ∈ l := hl.1.1 _ hκl _ hω
  have hωX := hX.Vs_omega_subset hl hωl
  have hXY := subset_valuesAt hl hκ hX hκX hW
  refine isElemSub_of_exists (fun y hy => ?_) ?_ fun c hc s hs x hx h => ?_
  · obtain ⟨f, hf, -, a, -, -, rfl⟩ := mem_valuesAt.1 hy
    exact app_mem_Vs hl (hX.1 f hf)
  · exact nonempty_iff.2 ⟨κ, hXY κ hκX⟩
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  -- the functions and the arguments that give the values of `s`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun i p => ∃ f, ∃ a, p = opair f a ∧ f ∈ X ∧
    IsFn f (Vs κ) ∧ a ∈ W ∩ Vs κ ∧ app s i = app f a) k fun i hi => by
      obtain ⟨f, hf, h1, a, ha, ha', h2⟩ := mem_valuesAt.1 (hs.app_mem hi)
      exact ⟨_, f, a, rfl, hf, h1, mem_inter.2 ⟨ha, ha'⟩, h2⟩
  let F : V := lam k fun i => pfst (app g i)
  let A : V := lam k fun i => psnd (app g i)
  have hg' : ∀ i, i ∈ k → app F i ∈ X ∧ app A i ∈ W ∩ Vs κ ∧
      app s i = app (app F i) (app A i) := fun i hi => by
    obtain ⟨f, a, h1, h2, -, h3, h4⟩ := hg i hi
    have h5 : app F i = f := by simp only [F]; rw [app_lam hi, h1, pfst_opair]
    have h6 : app A i = a := by simp only [A]; rw [app_lam hi, h1, psnd_opair]
    rw [h5, h6]; exact ⟨h2, h3, h4⟩
  have hFX : F ∈ X := hX.finSeq_mem hl hωl (mem_FinSeq.2 ⟨k, hk,
    (isFn_lam _).isFunc fun i hi => (hg' i hi).1⟩)
  have hAW : A ∈ W ∩ Vs κ := hWκ.finSeq_mem hκ hω (mem_FinSeq.2 ⟨k, hk,
    (isFn_lam _).isFunc fun i hi => (hg' i hi).2.1⟩)
  have hkX : k ∈ X := hωX k (ord_mem_Vs isLim_omega hk)
  -- the formula, as a relation between the argument and the value
  let P : V → V → Prop := fun a x => ∃ S, S ∈ Vs l ∧ ((IsFn S k ∧ ∀ i, i ∈ k →
    app S i = app (app F i) (app a i)) ∧ (IsFn (snoc S x) (succ k) ∧ snoc S x ∈ Sat (Vs l) c))
  have hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def
  have hP' : DefP (Vs l) X fun p => P (pfst p) (psnd p) :=
    DefP.ex hl hX (P := fun p S => (IsFn S k ∧ ∀ i, i ∈ k → app S i = app (app F i)
      (app (pfst p) i)) ∧ (IsFn (snoc S (psnd p)) (succ k) ∧ snoc S (psnd p) ∈ Sat (Vs l) c))
      (.and hl hX (by prove_in) ((defP_Sat hl hωl hX c hc (succ k) (succ_mem_omega hk)).comp
        hl hX (by prove_in)))
  have hsl : IsFunc s k (Vs l) := hs.isFn.isFunc fun i hi => by
    rw [(hg' i hi).2.2]; exact app_mem_Vs hl (hX.1 _ (hg' i hi).1)
  have hsV : s ∈ Vs l := (IsElemSub.refl (nonempty_iff.2 ⟨κ, hX.1 κ hκX⟩)).finSeq_mem hl hωl
    (mem_FinSeq.2 ⟨k, hk, hsl⟩)
  have hPs : ∀ x, x ∈ Vs l → (P A x ↔ snoc s x ∈ Sat (Vs l) c) := fun x hx => by
    constructor
    · rintro ⟨S, -, ⟨h1, h2⟩, -, h3⟩
      rwa [show S = s from h1.ext hs.isFn fun i hi => by rw [h2 i hi, (hg' i hi).2.2] ] at h3
    · exact fun h => ⟨s, hsV, ⟨hs.isFn, fun i hi => (hg' i hi).2.2⟩, (isFunc_snoc hsl hx).isFn, h⟩
  obtain ⟨B, hB, x₁, hx₁, h1⟩ := hb P hP hP' A (mem_inter.1 hAW).2 ⟨x, hx, (hPs x hx).2 h⟩
  -- a function in `X` that chooses witnesses in `B`
  obtain ⟨e, he, h2, h3⟩ := hX.exists_mem (P := fun e => IsFn e (Vs κ) ∧ ∀ a, a ∈ Vs κ →
    (app e a ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a (app e a)))) (.and hl hX (by prove_in)
      (DefP.ball hl hX (P := fun e a => app e a ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a (app e a)))
        (by prove_in) (.and hl hX (by prove_in) (.imp hl hX (DefP.bex hl hX
          (P := fun p x => P (psnd p) x) (by prove_in) (hP'.rel₂ hl hX (by prove_in)
            (by prove_in))) (hP'.rel₂ hl hX (by prove_in) (by prove_in)))))) (by
      obtain ⟨e, h2, h3⟩ := exists_fn (R := fun a y => y ∈ B ∧ ((∃ x, x ∈ B ∧ P a x) → P a y))
        (Vs κ) fun a _ => by
          by_cases h4 : ∃ x, x ∈ B ∧ P a x
          · obtain ⟨x, hx, h4⟩ := h4
            exact ⟨x, hx, fun _ => h4⟩
          · exact ⟨x₁, hx₁, fun h => (h4 h).elim⟩
      exact ⟨e, isTrans_mem_Vs hl (h2.isFunc fun a ha => (h3 a ha).1).1
        (prod_mem_Vs hl (hX.1 _ hVX) (hX.1 B hB)), h2, h3⟩)
  have h4 := h3 A (mem_inter.1 hAW).2
  exact ⟨app e A, mem_valuesAt.2 ⟨e, he, h2, A, (mem_inter.1 hAW).1, (mem_inter.1 hAW).2, rfl⟩,
    (hPs _ (isTrans_Vs hl.1 _ (hX.1 B hB) _ h4.1)).1 (h4.2 ⟨x₁, hx₁, h1⟩)⟩

theorem lst_isLim (hκ : IsOrd κ) : IsLim (lst fun l : V => IsLim l ∧ κ ∈ l) ∧
    κ ∈ lst fun l : V => IsLim l ∧ κ ∈ l := by
  obtain ⟨Λ, h1, h2, -⟩ := exists_add_omega hκ
  exact (lst_spec (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩).2.1

/-- An elementary submodel of `V_{κ+ω}` that contains `κ` contains ordinals cofinal in `κ + ω`. -/
theorem IsElemSub.exists_ord_lst {X β : V} (hκ : IsOrd κ)
    (hX : IsElemSub X (Vs (lst fun l : V => IsLim l ∧ κ ∈ l))) (hκX : κ ∈ X)
    (hβ : β ∈ lst fun l : V => IsLim l ∧ κ ∈ l) : ∃ γ, γ ∈ X ∧ IsOrd γ ∧ β ∈ γ := by
  obtain ⟨hl, hκl⟩ := lst_isLim hκ
  obtain ⟨Λ, h1, h2, h3⟩ := exists_add_omega hκ
  have h4 := lst_subset (P := fun l => IsLim l ∧ κ ∈ l) h1.1 ⟨h1, h2⟩
  obtain ⟨k, hk, h5, -⟩ := h3 β (h4 β hβ)
  have h6 : ∀ k, k ∈ (omega : V) → addN κ k ∈ X ∧ IsOrd (addN κ k) := fun k hk =>
    omega_induction (P := fun k => addN κ k ∈ X ∧ IsOrd (addN κ k)) (by unfold addN; prove_def)
      (by rw [addN_zero]; exact ⟨hκX, hκ⟩)
      (fun k _ ih => by
        rw [addN_succ]
        exact ⟨hX.app_mem_of_defF hl (.succ hl hX (.id hl hX)) ih.1, ih.2.succ⟩) hk
  obtain ⟨h7, h8⟩ := h6 _ (succ_mem_omega hk)
  refine ⟨_, h7, h8, ?_⟩
  rw [addN_succ] at h8 ⊢
  exact mem_succ.2 (((hl.1.mem hβ).mem_or_subset (h6 k hk).2).imp id fun h =>
    Subset.antisymm h5 h)

/-- **Proof of Lemma 3.5** (`lem:3.5-proof`). For `X ≺ V_λ`, where `λ > κ` is regular or the least
limit ordinal above `κ`, with `κ ∈ X`, and a set `W ≺ V_{κ+1}` that extends `X ∩ V_{κ+1}` as in the
definition of `sp(D)`, the set of the values `f(a)`, for `f ∈ X` with domain `V_κ` and `a ∈ W ∩
V_κ`, extends `X` in the same way. A function `f : V_κ → V_κ` in `X` is an element of `X ∩ V_{κ+1} ⊆
W`, so that the new set has the same trace on `V_κ` as `W`.

For other limit ordinals `λ` the claim can fail. Let `κ` be measurable, `λ = κ + κ` and `D =
{P({∅})}`. For a countable `X ≺ V_λ` with `κ, D ∈ X` there is a set `W` as above such that `W ∩ κ`
has an element `η` above all ordinals of `X ∩ κ`. The set of the values contains `κ` and `η`, and
not `κ + η`, which is definable from them in `V_λ`. -/
theorem lemma3_5_values (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) {l X W : V}
    (hl : IsReg l ∨ l = lst fun l => IsLim l ∧ κ ∈ l) (hκl : κ ∈ l) (hX : IsElemSub X (Vs l))
    (hκX : κ ∈ X) (hW : CapturesBy κ (Vs (succ κ)) D (X ∩ Vs (succ κ)) W) :
    CapturesBy κ (Vs l) D X (valuesAt κ X W) := by
  obtain ⟨hW1, hW2, ⟨hW3, hW4⟩, d, hd, hdW, hd'⟩ := hW
  have hκL := hκ.isLim
  have hl' : IsLim l := by
    rcases hl with hl | rfl
    · exact hl.1
    · exact (lst_isLim hκ.1.1).1
  have hVX : Vs κ ∈ X := hX.app_mem_of_defF hl' (.Vs hl' hX (.id hl' hX)) hκX
  have hXY := subset_valuesAt hl' hκL hX hκX hW1
  have hsub : Vs κ ⊆ Vs (succ κ) := Vs_mono hκ.1.1 hκ.1.1.succ fun z hz => mem_succ.2 (.inl hz)
  have hY : IsElemSub (valuesAt κ X W) (Vs l) := by
    refine isElemSub_valuesAt hl' hκL hκ.2.1 hX hκX (fun P hP hP' a ha hx => ?_) hW1
    rcases hl with hl | rfl
    · have hP₂ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
        fun hf hg => DP.comp₂ hP hf hg
      -- the least levels that contain witnesses are bounded
      obtain ⟨β, hβ, h1⟩ := exists_bound_of_sizeLt_cof hl' (a := Vs κ)
        (F := fun a => lst fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧ P a x)
        (by rw [hl.cof_eq]; exact ⟨κ, hκl, hκ.2.2⟩) (fun a _ => by
          by_cases h2 : ∃ x, x ∈ Vs l ∧ P a x
          · obtain ⟨x, hx, h2⟩ := h2
            have h3 := (isOrd_rk x).succ
            exact (isOrd_lst _).mem_of_subset_of_mem hl'.1
              (lst_subset h3 ⟨x, mem_Vs_succ_rk x, hx, h2⟩) (hl'.2.2 _ (rk_mem_lim hl' hx))
          · rw [show (lst fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧ P a x) = ∅ from
              (lst_eq_iff.2 (.inr ⟨fun β hβ => h2 ?_, rfl⟩)).symm]
            · exact empty_mem_lim hl'
            · obtain ⟨-, ⟨x, -, hx⟩, -⟩ := hβ; exact ⟨x, hx⟩)
      obtain ⟨B, hB, h2⟩ := hX.exists_mem (P := fun B => ∀ a, a ∈ Vs κ →
        (∃ x, x ∈ Vs l ∧ P a x) → ∃ x, x ∈ B ∧ P a x) (DefP.ball hl' hX
          (P := fun B a => (∃ x, x ∈ Vs l ∧ P a x) → ∃ x, x ∈ B ∧ P a x) (by prove_in)
            (.imp hl' hX (DefP.ex hl' hX (P := fun p x => P (psnd p) x)
              (hP'.rel₂ hl' hX (by prove_in) (by prove_in))) (DefP.bex hl' hX
                (P := fun p x => P (psnd p) x) (by prove_in)
                  (hP'.rel₂ hl' hX (by prove_in) (by prove_in))))) ⟨Vs β, Vs_mem_Vs hl' hβ,
          fun a ha hx => by
            obtain ⟨x, hx, h2⟩ := hx
            obtain ⟨h3, ⟨y, hy, -, h4⟩, -⟩ := lst_spec (P := fun β => ∃ x, x ∈ Vs β ∧ x ∈ Vs l ∧
              P a x) (isOrd_rk x).succ ⟨x, mem_Vs_succ_rk x, hx, h2⟩
            exact ⟨y, Vs_mono h3 (hl'.1.mem hβ) ((hl'.1.mem hβ).1 _ (h1 a ha)) y hy, h4⟩⟩
      exact ⟨B, hB, h2 a ha hx⟩
    · obtain ⟨x, hx, h1⟩ := hx
      obtain ⟨γ, hγ, h2, h3⟩ := hX.exists_ord_lst hκ.1.1 hκX (rk_mem_lim hl' hx)
      exact ⟨Vs γ, hX.app_mem_of_defF hl' (.Vs hl' hX (.id hl' hX)) hγ, x, (mem_Vs h2).2 h3, h1⟩
  have htr : valuesAt κ X W ∩ Vs κ = W ∩ Vs κ := by
    refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
      obtain ⟨f, hf, h1, a, ha, haκ, rfl⟩ := mem_valuesAt.1 hy
      -- the function `f`, with the values outside `V_κ` replaced by the empty set
      have h0 : ∅ ∈ Vs κ := ord_mem_Vs hκL (empty_mem_lim hκL)
      obtain ⟨f', hf', h2, h3⟩ := hX.exists_mem (P := fun f' => IsFunc f' (Vs κ) (Vs κ) ∧
        ∀ a, a ∈ Vs κ → app f a ∈ Vs κ → app f' a = app f a) (by prove_in) (by
          obtain ⟨f', h2, h3⟩ := exists_fn (R := fun a y => y ∈ Vs κ ∧
            (app f a ∈ Vs κ → y = app f a)) (Vs κ) fun a _ => by
              by_cases h : app f a ∈ Vs κ
              · exact ⟨_, h, fun _ => rfl⟩
              · exact ⟨∅, h0, fun h' => (h h').elim⟩
          have h4 := h2.isFunc fun a ha => (h3 a ha).1
          exact ⟨f', isTrans_mem_Vs hl' h4.1 (prod_mem_Vs hl' (hX.1 _ hVX) (hX.1 _ hVX)), h4,
            fun a ha => (h3 a ha).2⟩)
      have h4 : f' ∈ W := hW2 _ (mem_inter.2 ⟨hf', by
        rw [Vs_succ hκ.1.1, mem_power]
        intro p hp
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h2.1 p hp)
        exact opair_mem_Vs hκL ha hb⟩)
      have hT := isTrans_Vs hκ.1.1.succ
      obtain ⟨z, hz, p, -, hp, h5⟩ := hW1.exists_tup (n := 2) (A := fun _ => True)
        (Q := fun v z => ∃ p, p ∈ Vs (succ κ) ∧ (p = opair (v 0) z ∧ p ∈ v 1))
        (TupOn.ex (Q := fun w p => p = opair (w 0) (w 2) ∧ p ∈ w 1)
          (.and (.opair hT (3 : Fin 4) 0 2) (.mem 3 1))) (v := ![a, f'])
          (fun i => by fin_cases i <;> assumption) (fun _ => trivial)
          ⟨app f' a, hsub _ (h2.app_mem haκ), opair a (app f' a),
            hT _ (hW1.1 f' h4) _ (h2.opair_app_mem haκ), rfl, h2.opair_app_mem haκ⟩
      subst hp
      have h6 : z = app f a := by
        rw [← h3 a haκ hyκ]; exact (h2.opair_mem_iff haκ).1 h5
      exact mem_inter.2 ⟨h6 ▸ hz, hyκ⟩
    · obtain ⟨hy, hyκ⟩ := mem_inter.1 hy
      obtain ⟨f, hf, h1, h2⟩ := hX.exists_mem (P := fun f => IsFn f (Vs κ) ∧ ∀ a, a ∈ Vs κ →
        app f a = a) (by prove_in) ⟨lam (Vs κ) fun a => a, lam_mem_Vs hl' (hX.1 _ hVX)
          (hX.1 _ hVX) (by prove_def) fun a h => h, isFn_lam _, fun a ha => app_lam ha⟩
      exact mem_inter.2 ⟨mem_valuesAt.2 ⟨f, hf, h1, y, hy, hyκ, (h2 y hyκ).symm⟩, hyκ⟩
  have hdκ := (mem_tow.1 (hD d hd)).1
  have hXκ : X ∩ Vs (succ κ) ∩ Vs κ = X ∩ Vs κ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  rw [hXκ, ← htr] at hW3
  rw [hXκ, ← htr] at hW4
  refine ⟨hY, hXY, ⟨hW3, hW4⟩, d, hd, ?_, ?_⟩
  · have := mem_inter.2 ⟨hdW, hdκ⟩
    rw [← htr] at this
    exact (mem_inter.1 this).1
  · have h1 : ∀ Z, Z ∩ sUnion d = Z ∩ Vs κ ∩ sUnion d := fun Z => ext fun z => by
      simp only [mem_inter]
      refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      obtain ⟨u, hu, hz⟩ := mem_sUnion.1 h.2
      have hT := isTrans_Vs hκ.1.1
      exact hT _ (hT _ hdκ u hu) z hz
    rwa [h1, htr, ← h1]

/-- A set `X ≺ V_l` of size less than `κ` with `κ, D ∈ X`, for a limit ordinal `l > κ`, has its
trace on `V_{κ+1}` in `sp(D)` if `D` is semi-proper. -/
theorem IsSemiProper.inter_mem_sp (hs : IsSemiProper κ D) (hκ : IsBethFixed κ) {l X : V}
    (hl : IsLim l) (hX : IsElemSub X (Vs l)) (hκX : κ ∈ X) (hDX : D ∈ X) (hXκ : SizeLt X κ) :
    X ∩ Vs (succ κ) ∈ sp κ D := by
  have hκl : κ ∈ l := by
    have := (mem_Vs hl.1).1 (hX.1 κ hκX)
    rwa [rk_ord hκ.1.1] at this
  have hω : omega ∈ l := hl.1.1 _ hκl _ hκ.2.1
  have hVX : Vs (succ κ) ∈ X := by
    have h : DefF (Vs l) X fun z => Vs (succ z) := by prove_in
    exact hX.app_mem_of_defF hl h hκX
  obtain ⟨c, ⟨f, hf, hc⟩, hcD⟩ := hs
  have hFX : FinSeq (Vs (succ κ)) ∈ X :=
    hX.app_mem_of_defF hl (.FinSeq hl hX hω (.id hl hX)) hVX
  obtain ⟨f', hf', h1, h2⟩ := hX.exists_mem (P := fun f => IsFunc f (FinSeq (Vs (succ κ)))
    (Vs (succ κ)) ∧ ∀ A, A ∈ Pk κ (Vs (succ κ)) → ClosedSeq f A → A ∈ sp κ D) (by prove_in)
      ⟨f, isTrans_mem_Vs hl hf.1 (prod_mem_Vs hl (hX.1 _ hFX) (hX.1 _ hVX)), hf, fun A hA h =>
        hcD A ((hc A).2 ⟨hA, h⟩)⟩
  obtain ⟨γ, hγ, hXγ⟩ := hXκ
  refine h2 _ (mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2, γ, hγ, (leC_of_subset fun z hz =>
    (mem_inter.1 hz).1).trans hXγ⟩) fun s hs => mem_inter.2 ⟨?_, h1.app_mem
      (FinSeq_subset (fun z hz => (mem_inter.1 hz).2) s hs)⟩
  have h3 := hX.finSeq_mem hl hω (FinSeq_subset (fun z hz => (mem_inter.1 hz).1) s hs)
  have h : DefF (Vs l) X fun z => app f' z := by prove_in
  exact hX.app_mem_of_defF hl h h3

/-- **Lemma 3.5**, from left to right, also for the least limit ordinal above `κ`. -/
theorem IsSemiProper.extendsIn (hs : IsSemiProper κ D) (hκ : IsBethFixed κ)
    (hD : D ⊆ tow none κ) {l : V} (hl : IsReg l ∨ l = lst fun l => IsLim l ∧ κ ∈ l)
    (hκl : κ ∈ l) : ExtendsIn κ D l := fun X hX hXκ hκX hDX => by
  have hl' : IsLim l := by
    rcases hl with hl | rfl
    · exact hl.1
    · exact (lst_isLim hκ.1.1).1
  obtain ⟨-, -, -, W, hW⟩ := mem_sp.1 (hs.inter_mem_sp hκ hl' hX hκX hDX hXκ)
  exact ⟨_, lemma3_5_values hκ hD hl hκl hX hκX hW⟩

/-- **Lemma 3.5**, from right to left, for one limit ordinal `l > κ`. A function on `V_{κ+1}` has
only closed sets that are the traces of elementary submodels of `V_l` that contain `κ` and `D`. -/
theorem ExtendsIn.isSemiProper {l : V} (h : ExtendsIn κ D l) (hκ : IsBethFixed κ)
    (hD : D ⊆ tow none κ) (hl : IsLim l) (hκl : κ ∈ l) : IsSemiProper κ D := by
  have hω : omega ∈ l := hl.1.1 _ hκl _ hκ.2.1
  have hκL := hκ.isLim
  have hκV : κ ∈ Vs l := ord_mem_Vs hl hκl
  have hV1 : Vs (succ κ) ∈ Vs l := Vs_mem_Vs hl (hl.2.2 _ hκl)
  have hV : Vs (succ κ) ⊆ Vs l := isTrans_Vs hl.1 _ hV1
  have hDV : D ∈ Vs (succ κ) := by
    rw [Vs_succ hκ.1.1, mem_power]; exact fun d hd => (mem_tow.1 (hD d hd)).1
  have h0 : Vs (succ κ) ≠ ∅ := nonempty_iff.2 ⟨D, hDV⟩
  obtain ⟨f₁, hf₁, h1⟩ := remark1_2_mem (M := Vs l) (nonempty_iff.2 ⟨κ, hκV⟩)
  obtain ⟨f₂, hf₂, h2⟩ := exists_closedSeq_const hκV
  obtain ⟨f₃, hf₃, h3⟩ := exists_closedSeq_const (hV D hDV)
  obtain ⟨f₄, hf₄, h4⟩ := exists_closedSeq_and hf₂ hf₃
  obtain ⟨f, hf, h5⟩ := exists_closedSeq_and hf₁ hf₄
  obtain ⟨g, hg, h6⟩ := exists_closedSeq_lift h0 hV hf
  refine ⟨_, isClubIn_clubOf hg, fun A hA => ?_⟩
  obtain ⟨hA, hAg⟩ := mem_clubOf.1 hA
  obtain ⟨hAV, γ, hγ, hAγ⟩ := mem_Pk.1 hA
  obtain ⟨B, hBV, hBf, hAB, hBA, hBs⟩ := h6 A hAV hAg
  obtain ⟨h7, h8⟩ := h5 B hBV hBf
  obtain ⟨h9, h10⟩ := h4 B hBV h8
  have hB := h1 B hBV h7
  have hκB := h2 B h9
  have hDB := h3 B h10
  have hBκ : SizeLt B κ := by
    have hγO := hκ.1.1.mem hγ
    rcases hγO.mem_or_subset isOrd_omega with h | h
    · exact ⟨omega, hκ.2.1, hBs _ isOrd_omega (Subset.refl _)
        (hAγ.trans (leC_of_subset (isOrd_omega.1 _ h)))⟩
    · exact ⟨γ, hγ, hBs γ hγO h hAγ⟩
  obtain ⟨Y, hY, hBY, hYκ, d, hd, hdY, hd'⟩ := h B hB hBκ hκB hDB
  have hVB : ∀ {Z : V}, IsElemSub Z (Vs l) → κ ∈ Z → IsElemSub (Z ∩ Vs (succ κ)) (Vs (succ κ)) :=
    fun {Z} hZ hκZ => by
      have h : DefF (Vs l) Z fun z => Vs (succ z) := by prove_in
      exact hZ.inter hl hω (hZ.app_mem_of_defF hl h hκZ) h0
  have h11 := hVB hB hκB
  rw [hBA] at h11
  have hsub : Vs κ ⊆ Vs (succ κ) := Vs_mono hκ.1.1 hκ.1.1.succ fun z hz => mem_succ.2 (.inl hz)
  have h12 : ∀ Z, Z ∩ Vs (succ κ) ∩ Vs κ = Z ∩ Vs κ := fun Z => ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z h.2⟩, h.2⟩⟩
  have hdκ := (mem_tow.1 (hD d hd)).1
  refine mem_sp.2 ⟨⟨hAV, γ, hγ, hAγ⟩, h11, ?_, Y ∩ Vs (succ κ), hVB hY (hBY κ hκB), ?_, ?_,
    d, hd, mem_inter.2 ⟨hdY, hsub d hdκ⟩, ?_⟩
  · rw [← hBA]; exact mem_inter.2 ⟨hDB, hDV⟩
  · exact fun z hz => mem_inter.2 ⟨hBY z (hAB z hz), hAV z hz⟩
  · rw [h12, ← hBA, h12]; exact hYκ
  · rwa [show Y ∩ Vs (succ κ) ∩ sUnion d = Y ∩ sUnion d from ext fun z => by
      simp only [mem_inter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub z ?_⟩, h.2⟩⟩
      obtain ⟨u, hu, hz⟩ := mem_sUnion.1 h.2
      have hT := isTrans_Vs hκ.1.1
      exact hT _ (hT _ hdκ u hu) z hz]

/-- **Lemma 3.5** (`lem:3.5`). Let `κ` be a `ℶ`-fixed point and `D ⊆ ℙ_{<κ}`. Then `D` is
semi-proper if and only if, for every regular cardinal `λ > κ`, each `X ≺ V_λ` with `κ, D ∈ X` and
`|X| < κ` has an extension `Y ≺ V_λ` such that `Y ∩ V_κ` end-extends `X ∩ V_κ` and `Y ∩ ⋃ d ∈ d` for
some `d ∈ Y ∩ D`. -/
theorem lemma3_5 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ∀ l, IsReg l → κ ∈ l → ExtendsIn κ D l := by
  refine ⟨fun h l hl hκl => h.extendsIn hκ hD (.inl hl) hκl, fun h => ?_⟩
  have h1 : omega ≼ᶜ κ := leC_of_subset (hκ.1.1.1 _ hκ.2.1)
  have h2 := mem_csucc_self hκ.1.1
  exact (h _ (isReg_csucc h1) h2).isSemiProper hκ hD (isLim_csucc h1) h2

/-- **Exercise 3.6** (`ex:3.6`). Lemma 3.5 also holds for `λ = κ + ω`, the least limit ordinal above
`κ`. -/
theorem exercise3_6 (hκ : IsBethFixed κ) (hD : D ⊆ tow none κ) :
    IsSemiProper κ D ↔ ExtendsIn κ D (lst fun l => IsLim l ∧ κ ∈ l) :=
  have ⟨h1, h2⟩ := lst_isLim hκ.1.1
  ⟨fun h => h.extendsIn hκ hD (.inr rfl) h2, fun h => h.isSemiProper hκ hD h1 h2⟩

/-- The set `D` of Exercise 3.7: the conditions `a` such that `X ∩ C` is cofinal in `X ∩ Ord` for
every `X ∈ a`. -/
noncomputable def cofSet (o : Option V) (α C : V) : V :=
  sep (tow o α) fun a => ∀ X, X ∈ a → ∀ β, β ∈ X → IsOrd β → ∃ γ, γ ∈ X ∧ γ ∈ C ∧ β ⊆ γ

/-- **Exercise 3.7** (`ex:3.7-predense`). Let `C` be a club in the limit ordinal `α` of uncountable
cofinality. The set of the conditions `a` of `ℙ_{<α}`, or of `ℚ^κ_{<α}`, such that `X ∩ C` is
cofinal in `X ∩ Ord` for every `X ∈ a`, is predense. -/
theorem exercise3_7_predense (h : Suits o α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α) :
    Predense (tow o α) (cofSet o α C) := by
  sorry

/-- **Exercise 3.7** (`ex:3.7-false`). The second claim of the exercise, that `κ ∈ C` whenever `D ∩
ℙ_{<κ}` is semi-proper, is false for the set `D` of the paper: `D ∩ ℙ_{<κ}` is semi-proper for every
`ℶ`-fixed point `κ < α` and every club `C`. It contains the condition `{{x}}`, where `x = {1}` is
not an ordinal. -/
theorem exercise3_7_false (h : Suits none α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α)
    (hκ : IsBethFixed κ) (hκα : κ ∈ α) : IsSemiProper κ (cofSet none α C ∩ Vs κ) := by
  sorry

/-- **Exercise 3.7** (`ex:3.7`), corrected: for a club `C` in the limit ordinal `α` of uncountable
cofinality, some predense `D ⊆ ℙ_{<α}` has the property that `κ ∈ C` for every `ℶ`-fixed point `κ <
α` such that `D ∩ ℙ_{<κ}` is semi-proper. -/
theorem exercise3_7 (h : Suits none α) (hc : omega ∈ cof α) {C : V} (hC : IsClubOrd C α) :
    ∃ D, Predense (tow none α) D ∧
      ∀ κ, IsBethFixed κ → κ ∈ α → IsSemiProper κ (D ∩ Vs κ) → κ ∈ C := by
  sorry

/-- **Exercise 3.7** (`ex:3.7-size`), corrected, for the size-`l` tower: this holds if some
antichain below `[l]^l` is not contained in `V_β` for any `β < α`. -/
theorem exercise3_7_size {l : V} (h : Suits (some l) α) (hl : l ∈ α) (hc : omega ∈ cof α) {C : V}
    (hC : IsClubOrd C α) (hA : ∃ A, IsAnti (tow (some l) α) A ∧ (∀ a, a ∈ A → Pr a (pkEq l l)) ∧
      ∀ β, β ∈ α → ¬ A ⊆ Vs β) :
    ∃ D, Predense (tow (some l) α) D ∧ ∀ κ, IsBethFixed κ → l ∈ κ → κ ∈ α →
      IsSemiProperFor (some l) κ (D ∩ Vs κ) → κ ∈ C := by
  sorry

end Larson2012
