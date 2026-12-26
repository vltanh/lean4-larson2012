module

public import SetModel.UniversallyBaire.CountableSystem

/-!
# Countable systems from the names of the countable tower

Let `δ` be a Woodin cardinal and let `A` be a set of reals. The theorem
`exists_countable_system_of_witBP` is the theorem `exists_countable_system` of SetModel under a
weaker hypothesis: the preimages of `A` are required to have the property of Baire only in the
spaces of the filters on the countable tower that give a real of a given name, and not in all
topological spaces. The argument is the same one: it uses the property of Baire only for these
names.

The tree `T` on `ω × δ` searches for a real `x`, a function `h` on a condition of the countable
tower whose values are reals, and a descending sequence of conditions that decides `h` to be `x` and
avoids the nowhere dense sets given by the property of Baire. If no countable set `s ⊆ S` were
enough for the conclusion, then a counterexample `x_s` for `s = X ∩ S` would give such a function
`h(X)`. By the capturing theorem a condition `q₀` consists of sets `X` that find in themselves a
branch of `T` for the real `h(X)`.

This is a step of the proof of a theorem of W. H. Woodin (`isWHomSuslinLt_of_complProj`), whose
module names the sources.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-- **A countable system for a set of reals whose preimages for the names of the countable tower
have the property of Baire.** -/
theorem exists_countable_system_of_witBP {A : V} (hδ : HasStrongEmb δ) (hAR : A ⊆ Rl V)
    (hA : ∀ τ, τ ∈ nms (condQ δ) (towerRel (condQ δ)) →
      ∃ U N, WitBP (condQ δ) (towerRel (condQ δ)) τ A U N) :
    ∃ T, IsTreeOn T δ ∧ proj T δ ⊆ A ∧ ∀ (S : V) (Good : V → V → Prop),
    (DP fun c : Fin 2 → V => Good (c 0) (c 1)) → S ∈ Vs δ →
    (∀ l,
    l ∈ δ → ∃ E, ∀ x g, IsFunc x omega omega → IsFunc g omega l →
    (∀ n, n ∈ (omega : V) → opair (rst x n) (rst g n) ∈ T) →
    (∀ n, n ∈ (omega : V) → app E (rst g n) ∈ S) ∧ Good x (lam omega fun n => app E (rst g n))) →
    ∃ s, s ⊆ S ∧ s ≼ᶜ omega ∧ ∀ x, x ∈ A → ∃ h, IsFunc h omega s ∧ Good x h := by
  have hl : IsLim δ := hδ.1.1.1
  have hδO := hl.1
  let P : V := condQ δ
  let R : V := towerRel (condQ δ)
  have hP : IsPoset P R := (towerQ δ hl).isPoset
  obtain ⟨Φ, hΦ⟩ := exists_isWit hA
  obtain ⟨ι, hι, hιi⟩ := hδ.1.Vs_leC
  let dc : V → V := fun ξ => sUnion (sep (Vs δ) fun z => app ι z = ξ)
  have hdc : ∀ z, z ∈ Vs δ → dc (app ι z) = z := fun z hz => ext fun w => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨z', hz', hw⟩
      obtain ⟨h1, h2⟩ := (mem_sep).1 hz'
      rwa [← hιi z' z h1 hz h2]
    · exact fun hw => ⟨z, (mem_sep).2 ⟨hz, rfl⟩, hw⟩
  let pr : V → V := fun ξ => opair (fnName P (pfst (dc ξ))) (psnd (dc ξ))
  have hprn : ∀ ξ, pfst (pr ξ) ∈ nms P R := fun ξ => by
    rw [pfst_opair]; exact mem_nms.2 (coh_fnName _)
  let T : V := mkTree δ (fun k m ξ => Loc P R Φ True k m (pr ξ)) fun ξ ξ' => Stp P R (pr ξ) (pr ξ')
  have hT1 : DP fun c : Fin 3 → V => Loc P R Φ True (c 0) (c 1) (pr (c 2)) := by prove_def
  have hT2 : DP fun c : Fin 2 → V => Stp P R (pr (c 0)) (pr (c 1)) := by prove_def
  refine ⟨T, isTreeOn_mkTree hT1 hT2, fun x hx => ?_, fun S Good hG hS hE => ?_⟩
  · obtain ⟨y, -, h1, h2⟩ := exists_of_mem_proj_mkTree hT1 hT2 hx
    have hy : ∀ k, k ∈ (omega : V) → app (lam omega fun k => pr (app y k)) k = pr (app y k) :=
      fun k hk => app_lam hk
    exact (mem_iff_of_loc hP hΦ (b := True) (y := lam omega fun k => pr (app y k)) (mem_proj.1 hx).1
      (fun k hk => by rw [hy k hk]; exact hprn _) (fun k hk => by rw [hy k hk]; exact h1 k hk)
      fun k hk => by rw [hy k hk, hy _ (succ_mem_omega hk)]; exact h2 k hk).2 trivial
  have hG' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Good (f c) (g c) :=
    fun hf hg => DP.comp₂ hG hf hg
  by_contra hcon
  -- a counterexample for each countable subset of `S`
  obtain ⟨hpP, hpU⟩ := countable_subsets_mem_condQ hl hS
  let p : V := sep (power S) fun x => x ≼ᶜ omega
  have hp : ∀ x, x ∈ p ↔ x ⊆ S ∧ x ≼ᶜ omega := fun x => by rw [mem_sep, mem_power]
  obtain ⟨h, hh, hhK⟩ := exists_fn (R := fun s x => x ∈ A ∧ ∀ h, IsFunc h omega s → ¬ Good x h)
      p fun s hs => by
    by_contra h1
    refine hcon ⟨s, ((hp s).1 hs).1, ((hp s).1 hs).2, fun x hx => ?_⟩
    by_contra h2
    exact h1 ⟨x, hx, fun h h3 h4 => h2 ⟨h, h3, h4⟩⟩
  have hhd : dom h = p := hh.dom_eq
  have hRl : ∀ {x}, x ∈ A → IsFunc x omega omega := fun hx => mem_Rl.1 (hAR _ hx)
  -- the property of Baire for the name given by the counterexamples
  let τ : V := fnName P h
  have hτ : τ ∈ nms P R := mem_nms.2 (coh_fnName h)
  obtain ⟨hU, hN, -⟩ := hΦ τ hτ
  obtain ⟨q₁, hq₁p, hdec⟩ := exists_decide hP hU (hpP : p ∈ P)
  obtain ⟨b, hb⟩ : ∃ b : Prop, ∀ g, g ∈ spc P R τ → q₁ ∈ g → (g ∈ pfst (app Φ τ) ↔ b) := by
    rcases hdec with h1 | h1
    · exact ⟨True, fun g hg hq => iff_true_intro (h1 g hg hq)⟩
    · exact ⟨False, fun g hg hq => iff_false_intro (h1 g hg hq)⟩
  have hup : ∀ {g q q'}, g ∈ spc P R τ → q ∈ g → Le P R q q' → q' ∈ g :=
    fun hg hq h => (mem_spc.1 hg).1.2.2.1 _ _ hq h
  let D : V → V → Prop := fun k q => (∃ m, Dec P R τ k m q) ∧ Avoid P R τ (app (psnd (app Φ τ)) k) q
  have hD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => by prove_def
  have hdense : ∀ k, k ∈ (omega : V) → ∀ a, Le P R a q₁ → ∃ d, Le P R d a ∧ D k d :=
      fun k hk a ha => by
    have hap := (le_towerRel.1 (hP.trans ha hq₁p)).2.2
    have hval : ∀ x, x ∈ a → app (app h (x ∩ sUnion p)) k ∈ (omega : V) :=
      fun x hx => (hRl (hhK _ (hap.2 x hx)).1).app_mem hk
    obtain ⟨m, d, hd, hda, hdU, hdm⟩ :=
      exists_condQ_const hl ha.1 (R := fun m x => app (app h (x ∩ sUnion p)) k = m)
        (by prove_def) fun x hx => ⟨_, .inr (.inl (hval x hx)), rfl⟩
    have hda' : Le P R d a := le_towerRel.2 ⟨hd, ha.1, .of_subset hda hdU⟩
    have hm : m ∈ (omega : V) := by
      obtain ⟨x, hx⟩ := (mem_condQ.1 hd).2.1.nonempty
      rw [← hdm x hx]; exact hval x (hda x hx)
    obtain ⟨r, hr, hr'⟩ := hN k hk _ hd
    refine ⟨r, hP.trans hr hda', ⟨m, d, hr, opair_mem_fnName.2 ⟨⟨hd, hk, hm⟩, ?_, ?_⟩⟩, hr'⟩
    · rw [hhd]; exact (Pr.of_subset hda hdU).trans hap
    · rw [hhd]; exact hdm
  let W : V := lam omega fun k =>
    sep P fun q => (Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁
  have hW : ∀ {k}, k ∈ (omega : V) →
      ∀ q, q ∈ app W k ↔ q ∈ P ∧ ((Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁) :=
      fun {k} hk q => by
    rw [show app W k = sep P fun q => (Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁
      from app_lam hk, mem_sep]
  obtain ⟨q₀, κ, hq₀, hq₀₁, hκδ, hκ, -, hq₀U, hcap⟩ :=
      hδ.exists_capturing (A := W) (p := q₁) (fun k hk => by
    refine ⟨fun q hq => ((hW hk q).1 hq).1, fun a ha => ?_⟩
    by_cases h1 : ∃ d, Le P R d a ∧ Le P R d q₁
    · obtain ⟨d, hd, hd₁⟩ := h1
      obtain ⟨d', hd', h2⟩ := hdense k hk d hd₁
      exact ⟨d', (hW hk d').2 ⟨hd'.1, .inl ⟨hP.trans hd' hd₁, h2⟩⟩, d', hd'.1,
        (le_towerRel.1 (hP.trans hd' hd)).2.2, .refl _⟩
    · exact ⟨a, (hW hk a).2 ⟨ha, .inr h1⟩, a, ha, .refl a, .refl a⟩) hq₁p.1
  have hq₀₁' : Le P R q₀ q₁ := le_towerRel.2 ⟨hq₀, hq₁p.1, hq₀₁⟩
  have hq₀p := (le_towerRel.1 (hP.trans hq₀₁' hq₁p)).2.2
  obtain ⟨hq₀V, hq₀s, hq₀ω⟩ := mem_condQ.1 hq₀
  obtain ⟨q₂, hq₂s, hq₂U, hq₂, hq₂c⟩ := exists_sep_capZ hq₀s hq₀ω
  -- the codes of the conditions below `q₀` are bounded
  have hRlV : (Rl V : V) ∈ Vs δ := by
    have hω : (omega : V) ∈ Vs δ := ord_mem_Vs hl hδ.1.2.1
    exact isTrans_mem_Vs hl (fun f hf => mem_power.2 (mem_Rl.1 hf).1)
      (power_mem_Vs hl (prod_mem_Vs hl hω hω))
  have hhV : h ∈ Vs δ :=
    isTrans_mem_Vs hl (hh.isFunc fun s hs => hAR _ (hhK s hs).1).1
      (prod_mem_Vs hl (mem_condQ.1 hpP).1 hRlV)
  have hcd : ∀ q, q ⊆ q₀ → opair h q ∈ Vs δ :=
    fun q hq => opair_mem_Vs hl hhV (isTrans_mem_Vs hl hq hq₀V)
  obtain ⟨l, hlδ, hl'⟩ := hδ.1.smallCard.bounded (hδ.1.sizeLt_of_mem (power_mem_Vs hl hq₀V))
    (F := fun q => app ι (opair h q)) (by prove_def) fun q hq => hι.app_mem (hcd q (mem_power.1 hq))
  obtain ⟨E, hE⟩ := hE l hlδ
  -- a closed set
  let Z : V := lam (fins (sUnion q₀)) fun v => app ι (opair h (capZ q₀ v))
  obtain ⟨Y, -, hYX, hωY, hPY, happ, hpair, hcomp, hfin⟩ :=
    hq₂s.exists_closed (fun x hx => hq₀ω x (hq₂ x hx)) δ (opair Z E)
  have hZY : Z ∈ Y := by simpa using (hcomp _ hPY).1
  have hEY : E ∈ Y := by simpa using (hcomp _ hPY).2
  rw [hq₂U] at hYX
  generalize hXe : Y ∩ sUnion q₀ = X at hYX
  have hXY : X ⊆ Y := fun z hz => (mem_inter.1 (hXe ▸ hz)).1
  have hXU : X ⊆ sUnion q₀ := fun z hz => (mem_inter.1 (hXe ▸ hz)).2
  have hXq := hq₂ X hYX
  obtain ⟨β, -, hβ⟩ := exists_fn (R := fun k b => b ∈ app W k ∧ b ∈ X ∧ X ∩ sUnion b ∈ b) omega
    (hcap X hXq)
  let v : V → V := fun k => repl (succ k) (app β)
  have hv : ∀ k b, b ∈ v k ↔ ∃ i, i ∈ succ k ∧ b = app β i := fun k b => mem_repl
  have hsω : ∀ {k i : V}, k ∈ (omega : V) → i ∈ succ k → i ∈ (omega : V) :=
    fun hk hi => mem_omega_subset (succ_mem_omega hk) _ hi
  have hvX : ∀ k, k ∈ (omega : V) → v k ∈ fins X := fun k hk => by
    have h1 : ∀ n, n ∈ (omega : V) → repl n (app β) ∈ fins X := fun n hn => by
      refine omega_induction (P := fun n => repl n (app β) ∈ fins X) (by prove_def)
        ?_ (fun n hn ih => ?_) hn
      · rw [show repl ∅ (app β) = ∅
          from eq_empty_iff.2 fun z hz => by
            obtain ⟨i, hi, -⟩ := (mem_repl).1 hz; exact notMem_empty i hi]
        exact empty_mem_fins X
      · rw [repl_succ (by prove_def)]; exact insert_mem_fins ih (hβ n hn).2.1
    exact h1 _ (succ_mem_omega hk)
  have hvc : ∀ k, k ∈ (omega : V) → ∀ b, b ∈ v k → b ∈ X ∧ X ∩ sUnion b ∈ b := fun k hk b hb => by
    obtain ⟨i, hi, rfl⟩ := (hv k b).1 hb
    exact (hβ i (hsω hk hi)).2
  let Q : V → V := fun k => capZ q₀ (v k)
  have hQs : ∀ k, k ∈ (omega : V) → IsStat (Q k) ∧ sUnion (Q k) = sUnion q₀ :=
    fun k hk => hq₂c X hYX _ (hvX k hk) fun b hb => (hvc k hk b hb).2
  have hQP : ∀ k, k ∈ (omega : V) → Q k ∈ P :=
    fun k hk => mem_condQ_of_subset hl hq₀ (capZ_subset _ _) (hQs k hk).1
  have hQ₀ : ∀ k, k ∈ (omega : V) → Le P R (Q k) q₀ :=
    fun k hk => le_towerRel.2 ⟨hQP k hk, hq₀, .of_subset (capZ_subset _ _) (hQs k hk).2⟩
  have hQQ : ∀ k, k ∈ (omega : V) → Le P R (Q (succ k)) (Q k) := fun k hk => by
    have hk' := succ_mem_omega hk
    refine le_towerRel.2 ⟨hQP _ hk', hQP k hk,
      .of_subset (fun x hx => ?_) ((hQs _ hk').2.trans (hQs k hk).2.symm)⟩
    obtain ⟨h1, h2⟩ := mem_capZ.1 hx
    refine mem_capZ.2 ⟨h1, fun b hb => h2 b ?_⟩
    obtain ⟨i, hi, rfl⟩ := (hv k b).1 hb
    exact (hv _ _).2 ⟨i, mem_succ.2 (.inl hi), rfl⟩
  have hQβ : ∀ k, k ∈ (omega : V) → Le P R (Q k) (app β k) := fun k hk => by
    obtain ⟨h1, h2, -⟩ := hβ k hk
    refine le_towerRel.2 ⟨hQP k hk, ((hW hk _).1 h1).1,
      ?_, fun x hx => ((mem_capZ.1 hx).2 _ ((hv _ _).2 ⟨k, by simp, rfl⟩)).2⟩
    rw [(hQs k hk).2]
    have h3 := hXU _ h2
    rw [hq₀U] at h3 ⊢
    intro z hz
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hκ.1 y (isTrans_Vs hκ.1 _ h3 y hy) z hz
  have hDβ : ∀ k, k ∈ (omega : V) → D k (app β k) := fun k hk =>
    (((hW hk _).1 (hβ k hk).1).2.resolve_right fun h1 =>
      h1 ⟨Q k, hQβ k hk, hP.trans (hQ₀ k hk) hq₀₁'⟩).2
  -- the real of the counterexample
  have hXS : X ∩ S ∈ p := by have := hq₀p.2 X hXq; rwa [hpU] at this
  obtain ⟨hxA, hxG⟩ := hhK _ hXS
  let x : V := app h (X ∩ S)
  have hx : IsFunc x omega omega := hRl hxA
  have hdx : ∀ k, k ∈ (omega : V) → Dec P R τ k (app x k) (Q k) := fun k hk => by
    obtain ⟨⟨m, q', h1, h2⟩, -⟩ := hDβ k hk
    obtain ⟨-, h3, h4⟩ := opair_mem_fnName.1 h2
    have h5 := (le_towerRel.1 h1).2.2
    have h6 := h5.2 _ (hβ k hk).2.2
    rw [inter_inter_of h5.1] at h6
    have h7 := h4 _ h6
    rw [inter_inter_of h3.1, hhd, hpU] at h7
    exact ⟨q', hP.trans (hQβ k hk) h1, h7 ▸ h2⟩
  -- the branch
  let g : V := lam omega fun k => app ι (opair h (Q k))
  have hgv : ∀ k, k ∈ (omega : V) → app g k = app ι (opair h (Q k)) := fun k hk => app_lam hk
  have hg : IsFunc g omega l := (isFn_lam _).isFunc fun k hk => by
    rw [hgv k hk]; exact hl' _ (mem_power.2 (capZ_subset _ _))
  have hpg : ∀ k, k ∈ (omega : V) → pr (app g k) = opair τ (Q k) := fun k hk => by
    simp only [pr]
    rw [hgv k hk, hdc _ (hcd _ (capZ_subset _ _)), pfst_opair, psnd_opair]
  have hloc : ∀ k, k ∈ (omega : V) → Loc P R Φ b k (app x k) (pr (app g k)) := fun k hk => by
    rw [hpg k hk, Loc]; simp only [pfst_opair, psnd_opair]
    exact ⟨hdx k hk, fun f hf hq => (hDβ k hk).2 f hf (hup hf hq (hQβ k hk)), fun f hf hq =>
      hb f hf (hup hf hq (hP.trans (hQ₀ k hk) hq₀₁'))⟩
  have hstp : ∀ k, k ∈ (omega : V) → Stp P R (pr (app g k)) (pr (app g (succ k))) := fun k hk => by
    rw [hpg k hk, hpg _ (succ_mem_omega hk), Stp]; simp only [pfst_opair, psnd_opair]
    exact ⟨trivial, hQQ k hk⟩
  have hbt : b := by
    have hy : ∀ k, k ∈ (omega : V) → app (lam omega fun k => pr (app g k)) k = pr (app g k) :=
      fun k hk => app_lam hk
    exact (mem_iff_of_loc hP hΦ (y := lam omega fun k => pr (app g k)) hx
      (fun k hk => by rw [hy k hk]; exact hprn _) (fun k hk => by rw [hy k hk]; exact hloc k hk)
      fun k hk => by rw [hy k hk, hy _ (succ_mem_omega hk)]; exact hstp k hk).1 hxA
  have hbr : IsBranch T δ x g :=
    isBranch_mkTree hT1 hT2 hx
      ((isFn_lam _).isFunc fun k hk => by
        rw [hgv k hk]
        exact hδO.trans (hl' _ (mem_power.2 (capZ_subset _ _))) hlδ)
        (fun k hk => by have := hloc k hk; rwa [eq_true hbt] at this) hstp
  obtain ⟨hES, hgood⟩ := hE x g hx hg hbr.2
  -- the values of `E` belong to `X`
  have hκV : Vs κ ⊆ Vs (succ δ) := Vs_mono hκ.1 hδO.succ (hδO.succ.1 _ (mem_succ.2 (.inl hκδ)))
  have hgY : ∀ k, k ∈ (omega : V) → app g k ∈ Y := fun k hk => by
    have h1 : v k ∈ Y :=
      hfin _ (fins_mono hXY _ (hvX k hk)) fun z hz =>
        hκV z (hq₀U ▸ hXU z (fins_subset (hvX k hk) z hz))
    have h2 : app Z (v k) = app ι (opair h (Q k)) :=
      app_lam (F := fun v => app ι (opair h (capZ q₀ v))) (fins_mono hXU _ (hvX k hk))
    rw [hgv k hk, ← h2]
    exact happ _ _ hZY h1
  have hrg : ∀ n, n ∈ (omega : V) → rst g n ∈ fins Y := fun n hn => by
    refine omega_induction (P := fun n => rst g n ∈ fins Y) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [show rst g ∅ = ∅
        from eq_empty_iff.2 fun z hz => by
          obtain ⟨-, i, hi, -⟩ := mem_rst_iff.1 hz; exact notMem_empty i hi]
      exact empty_mem_fins Y
    · rw [rst_succ hg hn]; exact insert_mem_fins ih (hpair _ _ (hωY n hn) (hgY n hn))
  have hrY : ∀ n, n ∈ (omega : V) → rst g n ∈ Y := fun n hn => hfin _ (hrg n hn) fun z hz => by
    obtain ⟨k, ξ, hk, hξ, rfl⟩ := mem_prod.1 (hg.1 z (rst_subset z hz))
    exact Vs_mono hδO hδO.succ (hδO.succ.1 _ (by simp)) _
      (opair_mem_Vs hl (ord_mem_Vs hl (hδO.trans hk hδ.1.2.1)) (ord_mem_Vs hl (hδO.trans hξ hlδ)))
  have hSU : S ⊆ sUnion q₀ := hpU ▸ hq₀p.1
  refine hxG _ ((isFn_lam _).isFunc fun n hn => ?_) hgood
  rw [app_lam hn]
  exact mem_inter.2 ⟨hXe ▸ mem_inter.2 ⟨happ _ _ hEY (hrY n hn), hSU _ (hES n hn)⟩, hES n hn⟩

end Larson2012
