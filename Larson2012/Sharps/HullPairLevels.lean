module

public import SetModel.SetTheory.ReflectingExtension
public import SetModel.StationaryTower.HullPair

/-!
# Hull pairs in the levels of the cumulative hierarchy

The hull pairs of the library (`HullPair`) are constructed for submodels of `V_μ` with an
inaccessible cardinal `μ`. This file constructs them for every limit ordinal `μ` such that `V_μ` is
a model of ZF and contains its subsets of size less than some cardinal `κ`, where the power sets of
the elements of `V_λ` have size less than `κ` (`exists_hullPair_level`). By
`exists_reflecting_extension`, every countable model of ZFC has an elementary extension with such a
level.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **A hull pair from a countable submodel.** Let `X` be a countable elementary submodel of `V_Λ`
that captures the predense sets in `X` of the countable towers at the `δ_n`, with `V_μ ∈ X`. Its
trace on `V_μ` is the first submodel of a hull pair of submodels of `V_μ`. -/
theorem exists_hullPair_level_of {μ κ : V} (hμl : IsLim μ)
    (hcl : ∀ s, s ⊆ Vs μ → SizeLt s κ → s ∈ Vs μ) [IsZF (setSub (Vs μ))] {δ l b c₀ :
    setSub (Vs μ)} {Λ g c X : V} (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X)
    (hXω : X ≼ᶜ omega) (hpX : opair (opair (δ : V) l) (opair (Vs μ) (opair (b : V) c₀)) ∈ X)
    (hXb : X ∩ sUnion (b : V) ∈ (b : V))
    (hcap : ∀ n, n ∈ (omega : V) → CapturesAll (condQ (app (δ : V) n)) X)
    (hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ⊆ app (δ : V) (succ n)) (hl : IsLim (l : V))
    (hωl : omega ∈ (l : V)) (hlκ : ∀ w, w ∈ Vs (l : V) → SizeLt (power w) κ)
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n) :
    ∃ P : HullPair (setEmb (isTrans_Vs hμl.1)) δ l,
    b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hT := isTrans_Vs hμl.1
  have he : (setEmb hT).Full := full_setEmb_Vs hμl
  have hlO := hl.1
  have hlO' : IsOrd l := (setEmb hT).isOrd_iff.1 hlO
  have hsk := isElem_iff.1 hX
  have h1 := hsk.fst hB hpX
  have h2 := hsk.snd hB hpX
  simp only [pfst_opair, psnd_opair] at h1 h2
  have hδX : (δ : V) ∈ X := by simpa using hsk.fst hB h1
  have hlX : (l : V) ∈ X := by simpa using hsk.snd hB h1
  have hMX : Vs μ ∈ X := by simpa using hsk.fst hB h2
  have h3 := hsk.snd hB h2
  simp only [psnd_opair] at h3
  have hbX : (b : V) ∈ X := by simpa using hsk.fst hB h3
  have hcX : (c₀ : V) ∈ X := by simpa using hsk.snd hB h3
  have h0X : ∅ ∈ X := by
    have h := hsk.skF (F := fun _ => ∅)
      (SkF.of_graph hB (fun _ _ => ord_mem_Vs hΛ (empty_mem_lim hΛ))
        ((by prove_sk : SkP (Vs Λ) g c fun z => ∀ w, w ∈ Vs Λ → ¬ w ∈ psnd z).congr fun z hz =>
        ⟨fun h w _ => by rw [h]; exact notMem_empty w,
          fun h => eq_empty_iff.2 fun w hw => h w (hB.trans _ (hB.psnd_mem hz) w hw) hw⟩)) hδX
    exact h
  have hY := isElem_hul_traces hΛ hl hB hX h0X
  let Z : V := repl (prod X (X ∩ Vs l)) fun p => opair (pfst p) (X ∩ psnd p)
  have hZ : ∀ {q w}, q ∈ X → w ∈ X → w ∈ Vs (l : V) → opair q (X ∩ w) ∈ Z := fun {q w} hq hw hwl =>
    (mem_repl).2 ⟨opair q w, opair_mem_prod.2 ⟨hq, mem_inter.2 ⟨hw, hwl⟩⟩, by simp⟩
  have hZsub : Z ⊆ Vs Λ := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hp
    simp only [pfst_opair, psnd_opair]
    exact hB.opair_mem _ _ (hX.1 q hq)
      (isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w (mem_inter.1 hw).1))
  have hskY := isElem_iff.1 hY
  change SkClosed (Vs Λ) g c fun x => x ∈ hul (Vs Λ) g c X Z at hskY
  have hXY : X ⊆ hul (Vs Λ) g c X Z :=
    subset_hul_left hB hX.1 hZsub ⟨_, hZ h0X h0X (ord_mem_Vs hl (empty_mem_lim hl))⟩
  have hYω : hul (Vs Λ) g c X Z ≼ᶜ omega := by
    obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
    have hXs := hω₁.sizeLt_iff.2 hXω
    exact hω₁.sizeLt_iff.1
      (sizeLt_hul hω₁.smallCard hXs
        (SmallCard.repl (by prove_def)
          (hω₁.smallCard.prod hXs (SmallCard.subset (fun u hu => (mem_inter.1 hu).1) hXs))))
  have htr : ∀ w : setSub (Vs μ), X ∩ (w : V) ∈ Vs μ :=
    fun w => isTrans_mem_Vs hμl (fun u hu => (mem_inter.1 hu).2) w.property
  have hVsl : ∀ w : setSub (Vs μ), w ∈ Vs l ↔ (w : V) ∈ Vs (l : V) := fun w => by
    have := he.map_Vs hlO'
    rw [setEmb_apply, setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.symm
  have hωc : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → (n : V) ∈ (omega : V) :=
      fun n hn => by
    have := (setEmb hT).map_omega
    rw [setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.2 hn
  have happ : ∀ f x : setSub (Vs μ), ((app f x : setSub (Vs μ)) : V) = app (f : V) (x : V) :=
    fun f x => (setEmb hT).map_app f x
  have hsucc : ∀ x : setSub (Vs μ), ((succ x : setSub (Vs μ)) : V) = succ (x : V) :=
    fun x => (setEmb hT).map_succ x
  have hsU : ∀ x : setSub (Vs μ), ((sUnion x : setSub (Vs μ)) : V) = sUnion (x : V) :=
    fun x => (setEmb hT).map_sUnion x
  have hlim' : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → IsLim (app δ n) :=
      fun n hn => (setEmb hT).isLim_iff.1 (by
    rw [setEmb_apply, happ]; exact hlim _ (hωc n hn))
  refine ⟨{ X := hsk.trace hB hMX, Y := hskY.trace hB (hXY _ hMX), x := X ∩ Vs μ,
              y := hul (Vs Λ) g c X Z ∩ Vs μ, tr := fun w => ⟨X ∩ (w : V), htr w⟩,
            mem_x := fun {a} => by
              rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.property)]; rfl
            mem_y := fun {a} => by
              rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.property)]; rfl
            of_mem_x := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            of_mem_y := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            ctbl_x := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω
            ctbl_y := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hYω
            le := fun {a} ha => hXY _ ha
            δ_mem := hδX, l_mem := hlX, lim := hlim'
            inc := fun n hn => (setEmb hT).subset_iff.1 (by
                rw [setEmb_apply, setEmb_apply, happ, happ, hsucc]; exact hinc _ (hωc n hn))
            omega_mem_l := SetModel.coe_mem_coe.1 (by
                have := (setEmb hT).map_omega; rw [setEmb_apply] at this; rwa [this])
            sup := fun ξ => ?_
            mem_tr := fun {w z} =>
              SetModel.coe_mem_coe.symm.trans
                (mem_inter.trans (and_comm.trans (and_congr SetModel.coe_mem_coe Iff.rfl)))
            ctbl_tr := fun w => he.leC_iff.1 (by
                rw [(setEmb hT).map_omega]
                exact (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω)
            tr_mem := fun w hw hwl => ?_
            rep := fun z hz => ?_
            capture := fun n hn D hD hDp => ?_ }, hbX, hcX, SetModel.coe_mem_coe.1 (by
              change X ∩ ((sUnion b : setSub (Vs μ)) : V) ∈ (b : V)
              rw [hsU]; exact hXb)⟩
  · rw [← SetModel.coe_mem_coe, hsup, ← (setEmb hT).map_omega, (setEmb hT).exists_mem]
    simp only [setEmb_apply, ← happ, SetModel.coe_mem_coe]
  · have h := subset_hul_right hB hX.1 hZsub ⟨_, h0X⟩ _ (hZ h0X hw ((hVsl w).1 hwl))
    have h' := hskY.snd hB h
    simp only [psnd_opair] at h'
    exact h'
  · obtain ⟨f, hf, p, hp, y, hy, hz⟩ := mem_hul.1 (show (z : V) ∈ hul (Vs Λ) g c X Z from hz)
    obtain ⟨r, hr, rfl⟩ := (mem_repl).1 hy
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hr
    simp only [pfst_opair, psnd_opair] at hz
    obtain ⟨hwX, hwl⟩ := mem_inter.1 hw
    have hlμ : (l : V) ∈ μ := by have h := (mem_Vs hμl.1).1 l.property; rwa [rk_ord hlO] at h
    have hwμ : w ∈ Vs μ := Vs_mono hlO hμl.1 (hμl.1.1 _ hlμ) w hwl
    obtain ⟨f', hf', h⟩ :=
      SkF.app hB hf (G := fun x => opair (pfst (pfst x)) (opair (psnd (pfst x)) (psnd x)))
        (by prove_sk)
    have hpq := hsk.opair _ _ hp hq
    have hwΛ : X ∩ w ∈ Vs Λ := isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w hwX)
    have hz' : (z : V) = app f' (opair (opair p q) (X ∩ w)) := by
      rw [← h _ (hB.opair_mem _ _ (hX.1 _ hpq) hwΛ), hz]; simp
    have hpw : power w ∈ Vs μ := power_mem_Vs hμl hwμ
    have hF1 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ⊆ prod (power w) (Vs μ) :=
      cut_subset _ _ _ _
    have hF2 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ∈ Vs μ := by
      refine hcl _ (fun u hu => ?_)
        (SmallCard.subset (y := repl (power w) fun u => opair u (app f' (opair (opair p q) u)))
          (fun u hu => ?_) (SmallCard.repl (by prove_def) (hlκ w hwl)))
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hF1 u hu)
        exact opair_mem_Vs hμl (hT _ hpw a ha) hb
      · obtain ⟨v, hv, -, rfl⟩ := mem_cut.1 hu
        exact (mem_repl).2 ⟨v, hv, rfl⟩
    refine ⟨⟨_, hF2⟩, ⟨w, hwμ⟩, hsk.cut hB hf' hpq (hsk.skF (SkF.power hΛ hB .id) hwX) hMX, hwX,
      (hVsl _).2 hwl, Subtype.ext ?_⟩
    rw [happ]
    change (z : V) = app (cut f' (opair (opair p q) (opair (power w) (Vs μ)))) (X ∩ w)
    rw [app_cut (mem_power.2 fun u hu => (mem_inter.1 hu).2) (hz' ▸ z.property), hz']
  · have h4 := (setEmb hT).predense_iff.2 hDp
    rw [he.map_condQ (hlim' n hn).1, setEmb_apply, setEmb_apply, happ] at h4
    obtain ⟨a, haD, haX, ha⟩ := hcap _ (hωc n hn) _ hD h4
    refine ⟨⟨a, hT _ D.property a haD⟩, SetModel.coe_mem_coe.1 haD, haX, SetModel.coe_mem_coe.1 ?_⟩
    change X ∩ ((sUnion (⟨a, _⟩ : setSub (Vs μ)) : setSub (Vs μ)) : V) ∈ a
    rw [hsU]; exact ha

/-- **Hull pairs exist in the levels of the hierarchy.** Let `δ_0 < δ_1 < …` be Woodin cardinals
(`IsWoodin.hasStrongEmb`) with the supremum `l`, and let `V_μ` be a model of ZF that contains its
subsets of size less than `κ`, where `P(w)` has size less than `κ` for `w ∈ V_l`. Let `b` be a
condition of the countable tower at `δ_0`. There is a hull pair of submodels of `V_μ`, with a given
parameter `c₀` in `X`, such that `b` belongs to the first filter. -/
theorem exists_hullPair_level [Countable V] {μ κ : V} (hμ : IsLim μ)
    (hcl : ∀ s, s ⊆ Vs μ → SizeLt s κ → s ∈ Vs μ) [IsZF (setSub (Vs μ))] {δ l b c₀ : setSub (Vs μ)}
    (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ app (δ : V) (succ n))
    (hlκ : ∀ w, w ∈ Vs (l : V) → SizeLt (power w) κ)
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n)
    (hb : (b : V) ∈ condQ (app (δ : V) ∅)) : ∃ P : HullPair (setEmb (isTrans_Vs hμ.1)) δ l,
    b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n) := fun n hn => (hδ n hn).1.1.1
  obtain ⟨Λ, hΛ, hμΛ, -⟩ := exists_add_omega hμ.1
  obtain ⟨g, c, X, hB, hX, hpX, hXω, hXb, hcap⟩ :=
    exists_captureChain hδ hinc hΛ (Vs_mono hμ.1 hΛ.1 (hΛ.1.1 _ hμΛ) _ δ.property) hb
      (hullPair_param_mem hμ hΛ hμΛ δ l b c₀)
  have h0 := empty_mem_omega (V := V)
  exact exists_hullPair_level_of hμ hcl hΛ hB hX hXω hpX hXb hcap hlim
    (fun n hn => (hlim _ (succ_mem_omega hn)).1.1 _ (hinc n hn)) (isLim_of_sup hlim hinc hsup)
    ((hsup _).2 ⟨_, h0, (hδ _ h0).1.smallCard.2.1⟩) hlκ hsup

end Larson2012
