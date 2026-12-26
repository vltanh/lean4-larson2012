module

public import Larson2012.ChangModel.TowerExtension
public import Larson2012.Sharps.ChainExtensions

/-!
# The chain of the factors of a generic filter

Let `δ_0 < δ_1 < …` be Woodin cardinals with the supremum `λ`, let `δ > λ` be a Woodin cardinal, and
let `G` be a generic filter on `ℚ_{<δ}` that contains the condition of Exercise 5.3, the set of the
countable elementary submodels of `V_{λ+1}` that are generic for all towers `ℚ_{<δ_i}`.

* `IsFactor G k`: the filter `k` on `ℚ_{<β}` is `G ∩ ℚ_{<β}`.
* `isGen_factor`: the filter `G ∩ ℚ_{<δ_i}` is `V`-generic for `ℚ_{<δ_i}`, for all `i < ω`.
* `isChain_factorSeq`: these filters form a chain of generic filters in `V[G]`.
* `exists_symReals_factor`: it follows that the reals of the extensions `V[G ∩ ℚ_{<δ_i}]` are the
  symmetric reals of a `V`-generic filter for `Col(ω, <λ)` in `V[G]`, if `V` is countable. The
  filter can be chosen to contain a given condition.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d δ i x : V}

theorem _root_.SetModel.IsWoodin.suits (hδ : IsWoodin δ) : Suits (some omega) δ :=
  suits_some_of_isInacc hδ.1 isCard_omega (Subset.refl _) hδ.1.2.1

namespace IsWoodinSeq

variable (hd : IsWoodinSeq d)

include hd

theorem mem_supSeq : x ∈ supSeq d ↔ ∃ i, i ∈ (omega : V) ∧ x ∈ app d i := by
  rw [supSeq, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    have h := (opair_mem_prod.1 (hd.1.1 _ hi)).1
    exact ⟨i, h, ((hd.1.opair_mem_iff h).1 hi) ▸ hx⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨_, mem_ran.2 ⟨i, hd.1.opair_app_mem hi⟩, hx⟩

theorem mem_Vs_supSeq : x ∈ Vs (supSeq d) ↔ ∃ i, i ∈ (omega : V) ∧ x ∈ Vs (app d i) := by
  rw [mem_Vs hd.isLim_supSeq.1.1, hd.mem_supSeq]
  exact exists_congr fun i => and_congr_right fun hi => (mem_Vs (hd.2.1 i hi).1.1.1.1).symm

theorem omega_mem_supSeq : (omega : V) ∈ supSeq d :=
  hd.mem_supSeq.2 ⟨∅, empty_mem_omega, (hd.2.1 ∅ empty_mem_omega).1.2.1⟩

theorem mono {j : V} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hij : i ⊆ j) :
    app d i ⊆ app d j := by
  refine omega_induction (P := fun j => i ⊆ j → app d i ⊆ app d j) (by prove_def) (fun h => ?_)
    (fun j hj ih h => ?_) hj hij
  · rw [eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact Subset.refl _
  · have hj' := succ_mem_omega hj
    rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hj')).1 h with h1 | rfl
    · exact Subset.trans (ih (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hj)).1 h1))
        ((hd.2.1 _ hj').1.1.1.1.1 _ (hd.2.2 j hj))
    · exact Subset.refl _

/-- The set of Exercise 5.3 is a condition of `ℚ_{<δ}`, for `δ > λ`. -/
theorem selfGenSeq_mem_tow (hδ : IsLim δ) (hdδ : supSeq d ∈ δ) :
    selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega ∈ tow (some omega) δ ∧
      sUnion (selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega) =
        Vs (succ (supSeq d)) :=
  mem_tow_of_isStatIn hδ (Vs_mem_Vs hδ (hδ.2.2 _ hdδ)) (fun _ hX => (mem_inter.1 hX).2)
    (exercise5_3_countable hd)

variable {h : Suits (some omega) δ} {G : Generic (towF (some omega) δ h)}

/-- **The factors are generic.** If `G` contains the set of Exercise 5.3, then `G ∩ ℚ_{<δ_i}` is
`V`-generic for `ℚ_{<δ_i}`. The proof is that of the second part of Lemma 5.1. -/
theorem isGen_factor (hdδ : supSeq d ∈ δ)
    (hG : selfGenSeq (some omega) d ∩ pkEq (Vs (succ (supSeq d))) omega ∈ G)
    (hi : i ∈ (omega : V)) :
    IsGen (tow (some omega) (app d i)) (towerRel (tow (some omega) (app d i)))
      {e | e ∈ G ∧ e ∈ tow (some omega) (app d i)} := by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  have h2 := (hd.selfGenSeq_mem_tow h.lim hdδ).2
  have hiL := h1 i hi
  have hiW := hd.2.1 i hi
  have h3 : Vs (app d i) ⊆ Vs (succ (supSeq d)) := fun z hz =>
    Vs_subset_succ hL.1 z (Vs_mono hiW.1.1.1.1 hL.1 (hL.1.1 _ hiL) z hz)
  have h4 : ∀ D, Predense (tow (some omega) (app d i)) D → D ⊆ Vs (app d i) := fun D hD e he =>
    (mem_tow.1 (hD.1 e he)).1
  refine (isGen_restrict_iff G hiW.suits (tow_subset_tow h.lim.1 (h.lim.1.trans hiL hdδ))).2
    fun D hD => (mem_gen_iff_meets G (gen_mem_tow hG) hG h2 h2 (fun X => ?_)
      fun D _ hD e he => ?_).1 hG D (mem_Vs_succ_of_subset hL.1 fun z hz =>
        Vs_mono hiW.1.1.1.1 hL.1 (hL.1.1 _ hiL) z (h4 D hD z hz)) hD
  · exact ⟨fun hX => ⟨hX, ((mem_sep).1 (mem_inter.1 hX).1).2.2.2 i hi⟩, fun hX => hX.1⟩
  · exact ⟨tow_subset_tow h.lim.1 (h.lim.1.trans hiL hdδ) e (hD.1 e he), h3 e (h4 D hD e he),
      Subset.trans ((isTrans_Vs hiW.1.1.1.1) _
        (sUnion_mem_Vs_of_mem_tow hiW.1.1.1 (hD.1 e he))) h3⟩

end IsWoodinSeq

/-- The filter `k` on `ℚ_{<β}` is the part of the filter `G` on `ℚ_{<δ}` in `ℚ_{<β}`. -/
def IsFactor {h : Suits (some omega) δ} (G : Generic (towF (some omega) δ h)) {β : V}
    {h' : Suits (some omega) β} (k : Generic (towF (some omega) β h')) : Prop :=
  ∀ e, e ∈ k ↔ e ∈ G ∧ e ∈ tow (some omega) β

section Chain

variable {h : Suits (some omega) δ}

/-- The elements of `V_δ` are countable in `V[G]`. -/
theorem leC_omega_tower (hδ : IsWoodin δ) (G : Generic (towF (some omega) δ h)) (hx : x ∈ Vs δ) :
    G.chkEmb x ≼ᶜ omega := by
  obtain ⟨β, hβ, h1⟩ := hδ.1.sizeLt_of_mem hx
  exact (G.chkEmb.leC h1).trans (((isOmega1_chk_tower hδ G).2 _).1 (G.chkEmb.mem_iff.2 hβ)).2

/-- The sequence of the filters `G ∩ ℚ_{<δ_i}` in `V[G]`. -/
noncomputable def factorSeq (G : Generic (towF (some omega) δ h)) (d : V) : G.Ext :=
  lam omega fun n => G.gen ∩ app (G.chkEmb (lam omega fun i => tow (some omega) (app d i))) n

variable {G : Generic (towF (some omega) δ h)}

theorem app_factorSeq (hi : i ∈ (omega : V)) :
    app (factorSeq G d) (G.chkEmb i) = G.gen ∩ G.chkEmb (tow (some omega) (app d i)) := by
  rw [factorSeq, app_lam (G.chkEmb.mem_omega_iff.2 hi), ← G.chkEmb.map_app, app_lam hi]

variable (hd : IsWoodinSeq d)

include hd

theorem isImg_factorSeq (hi : i ∈ (omega : V))
    (k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits))
    (hk : IsFactor G k) :
    IsImg G.chkEmb k (app (factorSeq G d) (G.chkEmb i)) := fun u => by
  rw [app_factorSeq hi, mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he, rfl⟩ := G.chkEmb.mem_map.1 h2
    exact ⟨e, (hk e).2 ⟨G.chk_mem_gen.1 h1, he⟩, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨G.chk_mem_gen.2 ((hk e).1 he).1, G.chkEmb.mem_iff.2 ((hk e).1 he).2⟩

/-- **The factors form a chain** of generic filters with the supremum `λ`: the elements of
`V_{δ_i}` are countable in `V[G ∩ ℚ_{<δ_i}]`. -/
theorem isChain_factorSeq (hk : ∀ i (hi : i ∈ (omega : V)),
    ∃ k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits), IsFactor G k) :
    IsChain G.chkEmb (supSeq d) (factorSeq G d) := by
  obtain ⟨hL, h1⟩ := hd.isLim_supSeq
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
    obtain ⟨k, hk⟩ := hk i hi
    have h2 : tow (some omega) (app d i) ∈ Vs (supSeq d) :=
      isTrans_mem_Vs hL (fun q hq => (mem_tow.1 hq).1) (Vs_mem_Vs hL (h1 i hi))
    refine ⟨_, h2, isTrans_mem_Vs hL (fun z hz => ?_) (prod_mem_Vs hL h2 h2), k,
      isImg_factorSeq hd hi k hk⟩
    change z ∈ towerRel (tow (some omega) (app d i)) at hz
    rw [towerRel, mem_sep] at hz; exact hz.1
  · obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
    obtain ⟨k, hk⟩ := hk _ (succ_mem_omega hi)
    have h2 := (isImg_factorSeq hd (succ_mem_omega hi) k hk).inExt_inter
      (tow (some omega) (app d i))
    have h3 : tow (some omega) (app d i) ⊆ tow (some omega) (app d (succ i)) :=
      tow_subset_tow (hd.2.1 _ (succ_mem_omega hi)).1.1.1.1 (hd.2.2 i hi)
    rw [app_factorSeq (succ_mem_omega hi)] at h2
    rw [← G.chkEmb.map_succ, app_factorSeq hi, app_factorSeq (succ_mem_omega hi)]
    rwa [show G.gen ∩ G.chkEmb (tow (some omega) (app d (succ i))) ∩
      G.chkEmb (tow (some omega) (app d i)) = G.gen ∩ G.chkEmb (tow (some omega) (app d i)) from
      SetModel.ext fun u => by
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, G.chkEmb.subset_iff.2 h3 u h.2⟩, h.2⟩⟩] at h2
  · obtain ⟨i, hi, hηi⟩ := hd.mem_supSeq.1 hη
    obtain ⟨k, hk⟩ := hk i hi
    have hI := isImg_factorSeq hd hi k hk
    by_cases h0 : Vs η = ∅
    · exact ⟨_, G.chkEmb.mem_omega_iff.2 hi, ∅, fun x hx => by
        rw [h0, G.chkEmb.map_empty] at hx; exact (notMem_empty _ hx).elim⟩
    have hW := hd.2.1 i hi
    obtain ⟨f, -, h2⟩ := exists_onto_of_leC (fun h3 => h0 (k.chkEmb.eq_iff.1
      (h3.trans k.chkEmb.map_empty.symm))) (Subset.refl _)
        (leC_omega_tower hW k (Vs_mem_Vs hW.1.1.1 hηi))
    obtain ⟨a, rfl⟩ := k.val_surjective f
    refine ⟨_, G.chkEmb.mem_omega_iff.2 hi, a, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨n, hn, h3⟩ := h2 _ (k.chkEmb.mem_iff.2 hy)
    exact ⟨hI.emb n, hI.emb.mem_omega_iff.2 hn, by
      exact (congrArg (app · _) (hI.emb_val a).symm).trans
        ((hI.emb.map_app _ _).symm.trans (by rw [h3, hI.emb_chk]))⟩

/-- **The reals of the factors.** If `V` is countable, then the reals of the extensions
`V[G ∩ ℚ_{<δ_i}]`, `i < ω`, are the symmetric reals of a `V`-generic filter for `Col(ω, <λ)` that
contains a given condition. -/
theorem exists_symReals_factor [Countable V] (hδ : IsWoodin δ) (hdδ : supSeq d ∈ δ)
    (hk : ∀ i (hi : i ∈ (omega : V)),
      ∃ k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits), IsFactor G k)
    {q : V} (hq : q ∈ colP (supSeq d)) :
    ∃ (H : Generic (levyCol (supSeq d))) (E : EndEmb H.Ext G.Ext), q ∈ H ∧
      (∀ a, E (H.chkEmb a) = G.chkEmb a) ∧ ∀ y, y ∈ E (symReals H) ↔ y ∈ Rl G.Ext ∧
        ∃ i, i ∈ (omega : V) ∧ InExt G.chkEmb (app (factorSeq G d) (G.chkEmb i)) y := by
  have hL := hd.isLim_supSeq.1
  obtain ⟨H, E, h1, h2, h3⟩ := exists_symReals_of_isChain (isChain_factorSeq hd hk) hL
    hd.omega_mem_supSeq (fun α hα => sizeLt_Vs_of_sup hd.2.1 (fun _ => hd.mem_supSeq) hα)
    (leC_omega_tower hδ G (power_mem_Vs h.lim (colP_mem_Vs h.lim hδ.1.2.1 hdδ))) hq
  refine ⟨H, E, h1, h2, fun y => (h3 y).trans (and_congr_right fun _ => ⟨?_, ?_⟩)⟩
  · rintro ⟨n, hn, h4⟩
    obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
    exact ⟨i, hi, h4⟩
  · rintro ⟨i, hi, h4⟩; exact ⟨_, G.chkEmb.mem_omega_iff.2 hi, h4⟩

end Chain

end Larson2012
