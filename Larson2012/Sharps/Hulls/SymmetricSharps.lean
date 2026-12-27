module

public import Larson2012.HomogeneousSets.IntermediateTruth
public import Larson2012.Sharps.ForcedSharp
public import Larson2012.Sharps.Hulls.CollapsedSharps
public import Larson2012.Sharps.JonssonIndiscernibles
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.Hulls.MappedSharps
public import Larson2012.Sharps.Hulls.Reflection
public import Larson2012.Sharps.Hulls.SharpsInExtensions

/-!
# The sharp of the symmetric reals from theories of indiscernibles (Section 7)

Let `λ` be the supremum of an increasing `ω`-sequence of Woodin cardinals, and `κ > λ` an
inaccessible cardinal such that the sets `V_{η+1} ∖ ω`, `η < κ`, have theories of remarkable
indiscernibles. Then the sharp of the set `ℝ*` of the symmetric reals of an extension `V[H]` by
`Col(ω, <λ)` exists, and it contains the same sentences of `V` as `ℝ^#`
(`symSharp_of_isEMTheory`).

In `V[H]` the indiscernibles for `V_{η+1}`, with `η` above `λ`, are indiscernibles for `ℝ*`. For the
second claim, a counterexample is reflected to a countable elementary submodel `X` with an
elementary extension `Y`, such that `ℝ*` for a filter over the collapse of `X` is the set of the
reals of the collapse of `Y` (`exists_hullPair_forced`). The collapse of `X` maps the theory for
`V_{η+1}` to a true theory, so that it computes the sharp of `ℝ*` correctly, and the collapse of `Y`
maps `ℝ^#` to the sharp of `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Uniform

variable {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.nmL (hf : UT f) (hg : UT g) : UT fun A c => nmL (f A c) (g A c) := by
  unfold SetModel.nmL SetModel.nm; prove_up

@[defnu] protected theorem UP.isEMTheory (hf : UT f) (hg : UT g) :
    UP fun A c => IsEMTheory (f A c) (g A c) := by unfold Larson2012.IsEMTheory; prove_up

end Uniform

/-- The set `ℝ*` as a function of the filter and of the pair of `l` and the set of the names. -/
noncomputable def symFn (B : ZModel.{u}) (g w : B) : B := symR (pfst w) (psnd w) g

theorem unifFn_symFn : UnifFn symFn.{u} where
  ut := by unfold symFn; prove_up
  map e g w := by rw [symFn, e.map_symR, e.map_pfst, e.map_psnd]; rfl

/-- The parameters for the comparison of the sharps: the inaccessible cardinal `κ > l`, the set
`A₀ = V_{η+1} ∖ ω` of constants, for an ordinal `η < κ` such that `V_{η+1}` contains the names for
the reals, the theory `S` for `A₀`, the indiscernibles `I` of its model `L_κ(A₀)`, and the set `R`
of the reals. -/
def SharpParam (B : ZModel.{u}) (l A₀ v η S κ I R : B) : Prop :=
  (IsInacc κ ∧ succ omega ∈ κ ∧ η ∈ κ ∧ omega ⊆ η) ∧
    (A₀ = Vs (succ η) \ omega ∧ v = Vs η ∧ R = Rl B) ∧
    (colP l ∈ Vs (succ η) ∧ colR l ∈ Vs (succ η) ∧ opair l (symD l) ∈ Vs (succ η) ∧
      nmL (colP l) (succ omega) ⊆ Vs (succ η)) ∧
        IsEMTheory A₀ S ∧ IsEM A₀ S κ I ∧ ot I = κ

theorem up_sharpParam : UP fun B (c : Fin 8 → B) =>
    SharpParam B (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold SharpParam IsInacc; prove_up

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A set in `V_κ` is contained in a level `V_η`, with `ω ⊆ η < κ`. -/
theorem exists_subset_Vs {κ X : V} (hκ : IsLim κ) (hω : omega ∈ κ) (hX : X ∈ Vs κ) :
    ∃ η, η ∈ κ ∧ omega ⊆ η ∧ X ⊆ Vs η := by
  obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hX
  have hβO := hκ.1.mem hβ
  rcases hβO.mem_or_subset isOrd_omega with h1 | h1
  · exact ⟨omega, hω, Subset.refl _, Subset.trans h (Vs_mono hβO isOrd_omega (isOrd_omega.1 _ h1))⟩
  · exact ⟨β, hβ, h1, h⟩

/-- If the sets `V_{η+1} ∖ ω`, `η < κ`, have theories of remarkable indiscernibles, then every set
in `V_κ` is contained in a set `V_{η+1}` such that `L_κ(V_{η+1} ∖ ω)` has `κ` such indiscernibles.
-/
theorem exists_isEM_Vs {κ X : V} (hκ : IsInacc κ) (hX : X ∈ Vs κ)
    (hE : ∀ η, η ∈ κ → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) :
    ∃ η S I, η ∈ κ ∧ omega ⊆ η ∧ X ⊆ Vs (succ η) ∧ IsEMTheory (Vs (succ η) \ omega) S ∧
      IsEM (Vs (succ η) \ omega) S κ I ∧ ot I = κ := by
  have hL := hκ.1.1
  obtain ⟨η, hη, hωη, hXη⟩ := exists_subset_Vs hL hκ.2.1 hX
  have hηO := hL.1.mem hη
  obtain ⟨S, hS⟩ := hE η hη hωη
  obtain ⟨β, I, hI, hot⟩ := hS.2 κ hL.1
  have hA : Vs (succ η) \ omega ∈ Vs κ :=
    mem_Vs'.2 ⟨_, hL.2.2 _ hη, fun z hz => (mem_sdiff.1 hz).1⟩
  obtain rfl := hI.height_eq (fun a ha => (mem_sdiff.1 ha).2) hκ.1.isCard (hκ.sizeLt_of_mem hA)
    hκ.2.1 hot
  exact ⟨η, S, I, hη, hωη, Subset.trans hXη (Vs_mono hηO hηO.succ fun z hz =>
    mem_succ.2 (.inl hz)), hS, hI, hot⟩

/-- The parameters exist. -/
theorem exists_sharpParam {l κ : V} (hκ : IsInacc κ) (hl : l ∈ κ)
    (hE : ∀ η, η ∈ κ → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) :
    ∃ A₀ v η S I R, SharpParam ⟨V⟩ l A₀ v η S κ I R := by
  have hL := hκ.1.1
  have hω := hκ.2.1
  have hsω := hL.2.2 _ hω
  have hP := colP_mem_Vs hL hω hl
  have hω' := ord_mem_Vs hL hω
  have hD : opair l (symD l) ∈ Vs κ := opair_mem_Vs hL (ord_mem_Vs hL hl)
    (power_mem_Vs hL (prod_mem_Vs hL (prod_mem_Vs hL hω' hω') hP))
  obtain ⟨η, S, I, hη, hωη, hX, hS, hI, hot⟩ :=
    exists_isEM_Vs hκ (union_mem_Vs hL (nmL_mem hκ.1 hP hsω) (union_mem_Vs hL
      (upair_mem_Vs hL hP (colR_mem_Vs hL hω hl)) (upair_mem_Vs hL hD hD))) hE
  exact ⟨_, _, η, S, I, _, ⟨hκ, hsω, hη, hωη⟩, ⟨rfl, rfl, rfl⟩, ⟨hX _ (by simp), hX _ (by simp),
    hX _ (by simp), fun z hz => hX _ (by simp [hz])⟩, hS, hI, hot⟩

/-- **Theories of indiscernibles in a small extension.** The theories for the sets `V_{η+1} ∖ ω`,
`η < κ`, give theories for all sets `A ∈ V_κ` of constants of an extension by a partial order of
`V_κ`. -/
theorem exists_isEMTheory_ext {κ : V} (hκ : IsInacc κ)
    (hE : ∀ η, η ∈ κ → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) {ℙ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs κ) (hR : ℙ.R ∈ Vs κ) (G : Generic ℙ) {A : G.Ext} (hA : A ∈ Vs (G.chkEmb κ))
    (hB : IsBase A) : ∃ S, IsEMTheory A S := by
  have hL := hκ.1.1
  obtain ⟨α', hα', hAα⟩ := mem_Vs'.1 hA
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  have hαO := hL.1.mem hα
  obtain ⟨w, hw, rfl⟩ := G.exists_mem_nmL hαO.succ (by
    rw [G.chkEmb.map_succ, Vs_succ (G.chkEmb.isOrd_iff.2 hαO)]; exact mem_power.2 hAα)
  obtain ⟨η, S, I, hη, hωη, hX, -, hI, hot⟩ :=
    exists_isEM_Vs hκ (union_mem_Vs hL (nmL_mem hκ.1 hP hα) (union_mem_Vs hL
      (nmL_mem hκ.1 hP (hL.2.2 _ hα)) (upair_mem_Vs hL hP hR))) hE
  exact ⟨_, (data_chk G (r := fun _ g w => ev g w) ⟨by prove_up, fun e g w => e.map_ev g w⟩
    (hL.1.mem hη) hωη (hX _ (by simp)) (hX _ (by simp)) (hX w (by simp [hw])) hκ hη hI hot hα
      (fun z hz => hX _ (by simp [hz])) hAα (G.ev_gen w) hB).isEMTheory⟩

/-- **The indiscernibles for `V_{η+1}` are indiscernibles for `ℝ*`** in the extension. -/
theorem SharpParam.data {l A₀ v η S κ I R : V} (h : SharpParam ⟨V⟩ l A₀ v η S κ I R)
    (H : Generic (levyCol l)) (hR : IsRealsOf (symReals H)) :
    IsGenOver.Data symFn (H.chkEmb A₀) (symReals H) (H.chkEmb v) (H.chkEmb (levyCol l).P)
      (H.chkEmb (levyCol l).R) H.gen (H.chkEmb (opair l (symD l))) (H.chkEmb S) (H.chkEmb κ)
        (H.chkEmb I) := by
  obtain ⟨⟨hκ, hωκ, hη, hωη⟩, ⟨rfl, rfl, -⟩, ⟨hP, hQ, hw, hN⟩, -, hM, hI⟩ := h
  refine data_chk H unifFn_symFn (hκ.1.1.1.mem hη) hωη hP hQ hw hκ hη hM hI hωκ hN (fun y hy => ?_)
    ?_ hR.isBase
  · have h1 := mem_Rl.1 (hR.1 y hy)
    rw [H.chkEmb.map_succ, H.chkEmb.map_omega]
    refine mem_Vs_succ_of_subset isOrd_omega fun z hz => ?_
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1.1 z hz)
    exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)
  · change symR (pfst (H.chkEmb (opair l (symD l)))) (psnd (H.chkEmb (opair l (symD l)))) H.gen = _
    rw [H.chkEmb.map_opair, pfst_opair, psnd_opair]; rfl

/-- The parameters of the comparison, `B = ℝ^#` and a sentence `z`, as one set `p`. -/
def SharpPack (B : ZModel.{u}) (l p : B) : Prop :=
  ∃ z b A₀ v η S κ I R, p = opair (opair (opair z b) (opair A₀ v))
    (opair (opair η S) (opair κ (opair I R))) ∧ SharpParam B l A₀ v η S κ I R ∧ IsSharp R b ∧
      z ∈ sentences R

theorem up_sharpPack : UP fun B (c : Fin 2 → B) => SharpPack B (c 0) (c 1) := by
  unfold SharpPack SharpParam IsInacc; prove_up

/-- The sharp of `R` exists, and it differs from the set in `p` in the sentence in `p`. -/
def SharpDiff (B : ZModel.{u}) (R p : B) : Prop :=
  ∃ T, IsSharp R T ∧ ¬ (pfst (pfst (pfst p)) ∈ psnd (pfst (pfst p)) ↔ pfst (pfst (pfst p)) ∈ T)

theorem up_sharpDiff : UP fun B (c : Fin 2 → B) => SharpDiff B (c 0) (c 1) := by
  unfold SharpDiff; prove_up

/-- **The comparison in a hull pair.** Let `ℝ*` be the set of the symmetric reals for a filter over
the collapse of `X`, and the set of the reals of the collapse of `Y`. The collapse of `X` contains a
true theory of remarkable indiscernibles, so its forcing extension computes the sharp of `ℝ*`
correctly. The collapse of `Y` maps `ℝ^#` to the sharp of `ℝ*`. So the two sharps contain the same
sentences of the collapse of `X`. -/
theorem not_sharpDiff {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N]
    {i : EndEmb A N} {δ l p : A} (P : HullPair i δ l) (hp : p ∈ P.X) (H : Generic (levyCol P.lX))
    (E : EndEmb H.Ext N) (hA : SharpPack ⟨A⟩ l p) (hN : SharpPack ⟨N⟩ (i l) (i p))
    (hE : ∀ a, E (H.chkEmb a) = P.cX a) (hE' : E (symReals H) = P.cY (Rl P.Y)) :
    ¬ SharpDiff ⟨H.Ext⟩ (symReals H) (H.chkEmb ⟨p, hp⟩) := by
  rintro ⟨T, hT, hdiff⟩
  -- the parameters in the three models
  obtain ⟨z, b, A₀, v, η, S, κ, I, R, hpX, hpar, hb, hz⟩ : SharpPack ⟨P.X⟩ P.lX ⟨p, hp⟩ :=
    (up_sharpPack.map_iff (Sub.inc P.X) ![P.lX, ⟨p, hp⟩]).1 hA
  obtain rfl : p = opair (opair (opair (z : A) b) (opair (A₀ : A) v))
      (opair (opair (η : A) S) (opair (κ : A) (opair (I : A) R))) :=
    (UP.map_iff (P := fun _ c => c 0 = opair (opair (opair (c 1) (c 2)) (opair (c 3) (c 4)))
      (opair (opair (c 5) (c 6)) (opair (c 7) (opair (c 8) (c 9))))) (by prove_up) (Sub.inc P.X)
        ![⟨p, hp⟩, z, b, A₀, v, η, S, κ, I, R]).2 hpX
  have hparA : SharpParam ⟨A⟩ l A₀ v η S κ I R :=
    (up_sharpParam.map_iff (Sub.inc P.X) ![P.lX, A₀, v, η, S, κ, I, R]).2 hpar
  have hbA : IsSharp (R : A) (b : A) :=
    (UP.map_iff (P := fun _ c => IsSharp (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![R, b]).2 hb
  obtain ⟨z', b', A₀', v', η', S', κ', I', R', hpN, hparN, hbN, -⟩ := hN
  simp only [i.map_opair, opair_inj] at hpN
  obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hpN
  have hD := hpar.data H hT.1
  obtain ⟨⟨hκA, -, hηA, hωη⟩, ⟨hA₀, hv, hR⟩, -, hSA, -, -⟩ := hparA
  obtain ⟨⟨hκN, hωN, hηN, hωηN⟩, ⟨hA₀N, hvN, hRN⟩, -, hSN, -, -⟩ := hparN
  have hηO := hκA.1.1.1.mem hηA
  have hηO' := hκN.1.1.1.mem hηN
  have hPB : IsPowBase (A₀ : A) v := hA₀ ▸ hv ▸ isPowBase_Vs hηO hωη
  have hPBN : IsPowBase (i A₀) (i v) := hA₀N ▸ hvN ▸ isPowBase_Vs hηO' hωηN
  have hnot : ∀ a : A, a ∈ (A₀ : A) → a ∉ (omega : A) := fun a ha =>
    (mem_sdiff.1 (hA₀ ▸ ha)).2
  -- the theory in the collapse of `X` is a true theory
  have h1 := P.isHull_x.isPowBase A₀.property hnot S.property hSA hPBN.isBase hSN v.property hPB
    hPBN
  have h2 := P.isHull_x.isEMTheory A₀.property hnot S.property hSA hPBN.isBase hSN h1.isBase
  -- the collapse of `Y` maps `ℝ^#` to a sharp
  have hRY : (Rl P.Y : A) = R := by
    rw [hR]; exact UT.map_eq (f := fun B _ => Rl B) (by prove_up) (Sub.inc P.Y) ![]
  have hYR : (⟨R, P.le R.property⟩ : P.Y) = Rl P.Y := Subtype.ext hRY.symm
  have hnotR : ∀ a : A, a ∈ (R : A) → a ∉ (omega : A) := hbA.1.isBase.notMem
  have h3 := P.isHull_y.isRealsOf (P.le R.property) hnotR (P.le b.property) hbA.2 hbN.1.isBase
    hbN.2 hbA.1 hbN.1
  have h4 := P.isHull_y.isEMTheory (P.le R.property) hnotR (P.le b.property) hbA.2 hbN.1.isBase
    hbN.2 h3.isBase
  have hER : E (symReals H) = P.cY ⟨R, P.le R.property⟩ := by rw [hE', hYR]
  -- the two sharps of `ℝ*` are equal
  have h5 := hD.isEMTheory_map E (by rw [hE, hE]; exact h1) (by rw [hE, hE]; exact h2)
    (hER ▸ h3.isBase) hκN (by
      rw [hE, P.cX_apply]
      have h6 : i A₀ ∈ Vs (i κ) := by
        rw [hA₀N]
        exact mem_Vs'.2 ⟨_, hκN.1.1.2.2 _ hηN, fun z hz => (mem_sdiff.1 hz).1⟩
      exact (mem_Vs hκN.1.1.1).2 ((isOrd_rk _).mem_of_subset_of_mem hκN.1.1.1 (rk_col_subset _ _)
        ((mem_Vs hκN.1.1.1).1 h6))) (by
      have h6 := ord_mem_Vs hκN.1.1 hκN.2.1
      exact isTrans_mem_Vs hκN.1.1 (fun x hx => mem_power.2 (mem_Rl.1 ((hER ▸ h3).1 x hx)).1)
        (power_mem_Vs hκN.1.1 (prod_mem_Vs hκN.1.1 h6 h6)))
  obtain rfl := sec7_unique hT (isSharp_iff.2 ⟨hT.1, hD.isEMTheory⟩)
  have h7 := sec7_unique (isSharp_iff.2 ⟨h3, h4⟩) (isSharp_iff.2 ⟨h3, hER ▸ h5⟩)
  -- the two collapses agree on the sentences of the collapse of `X`
  have h8 : P.cY (P.j z) = P.cX z := by
    refine map_sentence_eq (fun x hx => ?_) (?_ : z ∈ sentences (Rl P.X))
    · have hxA : (x : A) ∈ Vs (omega : A) :=
        (UP.map_iff (P := fun _ c => c 0 ∈ Vs omega) (by prove_up) (Sub.inc P.X) ![x]).2 hx
      rw [P.isHull_y.apply_eq_self (z := P.j x) hxA, P.isHull_x.apply_eq_self hxA]; rfl
    · exact hpar.2.1.2.2 ▸ hz
  refine hdiff ?_
  rw [show (⟨_, hp⟩ : P.X) = _ from hpX]
  simp only [H.chkEmb.map_opair, pfst_opair, psnd_opair, H.chkEmb.mem_iff]
  rw [← E.mem_iff, hE, ← h8, ← h7, P.cY.mem_iff, ← Sub.coe_mem, ← Sub.coe_mem]
  rfl

/-- **The sharp of the symmetric reals.** Let `κ` be an inaccessible cardinal above the supremum `λ`
of an increasing sequence of Woodin cardinals, such that the sets `V_{η+1} ∖ ω`, `η < κ`, have
theories of remarkable indiscernibles. Then the sharp of the set of the symmetric reals exists in
the extensions by `Col(ω, <λ)`, and it contains the same sentences of the ground model as `ℝ^#`. -/
theorem symSharp_of_isEMTheory [Countable V] {d κ : V} (hd : IsWoodinSeq d) (hκ : IsInacc κ)
    (hl : supSeq d ∈ κ)
    (hE : ∀ η, η ∈ κ → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) :
    SymSharp (supSeq d) := by
  intro B hB H
  obtain ⟨A₀, v, η, S, I, R, hpar⟩ := exists_sharpParam hκ hl hE
  have hrl := isRealsOf_symReals hd.2.1 hd.2.2 (fun ξ => hd.mem_supSeq) H
  refine ⟨_, isSharp_iff.2 ⟨hrl, (hpar.data H hrl).isEMTheory⟩, fun z hz => ?_⟩
  by_contra hcon
  obtain ⟨A, N, sA, sN, zA, zN, -, -, i, δ', l', p', P, hp, H₁, E, hQ, hE₁, hE₂, hΦ⟩ :=
    exists_hullPair_forced hd.2.1 hd.2.2 (fun ξ => hd.mem_supSeq) up_sharpDiff H
      (p := opair (opair (opair z B) (opair A₀ v)) (opair (opair η S) (opair κ (opair I R))))
      ⟨_, isSharp_iff.2 ⟨hrl, (hpar.data H hrl).isEMTheory⟩, by
        simp only [H.chkEmb.map_opair, pfst_opair, psnd_opair, H.chkEmb.mem_iff]; exact hcon⟩
  have hpack : SharpPack ⟨V⟩ (supSeq d) (opair (opair (opair z B) (opair A₀ v))
      (opair (opair η S) (opair κ (opair I R)))) :=
    ⟨z, B, A₀, v, η, S, κ, I, R, rfl, hpar, hpar.2.1.2.2 ▸ hB, hpar.2.1.2.2 ▸ hz⟩
  obtain ⟨h1, h2⟩ := hQ _ up_sharpPack
  exact not_sharpDiff P hp H₁ E (h1.2 hpack) (h2.2 hpack) hE₁ hE₂ hΦ

end Larson2012
