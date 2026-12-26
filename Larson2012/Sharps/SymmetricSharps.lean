module

public import Larson2012.HomogeneousSets.IntermediateTruth
public import Larson2012.Sharps.ForcedSharp
public import Larson2012.Sharps.HullSharps
public import Larson2012.Sharps.JonssonIndiscernibles
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.MappedSharps
public import Larson2012.Sharps.ReflectedHulls
public import Larson2012.Sharps.SharpsInExtensions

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
`A₀ = V_{η+1} ∖ ω` of constants, for an ordinal `η < κ` such that `V_{η+1}` contains the names for the
reals, the theory `S` for `A₀`, the indiscernibles `I` of its model `L_κ(A₀)`, and the set `R` of the
reals. -/
def SharpParam (B : ZModel.{u}) (l A₀ v η S κ I R : B) : Prop :=
  (IsInacc κ ∧ succ omega ∈ κ ∧ η ∈ κ ∧ omega ⊆ η) ∧ (A₀ = Vs (succ η) \ omega ∧ v = Vs η ∧ R = Rl B) ∧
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
  obtain ⟨η, hη, hωη, hX⟩ := exists_subset_Vs hL hω (union_mem_Vs hL (nmL_mem hκ.1 hP hsω)
    (union_mem_Vs hL (upair_mem_Vs hL hP (colR_mem_Vs hL hω hl)) (upair_mem_Vs hL hD hD)))
  have hηO := hL.1.mem hη
  have h1 : Vs η ⊆ Vs (succ η) := Vs_mono hηO hηO.succ fun z hz => mem_succ.2 (.inl hz)
  obtain ⟨S, hS⟩ := hE η hη hωη
  obtain ⟨β, I, hI, hot⟩ := hS.2 κ hL.1
  have hA : Vs (succ η) \ omega ∈ Vs κ :=
    mem_Vs'.2 ⟨_, hL.2.2 _ hη, fun z hz => (mem_sdiff.1 hz).1⟩
  obtain rfl := hI.height_eq (fun a ha => (mem_sdiff.1 ha).2) hκ.1.isCard (hκ.sizeLt_of_mem hA) hω hot
  exact ⟨_, _, η, S, I, _, ⟨hκ, hsω, hη, hωη⟩, ⟨rfl, rfl, rfl⟩, ⟨h1 _ (hX _ (by simp)),
    h1 _ (hX _ (by simp)), h1 _ (hX _ (by simp)), fun z hz => h1 _ (hX _ (by simp [hz]))⟩, hS, hI,
      hot⟩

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

/-- **The sharp of the symmetric reals.** Let `κ` be an inaccessible cardinal above the supremum `λ`
of an increasing sequence of Woodin cardinals, such that the sets `V_{η+1} ∖ ω`, `η < κ`, have
theories of remarkable indiscernibles. Then the sharp of the set of the symmetric reals exists in the
extensions by `Col(ω, <λ)`, and it contains the same sentences of the ground model as `ℝ^#`. -/
theorem symSharp_of_isEMTheory [Countable V] {d κ : V} (hd : IsWoodinSeq d) (hκ : IsInacc κ)
    (hl : supSeq d ∈ κ)
    (hE : ∀ η, η ∈ κ → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S) :
    SymSharp (supSeq d) := by
  intro B hB H
  obtain ⟨A₀, v, η, S, I, R, hpar⟩ := exists_sharpParam hκ hl hE
  have hrl := isRealsOf_symReals hd.2.1 hd.2.2 (fun ξ => mem_supSeq_iff hd) H
  refine ⟨_, isSharp_iff.2 ⟨hrl, (hpar.data H hrl).isEMTheory⟩, fun z hz => ?_⟩
  by_contra hcon
  sorry

end Larson2012
