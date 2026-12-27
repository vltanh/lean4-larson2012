module

public import Larson2012.Sharps.JonssonIndiscernibles
public import Larson2012.Sharps.SharpTransfer
public import Larson2012.Sharps.LimitCollapse
public import Larson2012.Sharps.SmallForcingWoodin
public import Larson2012.Sharps.ChainExtensions
public import Larson2012.CompletelyJonsson.WoodinLimit
public import Larson2012.Sharps.Basic

/-!
# The sharp of the reals of the limit model

* `map_sentence_eq`: the collapse of an elementary extension of `V` in a larger model fixes the
  sentences of the language of `ℝ^#`.
* `codeSet_iff_of_sameReal`: two theories with the same image in a larger model have the same codes.
* `exists_isSharp_of_isWoodin`: below a Woodin cardinal, sets of reals of small extensions have
  sharps.
* `LimitSharpEq`: the sharp of the reals in the limit model is the true one.
* `limitSharpEq_of_isWoodin`: this holds for a Woodin cardinal `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Larson2012

variable {V W N U : Type u} [L.Structure V] [L.Structure W] [L.Structure N]
  [L.Structure U] [IsZFC V] [IsZF W] [IsZF N] {j : V ↪ₑ[L] N}

section Values

variable [IsZF U] {i : EndEmb V U} {σ : EndEmb N U}

/-- Suppose that `σ(j(x)) = i(x)` for a set `x`, for its elements, and for the values of a function
`f` on `x`. Then `σ(j(f)) = i(f)`. -/
theorem map_eq_of_isFn {f x : V} (hf : IsFn f x) (hx : σ (j x) = i x)
    (h1 : ∀ y, y ∈ x → σ (j y) = i y ∧ σ (j (app f y)) = i (app f y)) : σ (j f) = i f := by
  have h2 : IsFn (σ (j f)) (i x) := by
    rw [← hx, σ.isFn_iff]
    exact (UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) j ![f, x]).2 hf
  refine h2.ext (i.isFn_iff.2 hf) (i.forall_mem.2 fun y hy => ?_)
  obtain ⟨h3, h4⟩ := h1 y hy
  have h5 : app (j f) (j y) = j (app f y) :=
    (UP.map_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) j ![f, y, app f y]).2 rfl
  rw [← h3, ← σ.map_app, h5, h4, h3, ← i.map_app]

/-- A real `r'` of `N` that is the real `r` is mapped to `r`. -/
theorem SameReal.map_eq (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x) {r : U} {r' : N}
    (h : SameReal i j r r') : σ r' = r := by
  have h1 := mem_Rl.1 (σ.mem_Rl_iff.2 h.2.1)
  have hω : ∀ n, n ∈ (omega : V) → σ (j n) = i n := fun n hn => hσ n (ord_mem_Vs isLim_omega hn)
  refine h1.isFn.ext (mem_Rl.1 h.1).isFn fun n' hn' => ?_
  rw [← i.map_omega] at hn'
  obtain ⟨n, hn, rfl⟩ := i.mem_map.1 hn'
  have h2 := h1.app_mem (i.map_omega ▸ i.mem_iff.2 hn)
  rw [← i.map_omega] at h2
  obtain ⟨m, hm, h3⟩ := i.mem_map.1 h2
  rw [h3]
  refine ((h.2.2 n m hn hm).2 (σ.inj ?_)).symm
  rw [σ.map_app, hω n hn, hω m hm, h3]

theorem map_omega_eq : σ (j omega) = i omega := by
  rw [i.map_omega, ← σ.map_omega]
  exact congrArg σ ((UP.map_iff (P := fun _ c => c 0 = omega) (by prove_up) j ![omega]).2 rfl)

variable (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x)
include hσ

theorem map_real_eq {r : V} (hr : r ∈ Rl V) : σ (j r) = i r :=
  map_eq_of_isFn (mem_Rl.1 hr).isFn map_omega_eq fun n hn =>
    ⟨hσ n (ord_mem_Vs isLim_omega hn), hσ _ (ord_mem_Vs isLim_omega ((mem_Rl.1 hr).app_mem hn))⟩

/-- The sentences of the language of `ℝ^#` of `V` are fixed. -/
theorem map_sentence_eq {z : V} (hz : z ∈ sentences (Rl V)) : σ (j z) = i z := by
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hp
  have h2 : j (opair c p) = opair (j c) (j p) :=
    (UP.map_iff (P := fun _ c => c 2 = opair (c 0) (c 1)) (by prove_up) j ![c, p, opair c p]).2 rfl
  rw [h2, σ.map_opair, i.map_opair, hσ c hc, map_eq_of_isFn h1.isFn
    (hσ n (ord_mem_Vs isLim_omega hn)) fun k hk => ⟨hσ k (ord_mem_Vs isLim_omega
      (isOrd_omega.trans hk hn)), ?_⟩]
  exact (mem_union.1 (h1.app_mem hk)).elim (map_real_eq hσ) fun h3 =>
    hσ _ (ord_mem_Vs isLim_omega h3)

/-- An enumeration of the hereditarily finite sets is fixed. -/
theorem map_enumHF_eq {u : V} (hu : IsEnumHF u) : σ (j u) = i u :=
  map_eq_of_isFn hu.1.isFn map_omega_eq fun n hn =>
    ⟨hσ n (ord_mem_Vs isLim_omega hn), hσ _ (hu.1.app_mem hn)⟩

end Values

/-- If the reals of `N` are the elements of the set `R` of `W`, then `Rl N` and `R` have the same
image in `U`. -/
theorem map_Rl_eq_of_sameReal [IsZF U] {i : EndEmb V U} {σ : EndEmb N U} {R : U}
    (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x) (h1 : ∀ r, r ∈ R → ∃ r', SameReal i j r r')
    (h2 : ∀ r', r' ∈ Rl N → ∃ r, r ∈ R ∧ SameReal i j r r') : σ (Rl N) = R := ext fun r => by
  rw [σ.mem_map]
  constructor
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨r, hr, h4⟩ := h2 r' hr'
    rwa [h4.map_eq hσ]
  · intro hr
    obtain ⟨r', h4⟩ := h1 r hr
    exact ⟨r', h4.2.1, (h4.map_eq hσ).symm⟩

/-- Two sharps with the same image in `U`, as sets of reals. -/
theorem codeSet_iff_of_sameReal [IsZF U] {i : EndEmb V U} {σ : EndEmb N U} {e : EndEmb W U}
    (hσ : ∀ x, x ∈ Vs (omega : V) → σ (j x) = i x) {B : W} {B' : N} (hB : e B = σ B') {u : V}
    (hu : IsEnumHF u) {u' : W} (hu' : e u' = i u) {r : W} {r' : N}
    (hr : SameReal i j (e r) r') : r ∈ codeSet u' B ↔ r' ∈ codeSet (j u) B' := by
  rw [← e.mem_codeSet_iff, ← σ.mem_codeSet_iff, hr.map_eq hσ, hB, hu', map_enumHF_eq hσ hu]

/-! ### Existence of the sharp in small extensions -/

section Existence

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Sharps in small extensions.** If `α` is a Woodin cardinal, then every set of reals of an
extension of `V` by a partial order of `V_α` that contains the reals of `L(A)` has a sharp in this
extension, because `α` remains a Woodin cardinal and there are measurable cardinals below it. -/
theorem exists_isSharp_of_isWoodin {α : V} (hα : IsWoodin α) {ℙ : ForcingNotion V} (G : Generic ℙ)
    (hP : ℙ.P ∈ Vs α) (hR : ℙ.R ∈ Vs α) {A : G.Ext} (hA : IsRealsOf A) : ∃ B, IsSharp A B := by
  have h1 := isWoodin_chk G hα hP hR
  obtain ⟨κ, -, -, h2⟩ := h1.exists_isMeasurable (empty_mem_lim h1.1.isLim)
  exact exists_isSharp_of_isComplJonsson (theorem2_4 h2).1 hA

/-- **`(ℝ^#)^N = (ℝ^N)^#`** for the limit models `N` of the generic filter `G`. Let `V[H]` be a
transitive class of `V[G][K]`, for a generic filter `H` on `Col(ω, <λ)`, and `R` a set of `V[H]`
with the same reals as `N`. Then `R` has a sharp in `V[H]`, and `(ℝ^#)^N` is this sharp: the two
sets contain the same sentences of `V`, and the same reals code elements of them. -/
def LimitSharpEq {α : V} {h : Suits none α} (d : V) (G : Generic (towF none α h)) : Prop :=
  ∀ {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
    {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
    [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N},
    IsLimModel G h' G' N jN k → ∀ {ℚ : ForcingNotion G.Ext} (K : Generic ℚ)
      (H : Generic (levyCol (supSeq d))) (e : EndEmb H.Ext K.Ext) {R : H.Ext},
      (∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x)) →
      (∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') →
      (∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r') →
      ∀ {B₀ : V}, IsSharp (Rl V) B₀ → ∃ B : H.Ext, IsSharp R B ∧
        (∀ z, z ∈ sentences (Rl V) → (H.chkEmb z ∈ B ↔ z ∈ B₀)) ∧
        ∀ u, IsEnumHF u → ∀ r r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN (e r) r' →
          (r ∈ codeSet (H.chkEmb u) B ↔ r' ∈ codeSet (jN u) (jN B₀))

/-- **The sharp of the reals of the limit model** for a Woodin cardinal `α`. The limit model and
`V[H]` contain all ordinals, so both sharps are `R^#` in `V[G][K]`. -/
theorem limitSharpEq_of_isWoodin {d α : V} (hW : IsWoodin α) (hd : IsWoodinSeq d)
    (hα : supSeq d ∈ α) {h : Suits none α} (G : Generic (towF none α h)) : LimitSharpEq d G := by
  intro h' G' N _ _ jN k hN ℚ K H e R he h1 h2 B₀ hB₀
  obtain ⟨-, π, hπ, -⟩ := corollary3_11 hW G
  obtain ⟨σ₀, h3, h4⟩ := hN.exists_collapse hd hπ
  let i : EndEmb V K.Ext := K.chkEmb.comp G.chkEmb
  let σ : EndEmb N K.Ext := K.chkEmb.comp σ₀
  have hσ : ∀ x, x ∈ Vs (omega : V) → σ (jN x) = i x := fun x hx => congrArg K.chkEmb (h3 x hx)
  have hO : ∀ β : K.Ext, IsOrd β → ∃ γ, IsOrd γ ∧ i γ = β := fun β hβ => by
    obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
    obtain ⟨γ, rfl⟩ := G.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
    exact ⟨γ, G.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ), rfl⟩
  have he' : ∀ β : K.Ext, IsOrd β → ∃ γ, e γ = β := fun β hβ => by
    obtain ⟨γ, -, rfl⟩ := hO β hβ
    exact ⟨_, he γ⟩
  have hσ' : ∀ β : K.Ext, IsOrd β → ∃ γ, σ γ = β := fun β hβ => by
    obtain ⟨γ, hγ, rfl⟩ := hO β hβ
    obtain ⟨x, hx⟩ := σ₀.exists_eq' _ _
      (h4 _ hγ.succ _ (G.chkEmb.mem_iff.2 (mem_succ.2 (.inr rfl))))
    exact ⟨x, congrArg K.chkEmb hx.symm⟩
  have hR : σ (Rl N) = e R := map_Rl_eq_of_sameReal (i := i) hσ h1 h2
  -- the two sharps
  have hRr : IsRealsOf R := (e.isRealsOf_iff he').1
    (hR ▸ (σ.isRealsOf_iff hσ').2 ⟨Subset.refl _, fun r hr _ => hr⟩)
  have h5 := levyCol_mem_Vs hW.1.isLim hW.1.2.1 hα
  obtain ⟨B, hB⟩ := exists_isSharp_of_isWoodin hW H h5.1 h5.2 hRr
  have hB' : IsSharp (Rl N) (jN B₀) :=
    (UP.map_iff (P := fun A c => IsSharp (Rl A) (c 0)) (by prove_up) jN ![B₀]).2 hB₀
  have hBB : e B = σ (jN B₀) := sec7_unique (e.isSharp_map he' hB) (hR ▸ σ.isSharp_map hσ' hB')
  refine ⟨B, hB, fun z hz => ?_, fun u hu r r' hr =>
    codeSet_iff_of_sameReal (i := i) hσ hBB hu (he u) hr⟩
  rw [← e.mem_iff, he, hBB, show K.chkEmb (G.chkEmb z) = i z from rfl,
    ← map_sentence_eq (i := i) hσ hz, σ.mem_iff]
  exact UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) jN ![z, B₀]

end Existence

end Larson2012
