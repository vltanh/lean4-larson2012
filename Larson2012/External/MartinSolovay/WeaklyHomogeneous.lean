module

public import Larson2012.Basic.SetTheory.OrdinalTrees
public import Larson2012.Basic.SetTheory.PairedSequences
public import Larson2012.Basic.HomogeneousSets.Bridges

/-!
# Weakly homogeneously Suslin sets are universally Baire (Martin and Solovay)

Source: D. A. Martin and R. M. Solovay, *A basis theorem for `Σ¹₃` sets of reals*, Annals of
Mathematics 89 (1969), in the form for weakly homogeneous trees.

Let `T` be a tree on `(ω × ω) × Z` with `κ`-complete measures `μ_w` on the sections of `T`
(`IsWTree κ Z T μ`), and let `A` be the set of the reals `x` such that the pair `(x, y)` is in the
projection of `T` for some real `y` (`wSet T Z`). For a partial order `ℙ ∈ V_κ`, the following trees
project to `A` and to its complement, and they project to complements in every extension by `ℙ`
(`IsWTree.isCompl`).

* `fstTree Z T` searches for `x`, `y` and a branch of `T` over `(x, y)`.
* `sndTree Z μ ν χ` searches for `x` and functions `h_t : Z^{<ω} → χ`, for `t ∈ ω^{<ω}`, such that
  `h_{t'}(u) < h_t(u ↾ n)` for almost all `u ∈ Z^{n + 1}`, if `t'` has length `n + 1`, `t = t' ↾ n`
  and the measures along `(x ↾ (n + 1), t')` project to each other.

Let `x` be a real of `V[G]` that is not in the projection of the first tree. The tree of the pairs
`(t, u)` with `((x ↾ n, t), u) ∈ T` is wellfounded. For a fixed `t`, its rank function agrees with a
function of `V` on a set of the measure at `(x ↾ n, t)`, since `ℙ` is small. These functions are a
branch of the second tree.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ Z T μ ν χ x : V}

/-- `T` is a tree on `(ω × ω) × Z`, and `μ_w` is a `κ`-complete ultrafilter on `Z^{|w|}` for each
`w ∈ (ω × ω)^{<ω}`. The measures along the nodes of `T` project to each other, the sections of `T`
at the other sequences `w` with this property belong to `μ_w`, and the measures along the elements
of the projection of `T` are countably complete towers. -/
structure IsWTree (κ Z T μ : V) : Prop where
  tree : ∀ s u, opair s u ∈ T →
    ∃ k, k ∈ (omega : V) ∧ IsFunc s k (prod omega omega) ∧ IsFunc u k Z
  restr : ∀ s u k, opair s u ∈ T → k ∈ (omega : V) → opair (rst s k) (rst u k) ∈ T
  uf : ∀ s, s ∈ FinSeq (prod (omega : V) omega) → IsComplUF (app μ s) κ (funcs (dom s) Z)
  large : ∀ s, s ∈ FinSeq (prod (omega : V) omega) → Cohr Z μ s →
    sep (funcs (dom s) Z) (fun u => opair s u ∈ T) ∈ app μ s

/-- The set of the reals `x` such that `(x, y)` is in the projection of `T` for some real `y`. -/
noncomputable def wSet (T Z : V) : V :=
  sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ zp x y ∈ projM T (prod omega omega) Z

/-- The condition of the first tree: `t` consists of a sequence of numbers and a sequence in `Z`,
and `T` contains the node that they form with `s`. -/
def CondF (T _k s t : V) : Prop := opair (zp s (fsq t)) (snq t) ∈ T

@[defn] protected theorem DP.condF {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (_h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => CondF (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold Larson2012.CondF; prove_def

/-- The tree of the attempts to build a real `x`, a real `y` and a branch of `T` over `(x, y)`. -/
noncomputable def fstTree (Z T : V) : V := iniTree (prod omega Z) (CondF T)

/-- The condition of the second tree: the functions `t(m)` decrease along the extension of the
finite sequences `ν(m)`, almost everywhere for the measures that project to each other. -/
def CondS (Z μ ν k s t : V) : Prop := ∀ m m' n, m ∈ succ k → m' ∈ succ k → n ∈ succ k →
  app ν m' ∈ funcs (succ n) omega → app ν m = rst (app ν m') n →
    Cohr Z μ (zp (rst s (succ n)) (app ν m')) →
      sep (funcs (succ n) Z) (fun u => app (app t m') u ∈ app (app t m) (rst u n)) ∈
        app μ (zp (rst s (succ n)) (app ν m'))

@[defn] protected theorem DP.condS {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => CondS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold Larson2012.CondS; prove_def

/-- The tree of the attempts to build a real `x` and functions that decrease almost everywhere. -/
noncomputable def sndTree (Z μ ν χ : V) : V := iniTree (funcs (FinSeq Z) χ) (CondS Z μ ν)

theorem isTreeOn_fstTree : IsTreeOn (fstTree Z T) (prod omega Z) := isTreeOn_iniTree (by prove_def)

theorem isTreeOn_sndTree : IsTreeOn (sndTree Z μ ν χ) (funcs (FinSeq Z) χ) :=
  isTreeOn_iniTree (by prove_def)

/-- The projection of the first tree is contained in `wSet T Z`. -/
theorem IsWTree.mem_wSet (h : IsWTree κ Z T μ) (hx : x ∈ proj (fstTree Z T) (prod omega Z)) :
    x ∈ wSet T Z := by
  have hx' := (mem_proj.1 hx).1
  obtain ⟨w, hw, h1⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  have hy := isFunc_fsq hw
  have hg := isFunc_snq hw
  refine (mem_sep).2 ⟨mem_Rl.2 hx', fsq w, mem_Rl.2 hy, (mem_sep).2
    ⟨mem_funcs.2 (isFunc_zp_prod hx' hy), snq w, hg, fun k hk => ?_⟩⟩
  have hk' := mem_omega_subset (succ_mem_omega hk)
  have h2 := h1 k hk
  unfold CondF at h2
  rw [← rst_fsq hw hk', ← rst_snq hw hk', ← rst_zp_of_subset hx' hy hk'] at h2
  have h3 := h.restr _ _ k h2 hk
  have h4 : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  rwa [rst_rst h4, rst_rst h4] at h3

/-- In an outer model, a branch of `T` over `(x, y)` puts `x` in the projection of the first
tree. -/
theorem mem_proj_fstTree {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U) {x y g : U}
    (hx : IsFunc x omega omega) (hy : IsFunc y omega omega) (hg : IsFunc g omega (e Z))
    (h : ∀ k, k ∈ (omega : U) → opair (rst (zp x y) k) (rst g k) ∈ e T) :
    x ∈ proj (e (fstTree Z T)) (e (prod omega Z)) := by
  have hw : IsFunc (zp y g) omega (e (prod omega Z)) := by
    rw [e.map_prod, e.map_omega]; exact isFunc_zp_prod hy hg
  refine e.mem_proj_iniTree (by prove_def) hx hw fun k s t hk _ _ hs ht => ?_
  have hk' := e.mem_omega_iff.2 (succ_mem_omega hk)
  have hk'' := mem_omega_subset hk'
  unfold CondF
  rw [← e.mem_iff, e.map_opair, e.map_zp, e.map_fsq', e.map_snq', hs, ht,
    ← rst_fsq (isFunc_zp_prod hy hg) hk'', ← rst_snq (isFunc_zp_prod hy hg) hk'', fsq_zp hy hg,
    snq_zp hy hg, ← rst_zp_of_subset hx hy hk'']
  exact h _ hk'

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Z T μ ν χ x : V}

/-- The projection of the second tree is disjoint from the set of the reals `x` for which the
measures along some `(x, y)` are a countably complete tower. -/
theorem IsWTree.not_ctblComplete (h : IsWTree κ Z T μ) (hω : omega ⊆ κ)
    (hν : ∀ t, t ∈ FinSeq (omega : V) → ∃ m, m ∈ (omega : V) ∧ app ν m = t)
    (hx : x ∈ proj (sndTree Z μ ν χ) (funcs (FinSeq Z) χ)) {y : V} (hy : IsFunc y omega omega)
    (h1 : IsMeasTower Z (lam omega fun i => app μ (rst (zp x y) i))) :
    ¬ CtblComplete Z (lam omega fun i => app μ (rst (zp x y) i)) := fun hc => by
  have hx' := (mem_proj.1 hx).1
  obtain ⟨f, hf, h2⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  have hz := isFunc_zp_prod hx' hy
  have hU : ∀ s, s ∈ FinSeq (prod (omega : V) omega) →
      IsComplUF (app μ s) omega (funcs (dom s) Z) :=
    fun s hs => (h.uf s hs).of_subset hω
  have h3 := (isMeasTower_iff_cohr hz hU).1 h1
  -- the indices of the restrictions of `y`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun n m => m ∈ (omega : V) ∧ app ν m = rst y n) omega
    fun n hn => hν _ (hy.rst_mem_FinSeq hn)
  have key : ∀ n, n ∈ (omega : V) → sep (funcs (succ n) Z)
      (fun u => app (app f (app g (succ n))) u ∈ app (app f (app g n)) (rst u n)) ∈
        app μ (rst (zp x y) (succ n)) := fun n hn => by
    have hn' := succ_mem_omega hn
    obtain ⟨k₁, hk₁, h4, h5⟩ := exists_omega_max (hg n hn).1 (hg _ hn').1
    obtain ⟨k, hk, h6, h7⟩ := exists_omega_max hk₁ hn
    have h4' : app g n ∈ succ k := ((isOrd_of_mem_omega (hg n hn).1).mem_succ_iff
      (isOrd_of_mem_omega hk)).2 (Subset.trans h4 h6)
    have h5' : app g (succ n) ∈ succ k := mem_succ.2 (.inl (h6 _ h5))
    have h8 := h2 k hk (app g n) (app g (succ n)) n h4' h5' (mem_succ.2 (.inl h7))
    have hnk : succ n ⊆ succ k :=
      succ_subset_of_mem (succ_mem_omega hk) (mem_succ.2 (.inl h7))
    rw [(hg _ hn').2, (hg n hn).2, rst_rst hnk, rst_rst fun z hz => mem_succ.2 (.inl hz),
      hf.app_rst (mem_omega_subset (succ_mem_omega hk)) h4',
      hf.app_rst (mem_omega_subset (succ_mem_omega hk)) h5',
      ← rst_zp_of_subset hx' hy (mem_omega_subset hn')] at h8
    exact h8 (mem_funcs.2 (hy.rst (mem_omega_subset hn'))) rfl (h3 _ hn')
  obtain ⟨σ, hσ, h4⟩ := hc.exists_thread (R := fun k u => ∀ n, n ∈ k → k = succ n →
      app (app f (app g (succ n))) u ∈ app (app f (app g n)) (rst u n)) fun k hk => by
    rw [app_lam hk]
    have h5 := hU _ (hz.rst_mem_FinSeq hk)
    rw [(hz.rst (mem_omega_subset hk)).dom_eq] at h5
    rcases omega_cases hk with rfl | ⟨n, hn, rfl⟩
    · exact h5.ae_of_forall fun u _ n hn => (notMem_empty n hn).elim
    · refine h5.ae_mono (key n hn) fun u _ h6 m _ hm => ?_
      obtain rfl := succ_inj hm
      exact h6
  refine not_descending_from (F := fun n => app (app f (app g n)) (rst σ n)) (by prove_def)
    empty_mem_omega fun n hn _ => ?_
  have h5 := h4 _ (succ_mem_omega hn) n (by simp) rfl
  rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h5

/-- **The second tree in a small extension.** A real of `V[G]` that is not in the projection of the
first tree is in the projection of the second tree. -/
theorem IsWTree.mem_proj_sndTree {ℙ : ForcingNotion V} (G : Generic ℙ) (h : IsWTree κ Z T μ)
    (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) (hχ : SmallCard χ)
    (hZχ : SizeLt (FinSeq (prod omega Z)) χ) (hPχ : SizeLt ℙ.P χ)
    (hν : IsFunc ν omega (FinSeq omega)) {x : G.Ext} (hx : IsFunc x omega omega)
    (hxT : x ∉ proj (G.chkEmb (fstTree Z T)) (G.chkEmb (prod omega Z))) :
    x ∈ proj (G.chkEmb (sndTree Z μ ν χ)) (G.chkEmb (funcs (FinSeq Z) χ)) := by
  let i := G.chkEmb
  have hωκ : omega ⊆ κ := hκ.1.1 _ hω
  have hχ' := G.smallCard_chk hχ hPχ
  let X : V := FinSeq (prod omega Z)
  -- the ranks in the section of `T` over `x`
  let B : G.Ext := lam omega fun n => sep (i X) fun w => dom w = n ∧
    opair (zp (rst x n) (fsq w)) (snq w) ∈ i T
  have hB : ∀ n, n ∈ (omega : G.Ext) → ∀ w, w ∈ app B n ↔ w ∈ i X ∧ dom w = n ∧
      opair (zp (rst x n) (fsq w)) (snq w) ∈ i T := fun n hn w => by
    rw [show app B n = _ from app_lam hn, mem_sep]
  have hX : ∀ w, w ∈ i X ↔ w ∈ FinSeq (prod omega (i Z)) := fun w => by
    rw [show i X = _ from i.map_FinSeq _, i.map_prod, i.map_omega]
  have hnt : ¬ Thr B := by
    rintro ⟨t, ht, m, hm, h1⟩
    have h2 : ∀ N, N ∈ (omega : G.Ext) → m ⊆ N → IsFunc (rst t N) N (prod omega (i Z)) ∧
        opair (zp (rst x N) (fsq (rst t N))) (snq (rst t N)) ∈ i T := fun N hN hmN => by
      obtain ⟨h3, h4, h5⟩ := (hB N hN _).1 (h1 N hN hmN)
      obtain ⟨k, -, h6⟩ := mem_FinSeq.1 ((hX _).1 h3)
      rw [h6.dom_eq] at h4
      exact ⟨h4 ▸ h6, h5⟩
    have ht' : IsFunc t omega (prod omega (i Z)) := ht.isFunc fun k hk => by
      obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
      rw [← ht.app_rst (mem_omega_subset hN) hkN]
      exact (h2 N hN hmN).1.app_mem hkN
    have hy := isFunc_fsq ht'
    refine hxT (mem_proj_fstTree i hx hy (isFunc_snq ht') fun k hk => ?_)
    obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
    have h3 := (h2 N hN hmN).2
    have hN' := mem_omega_subset hN
    rw [← rst_fsq ht' hN', ← rst_snq ht' hN', ← rst_zp_of_subset hx hy hN'] at h3
    obtain ⟨s, u, hsu, h4, h5⟩ := i.opair_mem.1 h3
    obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
    have h6 := (isOrd_of_mem_omega hN).1 _ hkN
    rw [← rst_rst h6, ← rst_rst h6 (f := snq t), h4, h5, ← i.map_rst, ← i.map_rst,
      ← i.map_opair, i.mem_iff]
    exact h.restr _ _ _ hsu hk'
  obtain ⟨c, -, hc, hc'⟩ := exists_rank (Y := i X) hnt
  have hS : SizeLt (prod omega (i X)) (i χ) := by
    refine SmallCard.prod hχ' hχ'.omega_lt ?_
    obtain ⟨β, hβ, h1⟩ := hZχ
    exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩
  have hrk : ∀ n w, n ∈ (omega : G.Ext) → w ∈ i X → rk (app c (opair n w)) ∈ i χ :=
    fun n w hn hw => (mem_Vs hχ'.isOrd).1 (rank_mem_Vs hχ' hS hc _ (opair_mem_prod.2 ⟨hn, hw⟩))
  have hχ0 : ∅ ∈ χ := hχ.isOrd.trans empty_mem_omega hχ.2.1
  -- functions of the ground model
  obtain ⟨Φ, hΦf, hΦ⟩ := exists_fn (R := fun m f => f ∈ i (funcs (FinSeq Z) χ) ∧
      ∃ W, W ∈ app (i μ) (zp (rst x (dom (app (i ν) m))) (app (i ν) m)) ∧
        ∀ u, u ∈ W → app f u = rk (app c (opair (dom (app (i ν) m)) (zp (app (i ν) m) u))))
      omega fun m hm => by
    obtain ⟨m, hm', rfl⟩ := i.exists_omega hm
    obtain ⟨n, hn, ht⟩ := mem_FinSeq.1 (hν.app_mem hm')
    have hn' := i.mem_omega_iff.2 hn
    obtain ⟨s, hs, h1⟩ := i.exists_fin_func hn (Y := omega) (t := rst x (i n))
      (by rw [i.map_omega]; exact hx.rst (mem_omega_subset hn'))
    rw [← i.map_app, ← i.map_dom, ht.dom_eq, h1, ← i.map_zp, ← i.map_app]
    have hst := isFunc_zp_prod hs ht
    have hU := h.uf _ (mem_FinSeq.2 ⟨n, hn, hst⟩)
    rw [hst.dom_eq] at hU
    have huX : ∀ u, u ∈ funcs n Z → zp (app ν m) u ∈ X := fun u hu =>
      mem_FinSeq.2 ⟨n, hn, isFunc_zp_prod ht (mem_funcs.1 hu)⟩
    have h2 : ∀ u, u ∈ funcs n Z → ∃ v, v ∈ χ ∧
        rk (app c (opair (i n) (zp (i (app ν m)) (i u)))) = i v := fun u hu => by
      rw [← i.map_zp]; exact i.mem_map.1 (hrk _ _ hn' (i.mem_iff.2 (huX u hu)))
    obtain ⟨W, f', hW, h3⟩ := G.exists_mem_agree_on hκ hP (hU.isCM hκ.1 hωκ)
      (f := lam (i (funcs n Z)) fun u => rk (app c (opair (i n) (zp (i (app ν m)) u))))
      fun u hu => by
        rw [app_lam (i.mem_iff.2 hu)]
        obtain ⟨v, -, h3⟩ := h2 u hu
        exact ⟨v, h3⟩
    have hWs := hU.subset W hW
    have h4 : ∀ u, u ∈ W → rk (app c (opair (i n) (zp (i (app ν m)) (i u)))) = i (app f' u) :=
      fun u hu => by rw [← h3 u hu, app_lam (i.mem_iff.2 (hWs u hu))]
    obtain ⟨φ, hφ, h5⟩ := exists_fn (R := fun u v => v ∈ χ ∧ (u ∈ W → v = app f' u)) (FinSeq Z)
      fun u _ => by
        by_cases hu : u ∈ W
        · obtain ⟨v, hv, h5⟩ := h2 u (hWs u hu)
          rw [h4 u hu, i.eq_iff] at h5
          exact ⟨v, hv, fun _ => h5.symm⟩
        · exact ⟨∅, hχ0, fun h => (hu h).elim⟩
    refine ⟨i φ, i.mem_iff.2 (mem_funcs.2 (hφ.isFunc fun u hu => (h5 u hu).1)), i W,
      i.mem_iff.2 hW, i.forall_mem.2 fun u hu => ?_⟩
    rw [← i.map_app, h4 u hu,
      (h5 u (mem_FinSeq.2 ⟨n, hn, mem_funcs.1 (hWs u hu)⟩)).2 hu]
  refine i.mem_proj_iniTree (by prove_def) hx (hΦf.isFunc fun m hm => (hΦ m hm).1)
    fun k s t hk hs ht hsx hty m m' n hm hm' hn h1 h2 h3 => ?_
  have hΦ' : IsFunc Φ omega (i (funcs (FinSeq Z) χ)) := hΦf.isFunc fun m hm => (hΦ m hm).1
  have hk' := succ_mem_omega hk
  have hki := mem_omega_subset (i.mem_omega_iff.2 hk')
  have hkω := mem_omega_subset hk'
  have hnω := hkω n hn
  have hnω' := succ_mem_omega hnω
  have hnk : succ n ⊆ succ k := succ_subset_of_mem hk' hn
  have hnn : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  have hv : ∀ l, l ∈ succ k → i (app t l) = app Φ (i l) := fun l hl => by
    rw [i.map_app, hty, hΦ'.app_rst hki (i.mem_iff.2 hl)]
  have hxs : ∀ l, l ⊆ succ k → rst x (i l) = i (rst s l) := fun l hl => by
    rw [i.map_rst, hsx, rst_rst (i.subset_iff.2 hl)]
  have hb := mem_funcs.1 h1
  have ha := hs.rst hnk
  have hw := isFunc_zp_prod ha hb
  have hbn := hb.rst hnn
  have hwF := mem_FinSeq.2 ⟨_, hnω', hw⟩
  -- the two large sets
  obtain ⟨-, W₁, hW₁, h4⟩ := hΦ _ (i.mem_omega_iff.2 (hkω m hm))
  obtain ⟨-, W₂, hW₂, h5⟩ := hΦ _ (i.mem_omega_iff.2 (hkω m' hm'))
  rw [← i.map_app, h2, ← i.map_dom, hbn.dom_eq] at hW₁ h4
  rw [← i.map_app, ← i.map_dom, hb.dom_eq] at hW₂ h5
  rw [hxs n (Subset.trans hnn hnk), ← i.map_zp, ← i.map_app] at hW₁
  rw [hxs _ hnk, ← i.map_zp, ← i.map_app] at hW₂
  obtain ⟨W₁, hW₁', rfl⟩ := i.mem_map.1 hW₁
  obtain ⟨W₂, hW₂', rfl⟩ := i.mem_map.1 hW₂
  have h6 : zp (rst s n) (rst (app ν m') n) = rst (zp (rst s (succ n)) (app ν m')) n := by
    rw [rst_zp_of_subset ha hb hnn, rst_rst hnn]
  rw [h6] at hW₁'
  have hU := h.uf _ hwF
  have hL := h.large _ hwF h3
  have hdw := hw.dom_eq
  have hW₁s : W₁ ⊆ funcs n Z := by
    have h7 := (h.uf _ (mem_FinSeq.2 ⟨n, hnω, hw.rst hnn⟩)).subset _ hW₁'
    rwa [(hw.rst hnn).dom_eq] at h7
  have hLift := h3.lift (by rw [hdw]; exact hw)
    (by rw [hdw]; exact mem_succ.2 (.inl (by simp))) hW₁s hW₁'
  rw [hdw] at hU hL hLift
  have hW₂s := hU.subset _ hW₂'
  have hW₂'' : sep (funcs (succ n) Z) (fun u => u ∈ W₂) ∈ app μ (zp (rst s (succ n)) (app ν m')) :=
    hU.mono _ _ hW₂' (fun u hu => (mem_sep).2 ⟨hW₂s u hu, hu⟩) fun u hu => ((mem_sep).1 hu).1
  refine hU.ae_mono (hU.ae_and hωκ (hU.ae_and hωκ hW₂'' hLift) hL) fun u hu ⟨⟨hu2, hu1⟩, huT⟩ => ?_
  have hu' := mem_funcs.1 hu
  rw [← i.mem_iff, i.map_app _ u, i.map_app _ (rst u n), hv _ hm, hv _ hm', h4 _ (i.mem_iff.2 hu1),
    h5 _ (i.mem_iff.2 hu2)]
  have hzu := isFunc_zp_prod hb hu'
  have h7 : zp (rst (app ν m') n) (rst u n) = rst (zp (app ν m') u) n :=
    (rst_zp_of_subset hb hu' hnn).symm
  have h8 := i.mem_iff.2 huT
  have h9 := i.mem_iff.2 (h.restr _ _ _ huT hnω)
  rw [i.map_opair] at h8 h9
  rw [← i.map_zp, ← i.map_zp, h7]
  have hnωi := i.mem_omega_iff.2 hnω
  have hX₁ : zp (app ν m') u ∈ X := mem_FinSeq.2 ⟨_, hnω', hzu⟩
  have hX₂ : rst (zp (app ν m') u) n ∈ X := mem_FinSeq.2 ⟨_, hnω, hzu.rst hnn⟩
  have h10 := hc' (i n) hnωi (i (rst (zp (app ν m') u) n)) (i (zp (app ν m') u))
    ((hB _ hnωi _).2 ⟨i.mem_iff.2 hX₂, by rw [← i.map_dom, (hzu.rst hnn).dom_eq], by
      rw [← i.map_fsq', ← i.map_snq', ← rst_fsq hzu hnn, ← rst_snq hzu hnn,
        fsq_zp hb hu', snq_zp hb hu', hxs n (Subset.trans hnn hnk), ← i.map_zp, h6]
      exact h9⟩)
    ((hB _ (succ_mem_omega hnωi) _).2 ⟨i.mem_iff.2 hX₁, by rw [← i.map_dom, hzu.dom_eq, i.map_succ],
      by
        rw [← i.map_fsq', ← i.map_snq', fsq_zp hb hu', snq_zp hb hu', ← i.map_succ,
          hxs _ hnk, ← i.map_zp]
        exact h8⟩)
    (i.mem_iff.2 hX₂) (i.mem_iff.2 hX₁) (i.isFn_iff.2 (hzu.rst hnn).isFn)
    (by rw [← i.map_succ]; exact i.isFn_iff.2 hzu.isFn) (i.subset_iff.2 rst_subset)
  rw [i.map_succ]
  exact rk_mem h10

/-- **Weakly homogeneous trees and small forcing** (Martin and Solovay). If the measures along the
elements of the projection of `T` are countably complete towers, then the set `wSet T Z` has trees
that project to complements in the extensions by the partial orders in `V_κ`. -/
theorem IsWTree.isCompl [Countable V] {ℙ : ForcingNotion V} (h : IsWTree κ Z T μ) (hκ : IsLim κ)
    (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ)
    (hcc : ∀ z, z ∈ projM T (prod omega omega) Z → IsMeasTower Z (lam omega fun i =>
      app μ (rst z i)) ∧ CtblComplete Z (lam omega fun i => app μ (rst z i))) :
    ∃ T₀ T₁ α, IsCompl ℙ (wSet T Z) T₀ T₁ α := by
  obtain ⟨ν, hν, hν1, hν2⟩ := exists_enum_omega ∅ (FinSeq_omega_leC (V := V))
  have hν' : IsFunc ν omega (FinSeq omega) := hν.isFunc fun n hn =>
    (hν1 n hn).elim id fun h => h ▸ empty_mem_FinSeq _
  obtain ⟨χ, hχ, hZχ, hPχ⟩ := exists_smallCard_above (FinSeq (prod omega Z)) ℙ.P
  obtain ⟨α, T₀, T₁, hα, hT₀, hT₁, ⟨h₀, h₁⟩, hT⟩ :=
    exists_ordinal_trees (isTreeOn_fstTree (Z := Z) (T := T))
    (isTreeOn_sndTree (Z := Z) (μ := μ) (ν := ν) (χ := χ))
  refine ⟨T₀, T₁, α, IsCompl.of_forall (fun x hx => ((mem_sep).1 hx).1) hα hT₀ hT₁
    (fun x hx => h.mem_wSet (h₀ ▸ hx)) (fun x hx hxA => ?_) fun G x hx => ?_⟩
  · obtain ⟨-, y, hy, hz⟩ := (mem_sep).1 hxA
    obtain ⟨h1, h2⟩ := hcc _ hz
    refine h.not_ctblComplete (hκ.1.1 _ hω) hν2 (χ := χ) (h₁ ▸ hx) (mem_Rl.1 hy) h1 h2
  · rw [(hT _).1, (hT _).2]
    exact or_iff_not_imp_left.2 (h.mem_proj_sndTree G hκ hω hP hχ hZχ hPχ hν' hx)

/-- A weakly homogeneously Suslin set is given by a tree on `(ω × ω) × Z`. -/
theorem IsWHomSuslin.exists_isWTree {A : V} (hA : IsWHomSuslin κ A) (hκ : IsLim κ)
    (hω : omega ∈ κ) : ∃ Z T μ, IsWTree κ Z T μ ∧ A = wSet T Z ∧
      ∀ z, z ∈ projM T (prod omega omega) Z → IsMeasTower Z (lam omega fun i =>
        app μ (rst z i)) ∧ CtblComplete Z (lam omega fun i => app μ (rst z i)) := by
  obtain ⟨hAR, Z, μ, hU, hA⟩ := hA
  let μ' : V := lam (FinSeq (prod omega omega)) fun w => app μ (opair (fsq w) (snq w))
  have hμ' : ∀ w, w ∈ FinSeq (prod (omega : V) omega) →
      app μ' w = app μ (opair (fsq w) (snq w)) := fun w hw => app_lam hw
  have hU' : ∀ s, s ∈ FinSeq (prod (omega : V) omega) →
      IsComplUF (app μ' s) κ (funcs (dom s) Z) := fun s hs => by
    obtain ⟨n, hn, hs'⟩ := mem_FinSeq.1 hs
    have h1 := isFunc_fsq hs'
    have h2 := isFunc_snq hs'
    rw [hμ' s hs, hs'.dom_eq, ← h1.dom_eq]
    exact hU _ _ (mem_FinSeq.2 ⟨n, hn, h1⟩) (mem_FinSeq.2 ⟨n, hn, h2⟩)
      (h1.dom_eq.trans h2.dom_eq.symm)
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := exists_tree_of_measures hκ hω
    (prod_mem_Vs hκ (ord_mem_Vs hκ hω) (ord_mem_Vs hκ hω)) hU'
  refine ⟨Z, T, μ', ⟨h1, h2, hU', h4⟩, ext fun x => ?_, fun z hz => ((h5 z).1 hz).2⟩
  rw [wSet, mem_sep]
  have key : ∀ x y : V, IsFunc x omega omega → IsFunc y omega omega →
      (lam omega fun i => app μ (opair (rst x i) (rst y i))) =
        lam omega fun i => app μ' (rst (zp x y) i) := fun x y hx hy =>
    (isFn_lam _).ext (isFn_lam _) fun i hi => by
      have hi' := mem_omega_subset hi
      rw [app_lam hi, app_lam hi, hμ' _ ((isFunc_zp_prod hx hy).rst_mem_FinSeq hi),
        rst_zp_of_subset hx hy hi',
        fsq_zp (hx.rst hi') (hy.rst hi'), snq_zp (hx.rst hi') (hy.rst hi')]
  refine ⟨fun hx => ⟨hAR x hx, ?_⟩, fun ⟨hx, y, hy, hz⟩ => (hA x hx).2 ⟨y, hy, ?_⟩⟩
  · obtain ⟨y, hy, h6⟩ := (hA x (hAR x hx)).1 hx
    have hx' := mem_Rl.1 (hAR x hx)
    rw [key x y hx' (mem_Rl.1 hy)] at h6
    exact ⟨y, hy, (h5 _).2 ⟨isFunc_zp_prod hx' (mem_Rl.1 hy), h6⟩⟩
  · rw [key x y (mem_Rl.1 hx) (mem_Rl.1 hy)]
    exact ((h5 _).1 hz).2

/-- **Martin and Solovay.** For a limit ordinal `κ > ω`, a `κ`-weakly homogeneously Suslin set has
trees that project to complements in the extensions by a given partial order in `V_κ`. -/
theorem IsWHomSuslin.isCompl [Countable V] {A : V} {ℙ : ForcingNotion V} (hA : IsWHomSuslin κ A)
    (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) : ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α := by
  obtain ⟨Z, T, μ, h, rfl, hcc⟩ := hA.exists_isWTree hκ hω
  exact h.isCompl hκ hω hP hcc

end ZFC

end Larson2012
