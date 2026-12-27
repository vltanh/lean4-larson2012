module

public import Larson2012.Basic.Forcing.MaximalPrinciple
public import Larson2012.Basic.HomogeneousSets.Defs
public import SetModel.UniversallyBaire.CollapseReduction

/-!
# The property of Baire from the trees for one partial order (Feng, Magidor and Woodin)

Let the trees `S` and `T` on `ω × γ` project to complements after forcing with `ℙ`, and let `τ` be a
name of a real. The preimage of `p[S]` in the space of the filters on `ℙ` that give a real of `τ`
has the property of Baire (`exists_witBP_of_complProj`), with witnesses in the sense of the
predicate `WitBP` of SetModel. This is a step of the theorem of Q. Feng, M. Magidor and H. Woodin,
*Universally Baire sets of reals*, that trees for all partial orders give the property of Baire in
all topological spaces. The converse for one partial order is `exists_isCompl_of_witBP`.

By the maximal principle a name `σ` is forced to be a branch of one of the two trees over the real
of `τ`. A filter `g` that contains, for each `n`, a condition that decides the tree and `σ ↾ n`
reads off a branch over its real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}
  {S T γ τ σ r g x n t : V}

/-- The element of the extension by `H` that is given by the name `τ`. -/
noncomputable def rdG (H : Generic ℙ) (τ : V) : H.Ext := rdn (H.chkEmb τ) H.gen

/-- The condition `r` forces that `τ` gives a real, and that `σ` is a branch of `S` over it. -/
def ForcesBranch (ℙ : ForcingNotion V) (S γ τ σ r : V) : Prop := r ∈ ℙ.P ∧ ∀ H : Generic ℙ, r ∈ H →
  IsFunc (rdG H τ) omega omega ∧ IsBranch (H.chkEmb S) (H.chkEmb γ) (rdG H τ) (H.val σ)

/-- The condition `r` forces that `t` is the restriction of `σ` to `n`. -/
def ForcesRst (ℙ : ForcingNotion V) (σ n t r : V) : Prop :=
  r ∈ ℙ.P ∧ ∀ H : Generic ℙ, r ∈ H → rst (H.val σ) (H.chkEmb n) = H.chkEmb t

omit [Countable V] in
theorem opair_mem_rdG {H : Generic ℙ} {k m : V} : opair (H.chkEmb k) (H.chkEmb m) ∈ rdG H τ ↔
    (k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ ∃ q, q ∈ H ∧ opair q (opair k m) ∈ τ := by
  rw [rdG, opair_mem_rdn, H.chkEmb.mem_omega_iff, H.chkEmb.mem_omega_iff]
  refine and_congr_right fun _ => ⟨fun ⟨q, hq, h⟩ => ?_, fun ⟨q, hq, h⟩ =>
    ⟨_, H.chk_mem_gen.2 hq, by
      rw [← Generic.chkEmb_apply, ← H.chkEmb.map_opair, ← H.chkEmb.map_opair]
      exact H.chkEmb.mem_iff.2 h⟩⟩
  obtain ⟨q, hq', rfl⟩ := H.mem_gen.1 hq
  rw [← Generic.chkEmb_apply, ← H.chkEmb.map_opair, ← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h
  exact ⟨q, hq', h⟩

@[defn] protected theorem DP.forcesBranch {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => ForcesBranch ℙ (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  have hU : UP.{u} fun _ (c : Fin 5 → _) => IsFunc (rdn (c 2) (c 4)) omega omega ∧
      IsBranch (c 0) (c 1) (rdn (c 2) (c 4)) (c 3) := by unfold IsBranch; prove_up
  refine ((UP.forced ℙ hU).subst (t := ![f₅, fun c => chk (f₁ c), fun c => chk (f₂ c),
    fun c => chk (f₃ c), f₄, fun _ => genN ℙ.P]) fun i => ?_).congr fun c => Iff.rfl
  fin_cases i
  · exact h₅
  · exact DT.chk h₁
  · exact DT.chk h₂
  · exact DT.chk h₃
  · exact h₄
  · exact .const _

@[defn] protected theorem DP.forcesRst {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => ForcesRst ℙ (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  have hU : UP.{u} fun _ (c : Fin 3 → _) => rst (c 0) (c 1) = c 2 := by prove_up
  refine ((UP.forced ℙ hU).subst (t := ![f₄, f₁, fun c => chk (f₂ c), fun c => chk (f₃ c)])
    fun i => ?_).congr fun c => Iff.rfl
  fin_cases i
  · exact h₄
  · exact h₁
  · exact DT.chk h₂
  · exact DT.chk h₃

omit [Countable V] in
/-- The real of a filter of the space is decided up to `n` by one condition of the filter. -/
theorem exists_decides_rst (hg : g ∈ spc ℙ.P ℙ.R τ) (hn : n ∈ (omega : V)) :
    ∃ s, s ∈ g ∧ ∀ k, k ∈ n → ∃ q, Le ℙ.P ℙ.R s q ∧ opair q (opair k (app (rdn τ g) k)) ∈ τ := by
  obtain ⟨⟨hgP, ⟨p, hp⟩, -, hdir⟩, hx⟩ := mem_spc.1 hg
  refine omega_induction (P := fun n => ∃ s, s ∈ g ∧ ∀ k, k ∈ n → ∃ q, Le ℙ.P ℙ.R s q ∧
    opair q (opair k (app (rdn τ g) k)) ∈ τ) (by prove_def)
    ⟨p, hp, fun k hk => (notMem_empty k hk).elim⟩ (fun n hn ⟨s, hs, h⟩ => ?_) hn
  obtain ⟨-, q, hq, h1⟩ := opair_mem_rdn.1 (hx.opair_app_mem hn)
  obtain ⟨t, ht, h2, h3⟩ := hdir s q hs hq
  refine ⟨t, ht, fun k hk => ?_⟩
  rcases mem_succ.1 hk with hk | rfl
  · obtain ⟨q', h4, h5⟩ := h k hk
    exact ⟨q', ℙ.isPoset.trans h2 h4, h5⟩
  · exact ⟨q, h3, h1⟩

/-- If a filter `g` of the space contains a condition that forces `σ` to be a branch of `S` over the
real of `τ`, and conditions that decide all `σ ↾ n`, then the real of `g` is in `p[S]`. -/
theorem ForcesBranch.rdn_mem_proj (hr : ForcesBranch ℙ S γ τ σ r) (hg : g ∈ spc ℙ.P ℙ.R τ)
    (hrg : r ∈ g)
    (h : ∀ n, n ∈ (omega : V) → ∃ s, s ∈ g ∧ ∃ t, ForcesRst ℙ σ n t s) : rdn τ g ∈ proj S γ := by
  obtain ⟨⟨hgP, -, -, hdir⟩, hx⟩ := mem_spc.1 hg
  obtain ⟨t, -, ht⟩ := exists_fn (R := fun n t => ∃ s, s ∈ g ∧ ForcesRst ℙ σ n t s) omega
    fun n hn => by obtain ⟨s, hs, t, h1⟩ := h n hn; exact ⟨t, s, hs, h1⟩
  -- two stages, and the real, are decided in a common generic extension
  have key : ∀ m n, m ∈ (omega : V) → n ∈ (omega : V) → ∃ H : Generic ℙ, r ∈ H ∧
      rst (H.val σ) (H.chkEmb m) = H.chkEmb (app t m) ∧
      rst (H.val σ) (H.chkEmb n) = H.chkEmb (app t n) ∧
      rst (rdG H τ) (H.chkEmb n) = H.chkEmb (rst (rdn τ g) n) := fun m n hm hn => by
    obtain ⟨s₁, hs₁, h1⟩ := ht m hm
    obtain ⟨s₂, hs₂, h2⟩ := ht n hn
    obtain ⟨s₃, hs₃, h3⟩ := exists_decides_rst hg hn
    obtain ⟨u, hu, h4, h5⟩ := hdir _ _ hs₁ hs₂
    obtain ⟨v, hv, h6, h7⟩ := hdir _ _ hu hs₃
    obtain ⟨w, hw, h8, h9⟩ := hdir _ _ hv hrg
    obtain ⟨H, hH⟩ := exists_generic ℙ (hgP w hw)
    have hvH := H.up hH h8
    have huH := H.up hvH h6
    refine ⟨H, H.up hH h9, h1.2 H (H.up huH h4), h2.2 H (H.up huH h5), ?_⟩
    have h10 := (hr.2 H (H.up hH h9)).1
    have hn' := mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)
    have h11 : IsFn (H.chkEmb (rst (rdn τ g) n)) (H.chkEmb n) :=
      H.chkEmb.isFn_iff.2 (hx.rst (mem_omega_subset hn)).isFn
    refine (h10.rst hn').isFn.ext h11 fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := H.chkEmb.mem_map.1 hk
    have hkω := mem_omega_subset hn k hk'
    obtain ⟨q, h12, h13⟩ := h3 k hk'
    rw [h10.app_rst hn' hk, ← H.chkEmb.map_app, hx.app_rst (mem_omega_subset hn) hk']
    exact ((h10.opair_mem_iff (H.chkEmb.mem_omega_iff.2 hkω)).1 (opair_mem_rdG.2
      ⟨⟨hkω, hx.app_mem hkω⟩, q, H.up (H.up hvH h7) h12, h13⟩)).symm
  have hval : ∀ n, n ∈ (omega : V) → IsFunc (app t n) n γ := fun n hn => by
    obtain ⟨H, hrH, -, h1, -⟩ := key n n hn hn
    have h2 := (hr.2 H hrH).2.1.rst (mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn))
    rw [h1] at h2
    exact H.chkEmb.isFunc_iff.1 h2
  have happ : ∀ n k, n ∈ (omega : V) → k ∈ n → app (app t n) k = app (app t (succ k)) k :=
      fun n k hn hk => by
    have hk' := succ_mem_omega (mem_omega_subset hn k hk)
    obtain ⟨H, hrH, h1, h2, -⟩ := key n (succ k) hn hk'
    have h3 := (hr.2 H hrH).2.1
    refine H.chkEmb.eq_iff.1 ?_
    rw [H.chkEmb.map_app (app t n), H.chkEmb.map_app (app t (succ k)), ← h1, ← h2,
      h3.app_rst (mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)) (H.chkEmb.mem_iff.2 hk),
      h3.app_rst (mem_omega_subset (H.chkEmb.mem_omega_iff.2 hk'))
        (H.chkEmb.mem_iff.2 (by simp))]
  let y : V := lam omega fun k => app (app t (succ k)) k
  have hy : ∀ k, k ∈ (omega : V) → app y k = app (app t (succ k)) k := fun k hk => app_lam hk
  have hyf : IsFunc y omega γ := (isFn_lam _).isFunc fun k hk => by
    rw [show app (lam omega fun k => app (app t (succ k)) k) k = _ from hy k hk]
    exact (hval _ (succ_mem_omega hk)).app_mem (by simp)
  refine mem_proj.2 ⟨hx, y, hyf, fun n hn => ?_⟩
  have h1 : rst y n = app t n := (hyf.rst (mem_omega_subset hn)).ext (hval n hn) fun k hk => by
    rw [hyf.app_rst (mem_omega_subset hn) hk, hy k (mem_omega_subset hn k hk), happ n k hn hk]
  obtain ⟨H, hrH, -, h2, h3⟩ := key n n hn hn
  have h4 := (hr.2 H hrH).2.2 _ (H.chkEmb.mem_omega_iff.2 hn)
  rw [h2, h3, ← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h4
  rwa [h1]

/-- A name for a branch of one of the two trees. -/
theorem exists_name_branch (h : ComplProj ℙ S T γ) (τ : V) : ∃ σ, ∀ H : Generic ℙ,
    IsFunc (rdG H τ) omega omega → IsBranch (H.chkEmb S) (H.chkEmb γ) (rdG H τ) (H.val σ) ∨
      IsBranch (H.chkEmb T) (H.chkEmb γ) (rdG H τ) (H.val σ) := by
  have hU : UP.{u} fun _ (c : Fin 6 → _) => IsFunc (rdn (c 4) (c 5)) omega omega →
      IsBranch (c 1) (c 3) (rdn (c 4) (c 5)) (c 0) ∨
        IsBranch (c 2) (c 3) (rdn (c 4) (c 5)) (c 0) := by unfold IsBranch; prove_up
  refine exists_name_forall ℙ hU ![chk S, chk T, chk γ, chk τ, genN ℙ.P] fun H => ?_
  have h1 : ∃ y : H.Ext, IsFunc (rdG H τ) omega omega →
      IsBranch (H.chkEmb S) (H.chkEmb γ) (rdG H τ) y ∨
        IsBranch (H.chkEmb T) (H.chkEmb γ) (rdG H τ) y := by
    by_cases hx : IsFunc (rdG H τ) omega omega
    · by_cases h1 : rdG H τ ∈ proj (H.chkEmb T) (H.chkEmb γ)
      · exact (mem_proj.1 h1).2.imp fun y hy _ => .inr hy
      · have h2 : rdG H τ ∈ proj (H.chkEmb S) (H.chkEmb γ) := by
          rw [h H]; exact mem_sdiff.2 ⟨mem_Rl.2 hx, h1⟩
        exact (mem_proj.1 h2).2.imp fun y hy _ => .inl hy
    · exact ⟨∅, fun h => (hx h).elim⟩
  exact h1

/-- A condition that no filter of the space contains, if some extension of it does not force that
`τ` gives a real. -/
theorem exists_avoid_all (hτ : Coh ℙ.P ℙ.R τ) {H : Generic ℙ} {q : V} (hq : q ∈ H)
    (hH : ¬ IsFunc (rdG H τ) omega omega) :
    ∃ r, Le ℙ.P ℙ.R r q ∧ ∀ g, g ∈ spc ℙ.P ℙ.R τ → r ∉ g := by
  have h1 : ∃ k, k ∈ (omega : V) ∧ ∀ m : H.Ext, opair (H.chkEmb k) m ∉ rdG H τ := by
    by_contra hcon
    push Not at hcon
    refine hH ⟨fun z hz => by rw [rdG, rdn, mem_sep] at hz; exact hz.1, fun k hk => ?_⟩
    obtain ⟨k, hk', rfl⟩ := H.chkEmb.exists_omega hk
    obtain ⟨m, hm⟩ := hcon k (H.chkEmb.mem_omega_iff.1 hk)
    refine ⟨m, hm, fun m' hm' => ?_⟩
    obtain ⟨m, -, rfl⟩ := H.chkEmb.exists_omega (opair_mem_rdn.1 hm).1.2
    obtain ⟨m', -, rfl⟩ := H.chkEmb.exists_omega (opair_mem_rdn.1 hm').1.2
    obtain ⟨-, q, hq, h2⟩ := opair_mem_rdG.1 hm
    obtain ⟨-, q', hq', h3⟩ := opair_mem_rdG.1 hm'
    obtain ⟨s, -, h4, h5⟩ := H.dir hq hq'
    rw [hτ.2 s q q' k m m' h4 h5 h2 h3]
  obtain ⟨k, hk, h1⟩ := h1
  have hU : UP.{u} fun _ (c : Fin 3 → _) => ∀ m, opair (c 0) m ∉ rdn (c 1) (c 2) := by prove_up
  obtain ⟨p, hp, h2⟩ := hU.exists_forced H ![chk k, chk τ, genN ℙ.P] h1
  obtain ⟨r, hr, h3, h4⟩ := H.dir hq hp
  refine ⟨r, h3, fun g hg hrg => ?_⟩
  obtain ⟨⟨hgP, -, -, hdir⟩, hx⟩ := mem_spc.1 hg
  obtain ⟨h5, q', hq', h6⟩ := opair_mem_rdn.1 (hx.opair_app_mem hk)
  obtain ⟨s, hs, h7, h8⟩ := hdir _ _ hrg hq'
  obtain ⟨H', hH'⟩ := exists_generic ℙ (hgP s hs)
  exact h2 H' (H'.up (H'.up hH' h7) h4) (H'.chkEmb _) (opair_mem_rdG.2 ⟨h5, q', H'.up hH' h8, h6⟩)

/-- **The property of Baire from complementing trees.** If the trees `S` and `T` project to
complements after forcing with `ℙ`, then the preimage of `p[S]` in the space of the filters that
give a real of the name `τ` has the property of Baire. -/
theorem exists_witBP_of_complProj (hS : IsTreeOn S γ) (hT : IsTreeOn T γ) (h : ComplProj ℙ S T γ)
    (hτ : Coh ℙ.P ℙ.R τ) : ∃ U N, WitBP ℙ.P ℙ.R τ (proj S γ) U N := by
  obtain ⟨σ, hσ⟩ := exists_name_branch h τ
  let D : V → V → Prop := fun n r => (ForcesBranch ℙ S γ τ σ r ∨ ForcesBranch ℙ T γ τ σ r) ∧
    ∃ t, ForcesRst ℙ σ n t r
  have hm : ∀ {n g}, n ∈ (omega : V) → (g ∈ app (lam omega fun n => sep (spc ℙ.P ℙ.R τ) fun g =>
      ¬ ∃ r, r ∈ g ∧ D n r) n ↔ g ∈ spc ℙ.P ℙ.R τ ∧ ¬ ∃ r, r ∈ g ∧ D n r) := fun hn => by
    rw [app_lam hn, mem_sep]
  have hU : ∀ g, g ∈ sep (spc ℙ.P ℙ.R τ) (fun g => ∃ r, r ∈ g ∧ ForcesBranch ℙ S γ τ σ r) ↔
      g ∈ spc ℙ.P ℙ.R τ ∧ ∃ r, r ∈ g ∧ ForcesBranch ℙ S γ τ σ r := fun g => mem_sep
  refine ⟨sep (spc ℙ.P ℙ.R τ) fun g => ∃ r, r ∈ g ∧ ForcesBranch ℙ S γ τ σ r,
    lam omega fun n => sep (spc ℙ.P ℙ.R τ) fun g => ¬ ∃ r, r ∈ g ∧ D n r,
    mem_opn.2 ⟨fun g hg => ((hU g).1 hg).1, fun g hg => ?_⟩, fun n hn q hq => ?_,
    fun g hg h1 => ?_⟩
  · obtain ⟨-, r, hr, h1⟩ := (hU g).1 hg
    exact ⟨r, hr, fun g' hg' hr' => (hU g').2 ⟨hg', r, hr', h1⟩⟩
  · obtain ⟨H, hH⟩ := exists_generic ℙ hq
    by_cases hx : IsFunc (rdG H τ) omega omega
    · have h1 : ∃ p, p ∈ H ∧ (ForcesBranch ℙ S γ τ σ p ∨ ForcesBranch ℙ T γ τ σ p) := by
        have hU : UP.{u} fun _ (c : Fin 5 → _) => IsFunc (rdn (c 2) (c 4)) omega omega ∧
          IsBranch (c 0) (c 1) (rdn (c 2) (c 4)) (c 3) := by unfold IsBranch; prove_up
        rcases hσ H hx with h1 | h1
        · obtain ⟨p, hp, h2⟩ := hU.exists_forced H ![chk S, chk γ, chk τ, σ, genN ℙ.P] ⟨hx, h1⟩
          exact ⟨p, hp, .inl ⟨H.mem_P hp, h2⟩⟩
        · obtain ⟨p, hp, h2⟩ := hU.exists_forced H ![chk T, chk γ, chk τ, σ, genN ℙ.P] ⟨hx, h1⟩
          exact ⟨p, hp, .inr ⟨H.mem_P hp, h2⟩⟩
      obtain ⟨p, hp, h1⟩ := h1
      have h2 : IsFunc (H.val σ) omega (H.chkEmb γ) := (hσ H hx).elim (·.1) (·.1)
      obtain ⟨t, -, h3⟩ := H.chkEmb.exists_fin_func hn
        (h2.rst (mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)))
      have hU : UP.{u} fun _ (c : Fin 3 → _) => rst (c 0) (c 1) = c 2 := by prove_up
      obtain ⟨p', hp', h4⟩ := hU.exists_forced H ![σ, chk n, chk t] h3
      obtain ⟨s, hs, h5, h6⟩ := H.dir hp hp'
      obtain ⟨r, hr, h7, h8⟩ := H.dir hH hs
      have h9 := ℙ.isPoset.trans h8 h5
      refine ⟨r, h7, fun g hg hrg hgN => ((hm hn).1 hgN).2 ⟨r, hrg, ?_, t, H.mem_P hr,
        fun H' hH' => h4 H' (H'.up (H'.up hH' h8) h6)⟩⟩
      exact h1.imp (fun h1 => ⟨H.mem_P hr, fun H' hH' => h1.2 H' (H'.up hH' h9)⟩)
        fun h1 => ⟨H.mem_P hr, fun H' hH' => h1.2 H' (H'.up hH' h9)⟩
    · obtain ⟨r, h1, h2⟩ := exists_avoid_all hτ hH hx
      exact ⟨r, h1, fun g hg hrg => (h2 g hg hrg).elim⟩
  · have h2 : ∀ n, n ∈ (omega : V) → ∃ r, r ∈ g ∧ D n r := fun n hn => by
      by_contra h2
      exact h1 n hn ((hm hn).2 ⟨hg, h2⟩)
    have h3 : ∀ n, n ∈ (omega : V) → ∃ r, r ∈ g ∧ ∃ t, ForcesRst ℙ σ n t r := fun n hn =>
      (h2 n hn).imp fun r h => ⟨h.1, h.2.2⟩
    obtain ⟨r, hr, h4, -⟩ := h2 ∅ empty_mem_omega
    rw [hU]
    refine ⟨fun hx => ⟨hg, r, hr, h4.resolve_right fun h5 => ?_⟩, fun ⟨_, r, hr, h5⟩ =>
      h5.rdn_mem_proj hg hr h3⟩
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨H, -⟩ := exists_generic ℙ hp
    obtain ⟨y, hy, hy'⟩ := (H.chkEmb.disjoint_proj hS hT).2 ⟨_, hx, h5.rdn_mem_proj hg hr h3⟩
    rw [h H] at hy
    exact (mem_sdiff.1 hy).2 hy'

end Larson2012
