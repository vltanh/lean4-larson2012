module

public import Larson2012.Sharps.BaseChange
public import Larson2012.Sharps.MissedReals
public import Larson2012.Sharps.RelativeDeterminacy

/-!
# Trees for the first undetermined set
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### The first bad level as an absolute property -/

/-- There is a bad tuple for `x` in the level `γ` and `γ` is the first such level. -/
theorem absProp_leastBad : AbsProp.{u} fun _ R x _ γ => ∃ α β n, LeastBad R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h⟩ => ?_, fun ⟨α, β, n, h⟩ => ⟨_, _, _, e.leastBad_iff.2 h⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    exact ⟨α, β, n, e.leastBad_iff.1 h⟩

/-- The real `r` belongs to the set that is given by the first bad tuple for `x`. -/
theorem absProp_mem : AbsProp.{u} fun _ R x r γ =>
    ∃ α β n, LeastBad R x γ α β n ∧ r ∈ lvSet R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h, h1⟩ => ?_, fun ⟨α, β, n, h, h1⟩ => ⟨_, _, _, e.leastBad_iff.2 h, by
      rw [← e.map_lvSet]; exact e.mem_iff.2 h1⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    rw [← e.map_lvSet] at h1
    exact ⟨α, β, n, e.leastBad_iff.1 h, e.mem_iff.1 h1⟩

/-- The real `r` does not belong to the set that is given by the first bad tuple for `x`. -/
theorem absProp_notMem : AbsProp.{u} fun _ R x r γ =>
    ∃ α β n, LeastBad R x γ α β n ∧ r ∉ lvSet R x γ α β n where
  up := by prove_up
  iff e R x r γ := by
    refine ⟨fun ⟨α, β, n, h, h1⟩ => ?_, fun ⟨α, β, n, h, h1⟩ => ⟨_, _, _, e.leastBad_iff.2 h, by
      rw [← e.map_lvSet]; exact fun h2 => h1 (e.mem_iff.1 h2)⟩⟩
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 h.2.1.1
    obtain ⟨β, -, rfl⟩ := e.mem_map.1 h.2.1.2.1
    obtain ⟨n, -, rfl⟩ := e.exists_omega h.2.1.2.2.1
    rw [← e.map_lvSet] at h1
    exact ⟨α, β, n, e.leastBad_iff.1 h, fun h2 => h1 (e.mem_iff.2 h2)⟩

/-- The real `y` belongs to the set that is given by the first bad tuple for `x` and the set of all
reals. -/
def FirstBad (V : Type u) [L.Structure V] [IsZF V] (y x : V) : Prop :=
  ∃ a α β n, LeastBad (Rl V) x a α β n ∧ y ∈ lvSet (Rl V) x a α β n

theorem UP.firstBad : UP.{u} fun A (c : Fin 2 → A) => FirstBad A (c 0) (c 1) := by
  unfold FirstBad; prove_up

theorem LeastBad.firstBad_iff {V : Type u} [L.Structure V] [IsZF V] {x a α β n y : V}
    (h : LeastBad (Rl V) x a α β n) : FirstBad V y x ↔ y ∈ lvSet (Rl V) x a α β n := by
  refine ⟨fun ⟨a', α', β', n', h1, h2⟩ => ?_, fun h1 => ⟨a, α, β, n, h, h1⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.unique h1
  exact h2

/-! ### Countable sets in the extension of a hull -/

section Hull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {δ l : A} (P : HullPair i δ l)

/-- The sets of a generic extension of the collapse of `X` are countable in the outer model. -/
theorem _root_.SetModel.HullPair.ctbl_ext {ℙ : ForcingNotion P.X} (G : Generic ℙ)
    (e : EndEmb G.Ext N) (he : ∀ w, e (G.chkEmb w) = P.cX w) (w : G.Ext) : e w ≼ᶜ omega := by
  obtain ⟨α, hα⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk w)
  have hαO : IsOrd α := G.chkEmb.isOrd_iff.1 (hα ▸ isOrd_rk w)
  have h := P.ctbl_cX (nmL ℙ.P α)
  have h1 : repl (P.cX (nmL ℙ.P α)) (ev (e G.gen)) ≼ᶜ omega :=
    (repl_leC_of_leC_ord isOrd_omega h).trans h
  refine (leC_of_subset fun z hz => ?_).trans h1
  obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hz
  obtain ⟨c, hc, rfl⟩ := G.exists_mem_nmL hαO (x := y) (by
    rw [hα]; exact (mem_Vs (isOrd_rk w)).2 (rk_mem hy))
  refine (mem_repl).2 ⟨P.cX c, P.cX.mem_iff.2 hc, ?_⟩
  rw [← G.ev_gen, e.map_ev, he]

/-- The reals of the collapse of `Y` are the reals in the extensions of the collapse of `X` by the
filters of the hull pair. -/
theorem _root_.SetModel.HullPair.mem_cY_Rl
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {y : N} : y ∈ P.cY (Rl P.Y) ↔
      y ∈ Rl N ∧ ∃ n, n ∈ (omega : N) ∧ InExt P.cX (app P.g n) y := by
  rw [P.cY.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h := P.cY_mem_Rl.2 hr
    obtain ⟨n, a, hn, ha⟩ := (P.real_iff hinc h).2 ⟨r, rfl⟩
    exact ⟨h, n, hn, a, ha⟩
  · rintro ⟨hy, n, hn, a, ha⟩
    obtain ⟨r, rfl⟩ := (P.real_iff hinc hy).1 ⟨n, a, hn, ha⟩
    exact ⟨r, P.cY_mem_Rl.1 hy, rfl⟩

/-- The reals of the collapse of `Y` are the reals of a symmetric extension of each extension `X[G]`
by a small poset for a filter `G` that belongs to one of the extensions of the chain. -/
theorem _root_.SetModel.HullPair.exists_symReals_ext [Countable A]
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hl : IsWoodinLim P.lX)
    {ℙ : ForcingNotion P.X} (hP : ℙ.P ∈ Vs P.lX) (hR : ℙ.R ∈ Vs P.lX) (G : Generic ℙ)
    (e : EndEmb G.Ext N) (he : ∀ w, e (G.chkEmb w) = P.cX w)
    (hG : ∃ n, n ∈ (omega : N) ∧ InExt P.cX (app P.g n) (e G.gen)) :
    ∃ (H : Generic (levyCol (G.chkEmb P.lX))) (E : EndEmb H.Ext N),
      (∀ a, E (H.chkEmb a) = e a) ∧ E (symReals H) = P.cY (Rl P.Y) := by
  have : Countable P.X := Subtype.countable
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  obtain ⟨m, hm, hG⟩ := hG
  obtain ⟨g', hg', h1⟩ := isChain_extend (P.isChain hinc) hl.isLim (fun _ => hl.exists_isReg) hP G e
    he hm hG
  have hl' := hl.chk G hP hR
  obtain ⟨H, E, -, hE, h2⟩ := exists_symReals_of_isChain hg' hl'.isLim hl'.omega_mem
    (fun _ => hl'.sizeLt_Vs) (P.ctbl_ext G e he _) (empty_mem_colP _)
  refine ⟨H, E, hE, SetModel.ext fun y => ?_⟩
  rw [h2, h1, P.mem_cY_Rl hinc]

/-- **The first undetermined set in a hull pair.** Suppose that a condition `q` of `Col(ω, <l)`
forces over the collapse of `X` that `(a, α, β, n)` is the first bad tuple for the real `x` and the
reals of the symmetric extension. Then the set that is given by the first bad tuple for `x` and all
reals is the same in `Y` and in a small extension `X[G]` with a filter `G` that belongs to one of
the extensions of the chain. -/
theorem _root_.SetModel.HullPair.firstBad_iff [Countable A]
    (hδ : ∀ n, n ∈ (omega : A) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : A) ∧ ξ ∈ app δ n) {q x a α β n : P.X}
    (hq : q ∈ colP P.lX) (hF : ∀ H : Generic (levyCol P.lX), q ∈ H →
      LeastBad (symReals H) (H.chkEmb x) (H.chkEmb a) (H.chkEmb α) (H.chkEmb β) (H.chkEmb n))
    (hx : x ∈ Rl P.X) (hY : ∃ a α β n, LeastBad (Rl P.Y) (P.j x) a α β n)
    {ℙ : ForcingNotion P.X} (hP : ∀ k, k ∈ (omega : P.X) → ℙ.P ∈ Vs (app P.δX k))
    (hR : ∀ k, k ∈ (omega : P.X) → ℙ.R ∈ Vs (app P.δX k)) (G : Generic ℙ) (e : EndEmb G.Ext N)
    (he : ∀ w, e (G.chkEmb w) = P.cX w)
    (hG : ∃ n, n ∈ (omega : N) ∧ InExt P.cX (app P.g n) (e G.gen)) {z : P.Y} (hz : z ∈ Rl P.Y)
    {y : G.Ext} (hy : e y = P.cY z) : FirstBad G.Ext y (G.chkEmb x) ↔ FirstBad P.Y z (P.j x) := by
  have : Countable P.X := Subtype.countable
  have : Countable G.Ext := inferInstanceAs (Countable (Quotient _))
  -- the sequence `δ` in the model `X`
  have hδX : ∀ k, k ∈ (omega : P.X) → IsWoodin (app P.δX k) :=
    (UP.map_iff (P := fun B (c : Fin 1 → B) => ∀ n, n ∈ (omega : B) → IsWoodin (app (c 0) n))
      (by unfold IsWoodin; prove_up) (Sub.inc P.X) ![P.δX]).1 hδ
  have hincX : ∀ k, k ∈ (omega : P.X) → app P.δX k ∈ app P.δX (succ k) :=
    (UP.map_iff (P := fun B (c : Fin 1 → B) => ∀ n, n ∈ (omega : B) →
      app (c 0) n ∈ app (c 0) (succ n)) (by prove_up) (Sub.inc P.X) ![P.δX]).1 hinc
  have hsupX : ∀ ξ, ξ ∈ P.lX ↔ ∃ k, k ∈ (omega : P.X) ∧ ξ ∈ app P.δX k :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => ∀ ξ, ξ ∈ c 1 ↔ ∃ n, n ∈ (omega : B) ∧
      ξ ∈ app (c 0) n) (by prove_up) (Sub.inc P.X) ![P.δX, P.lX]).1 hsup
  have hlX := isWoodinLim_of_sup hδX hincX hsupX
  have h0 := empty_mem_omega (V := P.X)
  have hsub : Vs (app P.δX ∅) ⊆ Vs P.lX :=
    Vs_mono (hδX _ h0).1.1.1.1 hlX.isLim.1 fun ξ hξ => (hsupX ξ).2 ⟨_, h0, hξ⟩
  let R : N := P.cY (Rl P.Y)
  -- the first bad tuple for the reals of the collapse of `Y`
  obtain ⟨H₁, E₁, hq₁, hE₁, hR₁⟩ := P.exists_symReals_eq hinc
    (fun α hα => sizeLt_Vs_of_sup hδ hsup hα) hq
  have hN : LeastBad R (P.cX x) (P.cX a) (P.cX α) (P.cX β) (P.cX n) := by
    have h := E₁.leastBad_iff.2 (hF H₁ hq₁)
    rwa [hR₁, hE₁, hE₁, hE₁, hE₁, hE₁] at h
  -- the set in `Y`
  have h1 : FirstBad P.Y z (P.j x) ↔ P.cY z ∈ lvSet R (P.cX x) (P.cX a) (P.cX α) (P.cX β)
      (P.cX n) := by
    obtain ⟨a', α', β', n', h⟩ := hY
    have h2 := P.cY.leastBad_iff.2 h
    rw [P.cY_j_real hx] at h2
    obtain ⟨h3, h4, h5, h6⟩ := hN.unique h2
    rw [h.firstBad_iff, h3, h4, h5, h6, ← P.cY_j_real hx, ← P.cY.map_lvSet, P.cY.mem_iff]
  -- the set in the extension of `X`
  obtain ⟨H₂, E₂, hE₂, hR₂⟩ := P.exists_symReals_ext hinc hlX (hsub _ (hP _ h0)) (hsub _ (hR _ h0))
    G e he hG
  have hy' : y ∈ Rl G.Ext := e.mem_Rl_iff.1 (hy ▸ P.cY_mem_Rl.2 hz)
  have hx' : G.chkEmb x ∈ Rl G.Ext := G.chkEmb.mem_Rl_iff.2 hx
  have hE' : ∀ w, E₂ (H₂.chkEmb (G.chkEmb w)) = P.cX w := fun w => (hE₂ _).trans (he w)
  have h2 : LeastBad (symReals H₂) (H₂.chkEmb (G.chkEmb x)) (H₂.chkEmb (G.chkEmb a))
      (H₂.chkEmb (G.chkEmb α)) (H₂.chkEmb (G.chkEmb β)) (H₂.chkEmb (G.chkEmb n)) := by
    rw [← E₂.leastBad_iff, hR₂, hE', hE', hE', hE', hE']; exact hN
  have h3 : P.cY z ∈ lvSet R (P.cX x) (P.cX a) (P.cX α) (P.cX β) (P.cX n) ↔
      H₂.chkEmb y ∈ lvSet (symReals H₂) (H₂.chkEmb (G.chkEmb x)) (H₂.chkEmb (G.chkEmb a))
        (H₂.chkEmb (G.chkEmb α)) (H₂.chkEmb (G.chkEmb β)) (H₂.chkEmb (G.chkEmb n)) := by
    rw [← E₂.mem_iff, E₂.map_lvSet, hR₂, hE', hE', hE', hE', hE', hE₂, hy]
  have hδG : ∀ k, k ∈ (omega : G.Ext) → IsWoodin (app (G.chkEmb P.δX) k) := fun k hk => by
    obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    rw [← G.chkEmb.map_app]
    exact isWoodin_chk G (hδX k hk') (hP k hk') (hR k hk')
  have hincG : ∀ k, k ∈ (omega : G.Ext) →
      app (G.chkEmb P.δX) k ∈ app (G.chkEmb P.δX) (succ k) := fun k hk => by
    obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    rw [← G.chkEmb.map_succ, ← G.chkEmb.map_app, ← G.chkEmb.map_app]
    exact G.chkEmb.mem_iff.2 (hincX k hk')
  have hsupG : ∀ ξ, ξ ∈ G.chkEmb P.lX ↔
      ∃ k, k ∈ (omega : G.Ext) ∧ ξ ∈ app (G.chkEmb P.δX) k := fun ξ => by
    constructor
    · intro hξ
      obtain ⟨ξ, hξ', rfl⟩ := G.chkEmb.mem_map.1 hξ
      obtain ⟨k, hk, h⟩ := (hsupX ξ).1 hξ'
      exact ⟨_, G.chkEmb.mem_omega_iff.2 hk, by
        rw [← G.chkEmb.map_app]; exact G.chkEmb.mem_iff.2 h⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
      rw [← G.chkEmb.map_app] at h
      obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 h
      exact G.chkEmb.mem_iff.2 ((hsupX ξ).2 ⟨k, hk', hξ⟩)
  have haO : IsOrd (G.chkEmb a) := H₂.chkEmb.isOrd_iff.1 h2.1
  rw [h1, h3]
  constructor
  · intro h
    by_contra hcon
    obtain ⟨γ, -, α', β', n', h4, h5⟩ := absProp_notMem.transfer hδG hincG hsupG hx' hy' haO H₂
      ⟨_, _, _, h2, hcon⟩
    exact h5 (h4.firstBad_iff.1 h)
  · intro h
    obtain ⟨γ, -, α', β', n', h4, h5⟩ := absProp_mem.transfer hδG hincG hsupG hx' hy' haO H₂
      ⟨_, _, _, h2, h⟩
    exact h4.firstBad_iff.2 h5

end Hull

end Larson2012
