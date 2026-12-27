module

public import Larson2012.Basic.StationaryTower.Generics
public import Larson2012.StationaryTower.WellfoundedPart
public import SetModel.StationaryTower.ExistsCollapse

/-!
# Wellfounded generic ultrapowers

If the generic ultrapower `Ult(V, G)` is closed under sequences of length `ω` in `V[G]`, then it is
wellfounded: it has a Mostowski collapse `π` in the sense of `IsCollOf`
(`ClosedUnderSeq.exists_isCollOf`). The collapse is put together from the collapses in `V[G]` of the
sets of functions with values in `V_l`. The argument is that of
`SetModel.StationaryTower.ExistsCollapse`, for the towers `towF o α h`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {o : Option V} {α : V} {h : Suits o α}
  {G : Generic (towF o α h)}

/-- The function of the ultrapower given by a function in `fnS (tow o α) N`. -/
def toFnc (G : Generic (towF o α h)) {N f : V} (hf : f ∈ fnS (tow o α) N) (hfJ : dom f ∈ G) :
    (uf G).Fnc :=
  ⟨f, dom f, hfJ, (mem_fnS.1 hf).2.1⟩

theorem mem_fnS_of (f : (uf G).Fnc) {l : V} (hl : IsLim l) (hf : f.val ∈ Vs l) :
    f.val ∈ fnS (tow o α) (Vs l) :=
  mem_fnS.2 ⟨G.mem_P f.dm_mem, f.isFn, fun _ _ => app_mem_Vs hl hf⟩

/-- An element of the class of a function with values in the transitive set `N` is the class of a
function with values in `N`. -/
theorem exists_fnS_of_mem {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) {f f₁ : (uf G).Fnc}
    (hf : f.val ∈ fnS (tow o α) N) (hff : (uf G).cls f₁ ∈ (uf G).cls f) :
    ∃ f₂ : (uf G).Fnc, f₂.val ∈ fnS (tow o α) N ∧ (uf G).cls f₂ = (uf G).cls f₁ := by
  obtain ⟨c, hc, h1, h2, h3⟩ := TowerUF.cls_mem.1 hff
  let k : V := lam (dom f₁.val) fun x => sUnion (upair (app f₁.val x) (app f₁.val x) ∩ N)
  have hk : IsFn k (dom f₁.val) := isFn_lam _
  have hkd : dom k = dom f₁.val := hk.dom_eq
  refine ⟨⟨k, _, f₁.dm_mem, hk⟩, mem_fnS.2 ⟨hkd ▸ G.mem_P f₁.dm_mem, hkd ▸ hk, fun x hx => ?_⟩,
    TowerUF.cls_eq.2 ⟨c, hc, ?_, h1, fun x hx => ?_⟩⟩
  · change x ∈ dom k at hx
    rw [hkd] at hx
    rw [show app k x = _ from app_lam hx]
    by_cases h7 : app f₁.val x ∈ N
    · rwa [sUnion_upair_inter h7]
    · rw [sUnion_upair_inter_of_notMem h7]; exact hN.empty_mem h0
  · change Pr c (dom k); rw [hkd]; exact h1
  · have h5 : f₁.ev x ∈ N := hN _ ((mem_fnS.1 hf).2.2 _ (h2.2 x hx)) _ (h3 x hx)
    change app k (x ∩ sUnion (dom k)) = _
    rw [hkd]
    exact (app_lam (h1.2 x hx)).trans (sUnion_upair_inter h5)

/-- The internal collapse in terms of the ultrapower. -/
theorem mem_app_isColl {N : V} {c : G.Ext} (hc : IsColl G.gen (G.chkEmb (fnS (tow o α) N)) c)
    {f : (uf G).Fnc} (hf : f.val ∈ fnS (tow o α) N) {z : G.Ext} : z ∈ app c (G.chkEmb f.val) ↔
      ∃ f' : (uf G).Fnc, f'.val ∈ fnS (tow o α) N ∧ (uf G).cls f' ∈ (uf G).cls f ∧
      z = app c (G.chkEmb f'.val) := by
  rw [G.isColl_iff.1 hc f.val hf f.dm_mem z]
  constructor
  · rintro ⟨f', h1, h2, h3, rfl⟩
    exact ⟨toFnc G h1 h2, h1, TowerUF.cls_mem.2 (G.er_gen.1 h3), rfl⟩
  · rintro ⟨f', h1, h2, rfl⟩
    exact ⟨f'.val, h1, f'.dm_mem, G.er_gen.2 (TowerUF.cls_mem.1 h2), rfl⟩

/-- An internal collapse depends only on the class of a function. -/
theorem app_isColl_congr {N : V} {c : G.Ext} (hc : IsColl G.gen (G.chkEmb (fnS (tow o α) N)) c)
    {f f' : (uf G).Fnc} (hf : f.val ∈ fnS (tow o α) N) (hf' : f'.val ∈ fnS (tow o α) N)
    (e : (uf G).cls f = (uf G).cls f') : app c (G.chkEmb f.val) = app c (G.chkEmb f'.val) :=
      ext fun z => by
  rw [mem_app_isColl hc hf, mem_app_isColl hc hf', e]

/-- An internal collapse is injective on the classes. -/
theorem app_isColl_inj {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) {c : G.Ext}
    (hc : IsColl G.gen (G.chkEmb (fnS (tow o α) N)) c)
    {f f' : (uf G).Fnc} (hf : f.val ∈ fnS (tow o α) N)
    (hf' : f'.val ∈ fnS (tow o α) N) (e : app c (G.chkEmb f.val) = app c (G.chkEmb f'.val)) :
    (uf G).cls f = (uf G).cls f' := by
  let i := G.chkEmb
  let Q : G.Ext → Prop :=
    fun v => ∀ a b, a ∈ i (fnS (tow o α) N) → b ∈ i (fnS (tow o α) N) →
    dom a ∈ G.gen → dom b ∈ G.gen →
      app c a = v → app c b = v → Eqr G.gen a b
  have hQ : ∀ {a b : (uf G).Fnc},
      Eqr G.gen (i a.val) (i b.val) ↔ (uf G).cls a = (uf G).cls b := fun {a b} =>
    G.eqr_gen.trans (TowerUF.cls_eq (f := a) (g := b)).symm
  have key : ∀ v, Q v := fun v => by
    refine mem_induction (P := Q) (by prove_def) (fun v ih a b ha hb had hbd hav hbv => ?_) v
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 ha
    obtain ⟨b, hb, rfl⟩ := i.mem_map.1 hb
    have ha := i.mem_iff.1 ha
    have hb := i.mem_iff.1 hb
    let a' := toFnc G ha (Generic.dom_mem_gen.1 had)
    let b' := toFnc G hb (Generic.dom_mem_gen.1 hbd)
    refine (hQ (a := a') (b := b')).2 ?_
    -- one inclusion, for both orders
    have hsub : ∀ {a b : (uf G).Fnc}, a.val ∈ fnS (tow o α) N → b.val ∈ fnS (tow o α) N →
        app c (i a.val) = v → app c (i b.val) = v → ∀ y, y ∈ (uf G).cls a → y ∈ (uf G).cls b :=
        fun {a b} ha hb hav hbv y hy => by
      obtain ⟨f₁, rfl⟩ := (uf G).cls_surjective y
      obtain ⟨g, hg, hg1⟩ := exists_fnS_of_mem hN h0 ha hy
      rw [← hg1] at hy ⊢
      have h1 : app c (i g.val) ∈ v := hav ▸ (mem_app_isColl hc ha).2 ⟨g, hg, hy, rfl⟩
      obtain ⟨g', hg', h2, h3⟩ := (mem_app_isColl hc hb).1 (hbv ▸ h1)
      have h4 := hQ.1 (ih _ h1 (i g.val) (i g'.val) (i.mem_iff.2 hg) (i.mem_iff.2 hg')
        (Generic.dom_mem_gen.2 g.dm_mem) (Generic.dom_mem_gen.2 g'.dm_mem) rfl h3.symm)
      rwa [h4]
    exact SetModel.ext fun y => ⟨hsub (a := a') (b := b') ha hb hav hbv y,
      hsub (a := b') (b := a') hb ha hbv hav y⟩
  exact hQ.1 (key _ _ _ (i.mem_iff.2 hf) (i.mem_iff.2 hf') (Generic.dom_mem_gen.2 f.dm_mem)
    (Generic.dom_mem_gen.2 f'.dm_mem) rfl e.symm)

/-- Internal collapses for two transitive sets agree. -/
theorem app_isColl_eq {N N' : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) (hNN : N ⊆ N') {c c' : G.Ext}
    (hc : IsColl G.gen (G.chkEmb (fnS (tow o α) N)) c)
    (hc' : IsColl G.gen (G.chkEmb (fnS (tow o α) N')) c')
    {f : (uf G).Fnc} (hf : f.val ∈ fnS (tow o α) N) :
    app c (G.chkEmb f.val) = app c' (G.chkEmb f.val) := by
  let i := G.chkEmb
  have hS : ∀ {f}, f ∈ fnS (tow o α) N → f ∈ fnS (tow o α) N' := fun hf =>
    let ⟨h1, h2, h3⟩ := mem_fnS.1 hf; mem_fnS.2 ⟨h1, h2, fun x hx => hNN _ (h3 x hx)⟩
  let Q : G.Ext → Prop :=
    fun v => ∀ a, a ∈ i (fnS (tow o α) N) → dom a ∈ G.gen → app c a = v → app c' a = v
  have key : ∀ v, Q v := fun v => by
    refine mem_induction (P := Q) (by prove_def) (fun v ih a ha had hav => ?_) v
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 ha
    have ha := i.mem_iff.1 ha
    let a' := toFnc G ha (Generic.dom_mem_gen.1 had)
    have ih' : ∀ g : (uf G).Fnc, g.val ∈ fnS (tow o α) N → (uf G).cls g ∈ (uf G).cls a' →
        app c' (i g.val) = app c (i g.val) ∧ app c (i g.val) ∈ v := fun g hg hga => by
      have h1 : app c (i g.val) ∈ v := hav ▸ (mem_app_isColl hc (f := a') ha).2 ⟨g, hg, hga, rfl⟩
      exact ⟨ih _ h1 _ (i.mem_iff.2 hg) (Generic.dom_mem_gen.2 g.dm_mem) rfl, h1⟩
    refine SetModel.ext fun z => (mem_app_isColl hc' (f := a') (hS ha)).trans ⟨?_, fun hz => ?_⟩
    · rintro ⟨g, hg, hga, rfl⟩
      obtain ⟨g', hg', hgg⟩ := exists_fnS_of_mem hN h0 (f := a') ha hga
      obtain ⟨h1, h2⟩ := ih' g' hg' (hgg ▸ hga)
      rw [app_isColl_congr hc' hg (hS hg') hgg.symm]
      exact h1 ▸ h2
    · obtain ⟨g, hg, hga, rfl⟩ := (mem_app_isColl hc (f := a') ha).1 (hav ▸ hz)
      exact ⟨g, hS hg, hga, (ih' g hg hga).1.symm⟩
  exact (key _ _ (i.mem_iff.2 hf) (Generic.dom_mem_gen.2 f.dm_mem) rfl).symm

/-- If the internal collapses for the sets `V_l` exist, then the generic ultrapower has a Mostowski
collapse. -/
theorem exists_isCollOf
    (hC : ∀ l, IsLim l → ∃ c, IsColl G.gen (G.chkEmb (fnS (tow o α) (Vs l))) c) :
    ∃ π : (uf G).Ult → G.Ext, IsCollOf G π := by
  have hne : ∀ {l : V}, IsLim l → ∃ x, x ∈ Vs l := fun hl => ⟨_, one_mem_Vs hl⟩
  have hex : ∀ a : V, ∃ l, IsLim l ∧ a ∈ Vs l :=
    fun a => let ⟨l, _, h1, h2, _⟩ := exists_isAlg_mem a; ⟨l, h1, h2⟩
  have hex₂ : ∀ {l l' : V}, IsLim l → IsLim l' → ∃ l₂, IsLim l₂ ∧ Vs l ⊆ Vs l₂ ∧ Vs l' ⊆ Vs l₂ :=
      fun {l l'} hl hl' => by
    rcases hl.1.trichotomy hl'.1 with h1 | h1 | h1
    · exact ⟨l', hl', Vs_mono hl.1 hl'.1 (hl'.1.1 _ h1), Subset.refl _⟩
    · exact ⟨l', hl', h1 ▸ Subset.refl _, Subset.refl _⟩
    · exact ⟨l, hl, Subset.refl _, Vs_mono hl'.1 hl.1 (hl.1.1 _ h1)⟩
  choose C hC using hC
  choose lv hlv hlv' using hex
  let rep : (uf G).Ult → (uf G).Fnc := fun y => ((uf G).cls_surjective y).choose
  have hrep : ∀ y, (uf G).cls (rep y) = y := fun y => ((uf G).cls_surjective y).choose_spec
  let π : (uf G).Ult → G.Ext := fun y => app (C _ (hlv (rep y).val)) (G.chkEmb (rep y).val)
  have key : ∀ (f : (uf G).Fnc) {l : V} (hl : IsLim l),
      f.val ∈ Vs l → π ((uf G).cls f) = app (C l hl) (G.chkEmb f.val) := by
    intro f l hl hf
    obtain ⟨l₂, hl₂, h1, h2⟩ := hex₂ hl (hlv (rep ((uf G).cls f)).val)
    have ht := fun {l : V} (hl : IsLim l) => isTrans_Vs hl.1
    change app (C _ (hlv (rep ((uf G).cls f)).val)) _ = _
    rw [app_isColl_eq (ht (hlv _)) (hne (hlv _)) h2 (hC _ (hlv _)) (hC _ hl₂)
      (mem_fnS_of _ (hlv _) (hlv' _)),
      app_isColl_eq (ht hl) (hne hl) h1 (hC _ hl) (hC _ hl₂) (mem_fnS_of _ hl hf)]
    exact app_isColl_congr (hC _ hl₂) (mem_fnS_of _ hl₂ (h2 _ (hlv' _)))
      (mem_fnS_of _ hl₂ (h1 _ hf)) (hrep _)
  refine ⟨π, ?_⟩
  · refine ⟨fun x y => ?_, fun x z hz => ?_, fun S => ?_⟩
    · obtain ⟨f, rfl⟩ := (uf G).cls_surjective x
      obtain ⟨f', rfl⟩ := (uf G).cls_surjective y
      obtain ⟨l, hl, h1, h2⟩ := hex₂ (hlv f.val) (hlv f'.val)
      have hfl := h1 _ (hlv' f.val)
      have hfl' := h2 _ (hlv' f'.val)
      have ht := isTrans_Vs hl.1
      rw [key f hl hfl, key f' hl hfl', mem_app_isColl (hC l hl) (mem_fnS_of _ hl hfl')]
      constructor
      · rintro ⟨g, hg, hgf, h3⟩
        rwa [app_isColl_inj ht (hne hl) (hC l hl) (mem_fnS_of _ hl hfl) hg h3]
      · exact fun h3 => ⟨f, mem_fnS_of _ hl hfl, h3, rfl⟩
    · obtain ⟨f, rfl⟩ := (uf G).cls_surjective x
      rw [key f (hlv f.val) (hlv' f.val), mem_app_isColl (hC _ (hlv _))
        (mem_fnS_of _ (hlv _) (hlv' _))] at hz
      obtain ⟨g, hg, -, rfl⟩ := hz
      obtain ⟨l, hl, h1, h2⟩ := hex₂ (hlv f.val) (hlv g.val)
      refine ⟨(uf G).cls g, ?_⟩
      rw [key g hl (h2 _ (hlv' _))]
      exact app_isColl_eq (isTrans_Vs (hlv _).1) (hne (hlv _)) h1 (hC _ (hlv _)) (hC _ hl) hg
    · refine ⟨lam (G.chkEmb S) (app (C _ (hlv S))), fun f hf ⟨a, ha, hfa⟩ y => ?_⟩
      have hfl : f ∈ Vs (lv S) := isTrans_Vs (hlv S).1 _ (hlv' S) _ hf
      rw [cl_eq_cls ha hfa, key (fncOf G ha hfa) (hlv S) hfl, mem_lam]
      constructor
      · rintro ⟨x, -, h1⟩
        obtain ⟨h1, h2⟩ := opair_inj.1 h1
        exact h2.trans (h1 ▸ rfl)
      · rintro rfl
        exact ⟨_, G.chkEmb.mem_iff.2 hf, rfl⟩

/-- **Closure under `ω`-sequences gives wellfoundedness.** A descending sequence of `V[G]` belongs
to the generic ultrapower, which satisfies the axiom of foundation. -/
theorem ClosedUnderSeq.exists_isCollOf (hG : ClosedUnderSeq G omega) :
    ∃ π, IsCollOf G π := by
  refine Larson2012.exists_isCollOf fun l hlim => ?_
  let i := G.chkEmb
  let S : V := fnS (tow o α) (Vs l)
  let R : G.Ext → G.Ext → Prop := fun f f' => dom f ∈ G.gen ∧ dom f' ∈ G.gen ∧ Er G.gen f f'
  suffices hwf : ¬ ∃ F,
      IsFunc F omega (i S) ∧ ∀ n, n ∈ (omega : G.Ext) → R (app F (succ n)) (app F n) by
    obtain ⟨c, hc⟩ := exists_collapse (S := i S) (R := R) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
      by_contra hcon
      push Not at hcon
      obtain ⟨F, hF, -, h1⟩ :=
        exists_dc (S := B) (R := fun _ x y => R y x) (by prove_def) hx₀ fun _ _ x hx => hcon x hx
      exact hwf ⟨F, hF.isFn.isFunc fun n hn => hB _ (hF.app_mem hn), h1⟩
    refine ⟨c, fun f hf hfJ z => (hc f hf z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, h1, rfl⟩; exact ⟨y, hy, h1.1, h1.2.2, rfl⟩
    · rintro ⟨y, hy, h1, h2, rfl⟩; exact ⟨y, hy, ⟨h1, hfJ, h2⟩, rfl⟩
  rintro ⟨F, hF, hR⟩
  have h1 : ∀ n, ∃ f, n ∈ (omega : V) → app F (i n) = i f ∧ dom f ∈ G ∧ IsFn f (dom f) :=
    fun n => by
      by_cases hn : n ∈ (omega : V)
      · have h2 := i.mem_omega_iff.2 hn
        obtain ⟨f, hf, h3⟩ := i.mem_map.1 (hF.app_mem h2)
        have h4 := (hR _ h2).2.1
        rw [h3] at h4
        exact ⟨f, fun _ => ⟨h3, Generic.dom_mem_gen.1 h4, (mem_fnS.1 hf).2.1⟩⟩
      · exact ⟨∅, fun h' => (hn h').elim⟩
  choose r hr using h1
  obtain ⟨g, hg, h2⟩ := hG F r (by rw [i.map_omega]; exact hF.isFn) (fun n hn => (hr n hn).1)
    fun n hn => ⟨_, (hr n hn).2⟩
  have hωα : omega ∈ Vs α := ord_mem_Vs h.lim h.omega_mem
  have h3 : ∀ n, n ∈ (omega : V) → app g (wf G (succ n)) ∈ app g (wf G n) := fun n hn => by
    have hn' := succ_mem_omega hn
    rw [h2 n hn, h2 _ hn', cl_mem_iff (hr _ hn').2.1 (hr n hn).2.1 (hr _ hn').2.2 (hr n hn).2.2]
    have h4 := (hR _ (i.mem_omega_iff.2 hn)).2.2
    rw [← i.map_succ, (hr n hn).1, (hr _ hn').1] at h4
    obtain ⟨c, hc, h5, h6, h7⟩ := G.er_gen.1 h4
    exact ⟨c, hc, h5, h6, h7⟩
  obtain ⟨u, hu, h4⟩ := exists_disjoint (x := ran g) (nonempty_iff.2 ⟨_, mem_ran.2 ⟨_,
    hg.opair_app_mem ((mem_wf hωα).2 ⟨_, empty_mem_omega, rfl⟩)⟩⟩)
  obtain ⟨a, ha⟩ := mem_ran.1 hu
  obtain ⟨m, hm, h5⟩ := hg.mem_iff.1 ha
  obtain ⟨n, hn, rfl⟩ := (mem_wf hωα).1 hm
  rw [(opair_inj.1 h5).2] at h4
  exact h4 _ (h3 n hn) (mem_ran.2 ⟨_,
    hg.opair_app_mem ((mem_wf hωα).2 ⟨_, succ_mem_omega hn, rfl⟩)⟩)

end Larson2012
