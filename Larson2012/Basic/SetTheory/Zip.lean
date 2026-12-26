module

public import SetModel.UniversallyBaire.RealQuantifiers

/-!
# Sequences of pairs

A sequence `w` of pairs corresponds to two sequences of the same length: `zp a b` is the sequence of
the pairs `(a(i), b(i))`, and `seqFst w` and `seqSnd w` are the sequences of the components.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {A B a b w n k i : V}

/-- The first components of a sequence of pairs. -/
noncomputable def seqFst (w : V) : V := lam (dom w) fun i => pfst (app w i)

/-- The second components of a sequence of pairs. -/
noncomputable def seqSnd (w : V) : V := lam (dom w) fun i => psnd (app w i)

@[defn] protected theorem DT.seqFst {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => seqFst (f c) := by unfold SetModel.seqFst; prove_def

@[defn] protected theorem DT.seqSnd {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => seqSnd (f c) := by unfold SetModel.seqSnd; prove_def

theorem isFunc_zp (ha : IsFunc a n A) (hb : IsFunc b n B) : IsFunc (zp a b) n (prod A B) := by
  rw [zp, ha.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact opair_mem_prod.2 ⟨ha.app_mem hi, hb.app_mem hi⟩

theorem app_zp (ha : IsFn a n) (hi : i ∈ n) : app (zp a b) i = opair (app a i) (app b i) := by
  rw [zp, ha.dom_eq, app_lam hi]

theorem isFunc_seqFst (hw : IsFunc w n (prod A B)) : IsFunc (seqFst w) n A := by
  rw [seqFst, hw.dom_eq]
  refine (isFn_lam _).isFunc fun i hi => ?_
  obtain ⟨a, b, ha, -, h⟩ := mem_prod.1 (hw.app_mem hi)
  rwa [app_lam hi, h, pfst_opair]

theorem isFunc_seqSnd (hw : IsFunc w n (prod A B)) : IsFunc (seqSnd w) n B := by
  rw [seqSnd, hw.dom_eq]
  refine (isFn_lam _).isFunc fun i hi => ?_
  obtain ⟨a, b, -, hb, h⟩ := mem_prod.1 (hw.app_mem hi)
  rwa [app_lam hi, h, psnd_opair]

theorem app_seqFst (hw : IsFn w n) (hi : i ∈ n) : app (seqFst w) i = pfst (app w i) := by
  rw [seqFst, hw.dom_eq, app_lam hi]

theorem app_seqSnd (hw : IsFn w n) (hi : i ∈ n) : app (seqSnd w) i = psnd (app w i) := by
  rw [seqSnd, hw.dom_eq, app_lam hi]

theorem seqFst_zp (ha : IsFunc a n A) (hb : IsFunc b n B) : seqFst (zp a b) = a := by
  have h := isFunc_zp ha hb
  refine (isFunc_seqFst h).isFn.ext ha.isFn fun i hi => ?_
  rw [app_seqFst h.isFn hi, app_zp ha.isFn hi, pfst_opair]

theorem seqSnd_zp (ha : IsFunc a n A) (hb : IsFunc b n B) : seqSnd (zp a b) = b := by
  have h := isFunc_zp ha hb
  refine (isFunc_seqSnd h).isFn.ext hb.isFn fun i hi => ?_
  rw [app_seqSnd h.isFn hi, app_zp ha.isFn hi, psnd_opair]

theorem zp_seqFst_seqSnd (hw : IsFunc w n (prod A B)) : zp (seqFst w) (seqSnd w) = w := by
  have h := isFunc_seqFst hw
  refine (isFunc_zp h (isFunc_seqSnd hw)).isFn.ext hw.isFn fun i hi => ?_
  obtain ⟨a, b, -, -, h1⟩ := mem_prod.1 (hw.app_mem hi)
  rw [app_zp h.isFn hi, app_seqFst hw.isFn hi, app_seqSnd hw.isFn hi, h1, pfst_opair, psnd_opair]

/-- The restriction of a sequence of pairs. -/
theorem rst_zp (ha : IsFunc a n A) (hb : IsFunc b n B) (hk : k ⊆ n) :
    rst (zp a b) k = zp (rst a k) (rst b k) := by
  have h := isFunc_zp ha hb
  refine (h.rst hk).isFn.ext (isFunc_zp (ha.rst hk) (hb.rst hk)).isFn fun i hi => ?_
  rw [h.app_rst hk hi, app_zp (ha.rst hk).isFn hi, app_zp ha.isFn (hk i hi), ha.app_rst hk hi,
    hb.app_rst hk hi]

theorem seqFst_rst (hw : IsFunc w n (prod A B)) (hk : k ⊆ n) :
    seqFst (rst w k) = rst (seqFst w) k := by
  rw [← zp_seqFst_seqSnd hw, rst_zp (isFunc_seqFst hw) (isFunc_seqSnd hw) hk,
    seqFst_zp ((isFunc_seqFst hw).rst hk) ((isFunc_seqSnd hw).rst hk), zp_seqFst_seqSnd hw]

theorem seqSnd_rst (hw : IsFunc w n (prod A B)) (hk : k ⊆ n) :
    seqSnd (rst w k) = rst (seqSnd w) k := by
  rw [← zp_seqFst_seqSnd hw, rst_zp (isFunc_seqFst hw) (isFunc_seqSnd hw) hk,
    seqSnd_zp ((isFunc_seqFst hw).rst hk) ((isFunc_seqSnd hw).rst hk), zp_seqFst_seqSnd hw]

end ZF

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem map_zp (a b : W) : e (zp a b) = zp (e a) (e b) := by
  unfold zp
  rw [e.map_lam (F' := fun i => opair (app (e a) i) (app (e b) i)) (fun i _ => by simp), e.map_dom]

theorem map_seqFst (w : W) : e (seqFst w) = seqFst (e w) := by
  unfold seqFst
  rw [e.map_lam (F' := fun i => pfst (app (e w) i)) (fun i _ => by simp), e.map_dom]

theorem map_seqSnd (w : W) : e (seqSnd w) = seqSnd (e w) := by
  unfold seqSnd
  rw [e.map_lam (F' := fun i => psnd (app (e w) i)) (fun i _ => by simp), e.map_dom]

end EndEmb

end SetModel
