module

public import Larson2012.Basic.ChangModel.Defs
public import SetModel.OrdinalDefinability.HODL
public import SetModel.SetTheory.ConstructibleChoice

/-!
# The Chang model is a model of ZF

The Chang model is the union of the classes `L(β^ω)`, which increase with `β` (`InChang.mono`). The
part of the Chang model in a set is contained in one of these classes (`InChang.exists_bound`), so
that separation and collection follow from the reflection of a formula for the class of the Chang
model and from the laws of ZF in `L(β^ω)` (`isZF_chang`).

* `Chang.emb`: the inclusion of the Chang model.
* `InChang.of_class`: a transitive class model of ZF that contains the ordinals and the countable
  sequences of ordinals contains the Chang model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

/-- The set of the functions from `x` to `y` in a transitive submodel that contains all of them. -/
theorem EndEmb.map_funcs_of_forall {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {x y : W} (h : ∀ f, IsFunc f (e x) (e y) → ∃ g, e g = f) :
    e (funcs x y) = funcs (e x) (e y) := e.eq_of fun u => by
  rw [mem_funcs]
  constructor
  · intro hu
    obtain ⟨g, rfl⟩ := h u hu
    exact ⟨g, mem_funcs.2 (e.isFunc_iff.1 hu), rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact e.isFunc_iff.2 (mem_funcs.1 hg)

end SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {β γ x y : V}

/-- `L(β^ω)` contains `α^ω` for `α ≤ β`. -/
theorem inL_funcs_of_subset (hβγ : β ⊆ γ) (hβ : IsOrd β) :
    InL (funcs omega γ) (funcs omega β) := by
  obtain ⟨β', hβ'⟩ := InL.exists_ord (funcs omega γ) hβ
  have h := (InL.emb (funcs omega γ)).map_funcs_of_forall (x := omega) (y := β') fun f hf => by
    rw [(InL.emb _).map_omega, hβ'] at hf
    exact ⟨⟨f, (inL_self _).mem (mem_funcs.2 (hf.isFn.isFunc fun a ha => hβγ _ (hf.app_mem ha)))⟩,
      rfl⟩
  rw [(InL.emb _).map_omega, hβ'] at h
  rw [← h]; exact Subtype.property _

theorem InChang.mono (hβ : IsOrd β) (hβγ : β ⊆ γ) (h : InL (funcs omega β) x) :
    InL (funcs omega γ) x := InL.trans (inL_funcs_of_subset hβγ hβ) h

namespace InChang

theorem mem (hx : InChang x) (hy : y ∈ x) : InChang y :=
  let ⟨β, hβ, h⟩ := hx; ⟨β, hβ, h.mem hy⟩

theorem ord (hβ : IsOrd β) : InChang β := ⟨∅, isOrd_empty, InL.ord _ hβ⟩

theorem seq {s : V} (hβ : IsOrd β) (hs : IsFunc s omega β) : InChang s :=
  ⟨β, hβ, (inL_self _).mem (mem_funcs.2 hs)⟩

/-- The elements of a set that are in the Chang model belong to one of the classes `L(β^ω)`. -/
theorem exists_bound (a : V) :
    ∃ β : V, IsOrd β ∧ ∀ x, x ∈ a → InChang x → InL (funcs omega β) x := by
  obtain ⟨b, hb⟩ := exists_collection
      (F := fun x β => InChang x → IsOrd β ∧ InL (funcs omega β) x) a (fun x _ => by
    by_cases h : InChang x
    · obtain ⟨β, hβ, h⟩ := h; exact ⟨β, fun _ => ⟨hβ, h⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩) (by prove_def)
  have ho : IsOrd (sUnion (sep b IsOrd)) := isOrd_sUnion fun α hα => ((mem_sep).1 hα).2
  refine ⟨_, ho, fun x hx hxC => ?_⟩
  obtain ⟨β, hβ, h⟩ := hb x hx
  exact mono (h hxC).1 (fun z hz => mem_sUnion.2 ⟨β, (mem_sep).2 ⟨hβ, (h hxC).1⟩, hz⟩) (h hxC).2

/-- **Separation in the Chang model.** -/
theorem exists_sep {P : Chang V → Prop} (hP : DP fun c : Fin 1 → Chang V => P (c 0))
    (a : Chang V) : ∃ b : Chang V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
  have hN : DP fun c : Fin 1 → V => InChang (c 0) := by prove_def
  obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op_class hN φ
  obtain ⟨α₀, hα₀, hcα⟩ := exists_Vs_bound (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (n + 1) → V)
  obtain ⟨Θ, hΘ, h2, h3, -⟩ := exists_closed_stage isReg_omega hα₀ hG hGo
  have hin : ∀ i, (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (n + 1) → V) i ∈ Vs Θ :=
    fun i => Vs_mono hα₀ hΘ.1 ((hα₀.subset_iff hΘ.1).2 (.inl h2)) _ (hcα i)
  have ha : (a : V) ∈ Vs Θ := by simpa using hin (Fin.last n)
  have hd : ∀ i, (d i : V) ∈ Vs Θ := fun i => by simpa using hin i.castSucc
  obtain ⟨γ, hγ, h4⟩ := InChang.exists_bound (Vs Θ)
  let e := InL.emb (funcs omega γ)
  have hsub : ∀ {x : V}, InL (funcs omega γ) x → InChang x := fun h => ⟨γ, hγ, h⟩
  -- the part of the Chang model in `V_Θ` is an element of `L(γ^ω)`
  obtain ⟨M, hM⟩ : ∃ M, e M = sep (Vs Θ) InChang := by
    obtain ⟨Θ', hΘ'⟩ := InL.exists_ord (funcs omega γ) hΘ.1
    have h5 : IsOrd Θ' := (InL.emb _).isOrd_iff.1 (hΘ' ▸ hΘ.1)
    refine ⟨Vs Θ', (InL.map_Vs _ h5).trans (SetModel.ext fun x => ?_)⟩
    have h6 : (Θ' : V) = Θ := hΘ'
    rw [h6, mem_sep, mem_sep]
    exact and_congr_right fun hx => ⟨hsub, h4 x hx⟩
  let d' : Fin n → classSub (InL (funcs omega γ)) := fun i => ⟨d i, h4 _ (hd i) (d i).property⟩
  let a' : classSub (InL (funcs omega γ)) := ⟨a, h4 _ ha a.property⟩
  have hdef : DP fun c : Fin 1 → classSub (InL (funcs omega γ)) =>
      RIn M φ (Fin.append d' fun _ => c 0) := by
    refine (DP.rIn φ (f := fun _ => M) (v := Fin.append (fun i _ => d' i) fun _ c => c 0)
      (.const _) ?_).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · exact Fin.addCases (fun i => by simpa using DT.const _) fun i => by simpa using DT.var _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  let b := sep a' fun x => RIn M φ (Fin.append d' fun _ => x)
  refine ⟨⟨b, hsub b.property⟩, fun x => ?_⟩
  have key : ∀ x : classSub (InL (funcs omega γ)), (x : V) ∈ (a : V) →
      (RIn M φ (Fin.append d' fun _ => x) ↔ P ⟨x, hsub x.property⟩) := fun x hx => by
    have h5 : ∀ i, (fun i => e ((Fin.append d' fun _ => x : Fin (n + 1) → _) i)) i =
        ((Fin.append d fun _ => ⟨x, hsub x.property⟩ : Fin (n + 1) → Chang V) i : V) := fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [e, d']
    have h6 := h1 Θ hΘ h3 (fun i => ((Fin.append d fun _ => ⟨x, hsub x.property⟩ :
      Fin (n + 1) → Chang V) i : V)) fun i => (mem_sep hN).2 ⟨?_, Subtype.property _⟩
    · refine ((e.rIn_iff φ _).symm.trans ?_).trans
        ((h6.trans (rC_iff φ _)).trans (hφ fun _ => ⟨x, hsub x.property⟩).symm)
      rw [hM]; exact iff_of_eq (congrArg _ (funext h5))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hd i
      · simpa using isTrans_Vs hΘ.1 _ ha _ hx
  rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
  constructor
  · intro hx
    obtain ⟨y, hy, h5⟩ := e.mem_map.1 (show (x : V) ∈ e b from hx)
    obtain ⟨h6, h7⟩ := (mem_sep hdef).1 hy
    have h8 : (y : V) ∈ (a : V) := e.mem_iff.2 h6
    have h9 := (key y h8).1 h7
    have h10 : x = ⟨y, hsub y.property⟩ := Subtype.ext h5
    exact ⟨h10 ▸ h8, h10 ▸ h9⟩
  · rintro ⟨h5, h6⟩
    have h7 : InL (funcs omega γ) x := h4 _ (isTrans_Vs hΘ.1 _ ha _ h5) x.property
    have h8 : (⟨x, h7⟩ : classSub (InL (funcs omega γ))) ∈ b :=
      (mem_sep hdef).2 ⟨SetModel.coe_mem_coe.1 h5, (key ⟨x, h7⟩ h5).2 h6⟩
    exact e.mem_iff.2 h8

end InChang

/-- **The Chang model is a model of ZF.** -/
instance isZF_chang : IsZF (Chang V) :=
  isZF_classSub (by prove_def) (fun _ _ => InChang.mem) (InChang.ord isOrd_omega)
    (fun _ hP a => InChang.exists_sep hP a) fun a => by
      obtain ⟨γ, hγ, h⟩ := InChang.exists_bound a
      obtain ⟨α, hα, h'⟩ := InL.exists_bound (X := funcs omega γ) a
      exact ⟨Lv (funcs omega γ) α, ⟨γ, hγ, inL_Lv hα⟩, fun x hx hxC => h' x hx (h x hx hxC)⟩

/-- The inclusion of the Chang model, as an end embedding. -/
def Chang.emb (V : Type u) [L.Structure V] [IsZF V] : EndEmb (Chang V) V :=
  classEmb fun _ _ => InChang.mem

@[simp] theorem Chang.emb_apply (x : Chang V) : Chang.emb V x = x := rfl

/-- A transitive class model of ZF that contains the ordinals and the countable sequences of
ordinals contains the Chang model. -/
theorem InChang.of_class {M : V → Prop} (hM : ∀ x y, M x → y ∈ x → M y) (hO : ∀ β, IsOrd β → M β)
    (hs : ∀ β s, IsOrd β → IsFunc s omega β → M s) [IsZF (classSub M)] (hx : InChang x) : M x := by
  obtain ⟨β, hβ, hx⟩ := hx
  let e := classEmb hM
  have h1 : e (funcs omega ⟨β, hO β hβ⟩) = funcs omega β := by
    have h := e.map_funcs_of_forall (x := omega) (y := ⟨β, hO β hβ⟩) fun f hf => by
      rw [e.map_omega] at hf; exact ⟨⟨f, hs β f hβ hf⟩, rfl⟩
    rwa [e.map_omega] at h
  obtain ⟨y, rfl⟩ := InL.exists_of_emb e (fun α hα => ⟨⟨α, hO α hα⟩, rfl⟩) ⟨_, h1⟩ hx
  exact y.property

end Larson2012
