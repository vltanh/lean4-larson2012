module

public import Larson2012.Basic.ChangModel.Comparison
public import Larson2012.Basic.ChangModel.Definability
public import SetModel.Suslin.LargerModel
public import SetModel.HODWoodin.ConeExtender

/-!
# The sets of the Chang model of a collapse extension are definable in small extensions

Let `U` look like an extension of `W` by `Col(ω, <κ)` (`CollapseLike`). For a set `A` in the Chang
model of `U`, there is an extension `W'` of `W` by a forcing of `V_κ` that contains a parameter `c`
from which `A` is defined in the Chang model of `U` (`CollapseLike.exists_definition`). For a real
`x`, whether `x ∈ A` is then decided in each extension of `W'` that contains `x`, by one formula.

`CollapseLike.not_isZFC_chang`: the Chang model of `U` does not satisfy the axiom of choice. With
the axiom of choice there would be an injection of the reals into the ordinals in the Chang model.
It would be defined from a parameter of some `W'`, so that all reals of `U` would be in `W'`. The
reals of `W'` are countable in `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-- The statement that `x` belongs to the set that is defined ordinally from the parameters coded by
`c`. -/
def DefMem (M : ZModel.{u}) (c x : M) : Prop :=
  x ∈ odc (pfst (pfst c)) (psnd (pfst c)) (pfst (psnd c)) (psnd (psnd c))

@[defnu] protected theorem UP.defMem {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun M c => DefMem M (f M c) (g M c) := by
  unfold DefMem; prove_up

/-- In the Chang model, `x` belongs to the set that is defined ordinally from the parameters coded
by `c`. -/
def DefChang {U : Type u} [L.Structure U] [IsZF U] (c x : U) : Prop :=
  relP (InChang (V := U)) (fun M (d : Fin 2 → M) => DefMem M (d 0) (d 1)) ![c, x]

theorem DefChang.inChang {U : Type u} [L.Structure U] [IsZF U] {c x : U} (h : DefChang c x) :
    InChang x := h.1 1

theorem defChang_coe {U : Type u} [L.Structure U] [IsZF U] (c x : Chang U) :
    DefChang (c : U) (x : U) ↔ DefMem ⟨Chang U⟩ c x :=
  SetModel.relP_iff ![c, x] fun i => by fin_cases i <;> rfl

namespace CollapseLike

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  {e : EndEmb W U} {κ : W}

/-- **A definition of a set of the Chang model.** A set `A` in the Chang model of `U` is defined
there from a parameter that belongs to a small extension of `W`. -/
theorem exists_definition (h : CollapseLike e κ) {A : U} (hA : InChang A) :
    ∃ (W' : Type u) (_ : L.Structure W') (_ : IsZFC W') (_ : Countable W') (e' : EndEmb W' U)
      (κ' : W'), CollapseLike e' κ' ∧ ∃ c : W', InChang (e' c) ∧
        ∀ x : U, x ∈ A ↔ DefChang (e' c) x := by
  let j := Chang.emb U
  obtain ⟨β, s, hβ, hs, h1⟩ := Chang.isODS (⟨A, hA⟩ : Chang U)
  obtain ⟨α, γ, n, hα, hγ, hn, h2⟩ := h1.exists_odc
  have hs' : IsFunc (j s) omega (j β) := by rw [← j.map_omega]; exact j.isFunc_iff.2 hs
  have hβ' : IsOrd (j β) := j.isOrd_iff.2 hβ
  obtain ⟨ℚ, hℚ, k, g, hg, a, ha⟩ := h.caught (j s) hs'.isFn fun m hm =>
    h.ord _ (hβ'.mem (hs'.app_mem hm))
  have hg' : ∀ q, e q ∈ g ↔ q ∈ k :=
    fun q => (hg _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E : EndEmb k.Ext U := Generic.evEmb e hg'
  have hE : ∀ x, E (k.val x) = ev g (e x) := fun x => Generic.evEmb_val e hg' x
  have h3 := h.small_ext hℚ k hg E hE
  obtain ⟨α', hα'⟩ := h3.ord _ (j.isOrd_iff.2 hα)
  obtain ⟨γ', hγ'⟩ := h3.ord _ (j.isOrd_iff.2 hγ)
  obtain ⟨n', hn'⟩ := h3.ord _ (j.isOrd_iff.2 (isOrd_of_mem_omega hn))
  have h4 : E (opair (opair (k.val a) α') (opair γ' n')) = j (opair (opair s α) (opair γ n)) := by
    simp only [EndEmb.map_opair]
    rw [hα', hγ', hn', hE, ← ha]
  refine ⟨k.Ext, inferInstance, inferInstance, inferInstance, E, _, h3,
    opair (opair (k.val a) α') (opair γ' n'), ?_, fun x => ?_⟩
  · rw [h4]; exact Subtype.property _
  · have h5 : ∀ hx : InChang x,
        (x ∈ A ↔ DefMem ⟨Chang U⟩ (opair (opair s α) (opair γ n)) ⟨x, hx⟩) :=
      fun hx => by
        rw [show x ∈ A ↔ (⟨x, hx⟩ : Chang U) ∈ (⟨A, hA⟩ : Chang U) from
          (SetModel.coe_mem_coe (x := ⟨x, hx⟩) (y := ⟨A, hA⟩)), h2]
        unfold DefMem; simp
    rw [h4]
    exact ⟨fun hx => (defChang_coe _ ⟨x, hA.mem hx⟩).2 ((h5 _).1 hx),
      fun hx => (h5 hx.inChang).2 ((defChang_coe _ ⟨x, hx.inChang⟩).1 hx)⟩

/-- **The axiom of choice fails in the Chang model of a collapse extension.** -/
theorem not_isZFC_chang [Countable U] (h : CollapseLike e κ) : ¬ IsZFC (Chang U) := by
  intro hAC
  let j := Chang.emb U
  obtain ⟨α, f, hα, hf, hfR, -⟩ := exists_ordinal_enum (Rl (Chang U))
  obtain ⟨W', _, _, _, e', κ', h', c, hc, hA⟩ := h.exists_definition f.property
  -- the reals of `U` belong to `W'`
  obtain ⟨Q, hQ, hQ'⟩ := exists_formula (n := 3) (Φ := fun M d =>
    ∃ y, DefMem M (d 0) (opair (d 1) y) ∧ d 2 ∈ y) (by prove_up)
  have hQd : ∀ {m : ℕ} {f : (Fin m → W') → W'} {w : (Fin m → W') → Fin 3 → W'}, DT f →
      (∀ i, DT fun d => w d i) → DP fun d => Q ⟨W'⟩ (f d) (w d) := UP.dp_cons hQ
  have hR : ∀ x, x ∈ Rl U → x ∈ e' (Rl W') := fun x hx => by
    have hx' : IsFunc x omega omega := mem_Rl.1 hx
    obtain ⟨x, rfl⟩ := Chang.exists_seq isOrd_omega hx'
    have hxR : x ∈ ran f := by
      rw [hfR, mem_Rl, ← j.isFunc_iff, j.map_omega]; exact hx'
    obtain ⟨ξ, hξ⟩ := mem_ran.1 hxR
    obtain ⟨ξ', hξα, h1⟩ := hf.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨ζ, hζ⟩ := h'.ord _ (j.isOrd_iff.2 (hα.mem hξα))
    let c' : Chang U := ⟨e' c, hc⟩
    have hfc : ∀ z : Chang U, DefMem ⟨Chang U⟩ c' z ↔ z ∈ f := fun z => by
      rw [← defChang_coe, ← hA]; exact SetModel.coe_mem_coe
    have key : ∀ (z : Chang U) (z' : W'), j z = e' z' →
        (Q ⟨W'⟩ κ' ![c, ζ, z'] ↔ z ∈ app f ξ) := fun z z' hz => by
      have h1 : ∀ i, e' (![c, ζ, z'] i) = (![c', ξ, z] i : Chang U) := fun i => by
        fin_cases i
        · rfl
        · exact hζ.symm
        · exact hz.symm
      rw [hQ' h', SetModel.relP_iff _ h1]
      constructor
      · rintro ⟨y, hy, hzy⟩
        obtain ⟨ξ₁, -, h2⟩ := hf.mem_iff.1 ((hfc _).1 hy)
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h2; exact hzy
      · exact fun hz => ⟨_, (hfc _).2 hξ, hz⟩
    have hx1 : e' (sep (prod omega omega) fun z => Q ⟨W'⟩ κ' ![c, ζ, z]) = j (app f ξ) := by
      refine e'.eq_of fun u => ⟨fun hu => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := j.mem_map.1 hu
        have h2 := hx'.1 _ hu
        rw [← e'.map_omega, ← e'.map_prod] at h2
        obtain ⟨z', hz', h3⟩ := e'.mem_map.1 h2
        exact ⟨z', (mem_sep).2 ⟨hz', (key z z' h3).2 hz⟩, h3⟩
      · rintro ⟨z', hz', rfl⟩
        obtain ⟨h2, h3⟩ := (mem_sep).1 hz'
        have h4 := (hQ' h' _).1 h3
        exact j.mem_iff.2 ((key ⟨e' z', h4.1 2⟩ z' rfl).1 h3)
    rw [← hx1, e'.mem_iff, mem_Rl, ← e'.isFunc_iff, hx1, e'.map_omega]; exact hx'
  have hV : Rl W' ∈ Vs κ' := isTrans_mem_Vs h'.inacc.1.1 (fun f hf => mem_power.2 (mem_Rl.1 hf).1)
    (power_mem_Vs h'.inacc.1.1 (prod_mem_Vs h'.inacc.1.1 (ord_mem_Vs h'.inacc.1.1 h'.inacc.2.1)
      (ord_mem_Vs h'.inacc.1.1 h'.inacc.2.1)))
  exact not_Rl_leC_omega ((leC_of_subset hR).trans
    (EndEmb.countable_of_sizeLt h'.omega1 (h'.inacc.sizeLt_of_mem hV)))

end CollapseLike

end Larson2012
