module

public import Larson2012.HomogeneousSets.IntermediateModels
public import SetModel.UniversallyBaire.CollapseReduction
public import SetModel.UniversallyBaire.MissedNames
public import SetModel.Forcing.BoxExtension
public import SetModel.Forcing.SymmetricChain

/-!
# The truth of a formula in the models `V[r]`

Let `r` be a real of a generic extension `V[G]`, and let `ψ` be a formula.

* `AdjSat G ψ r x`: the formula `ψ` holds in `V[r]` at `r` and `x ∈ V`. `adjSat_map_iff`: the model
  `V[r]` is the same in all generic extensions of `V` that contain `r`. `adjSat_chk_iff`: for
  `r ∈ V` it is `V`.
* `SatF ψ x P R τ p`: the condition `p` belongs to a value `b` of the subalgebra that is generated
  by the values `[[z ∈ τ]]`, and `b` forces, for this subalgebra, that `ψ` holds at the real of `τ`
  and at `x`. This is definable in the variables `P`, `R`, `τ`, `p`. `adjSat_rdn_iff`: the formula
  `ψ` holds in `V[r]` at the real `r` of `τ` if and only if some condition `p ∈ G` has this
  property.
* `satCode ψ x δ`: the set of the tuples `(P, R, P(P), τ, p)` with this property, for partial orders
  `(P, R) ∈ V_δ`. The formula `AtCode` says that the real `r` is given by a tuple of this set and a
  filter that meets all dense sets of `V`. `holdsAt_atF_iff`: in the extensions by the partial
  orders in `V_δ` it says that `ψ` holds in `V[r]` at `r` and `x`. `holdsAt_atF_iff_holdsAt`: in `V`
  it says that `ψ` holds at `r` and `x`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Larson2012

universe u

section Truth

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℚ : ForcingNotion V}
  {ψ : L.BoundedFormula Empty 2}

/-! ### The truth in `V[r]` -/

/-- The formula `ψ` holds in the model `V[r]` at `r` and `x`. -/
def AdjSat (G : Generic ℙ) (ψ : L.BoundedFormula Empty 2) (r : G.Ext) (x : V) : Prop :=
  ∀ r₀ x₀ : Adj G r, r₀.val = r → x₀.val = G.chkEmb x → HoldsAt ψ r₀ x₀

theorem inAdj_self (G : Generic ℙ) (r : G.Ext) : InAdj G r r := ⟨∅, isOrd_empty, inL_right _ _⟩

theorem inAdj_chk (G : Generic ℙ) (r : G.Ext) (x : V) : InAdj G r (G.chkEmb x) := by
  obtain ⟨α, hα, h⟩ := exists_Vs_bound ![x]
  exact ⟨α, hα, (inL_left _ _).mem (G.chkEmb.mem_iff.2 (h 0))⟩

theorem adjSat_iff {G : Generic ℙ} {r : G.Ext} {x : V} {r₀ x₀ : Adj G r} (hr : r₀.val = r)
    (hx : x₀.val = G.chkEmb x) : AdjSat G ψ r x ↔ HoldsAt ψ r₀ x₀ := by
  refine ⟨fun h => h r₀ x₀ hr hx, fun h r₁ x₁ hr₁ hx₁ => ?_⟩
  obtain rfl : r₁ = r₀ := Subtype.ext (hr₁.trans hr.symm)
  obtain rfl : x₁ = x₀ := Subtype.ext (hx₁.trans hx.symm)
  exact h

/-- **The model `V[r]` does not depend on the generic extension.** -/
theorem adjSat_map_iff {G : Generic ℙ} {H : Generic ℚ} (E : EndEmb H.Ext G.Ext)
    (hE : ∀ x, E (H.chkEmb x) = G.chkEmb x) {r : H.Ext} {x : V} :
    AdjSat G ψ (E r) x ↔ AdjSat H ψ r x := by
  have hO : ∀ α : G.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd hα
    exact ⟨_, hE β⟩
  have h1 : ∀ z, InAdj G (E r) (E z) ↔ InAdj H r z := fun z =>
    exists_congr fun α => and_congr_right fun _ => by
      rw [← hE, ← E.map_opair, E.inL_iff hO]
  have h2 : ∀ w, InAdj G (E r) w → ∃ z, w = E z := fun w ⟨α, _, h⟩ =>
    E.exists_of_inL hO (X := opair (H.chkEmb (Vs α)) r) (by rwa [E.map_opair, hE])
  let e : Adj H r ≃[L] Adj G (E r) :=
    equivOfMem (Equiv.ofBijective (fun z => ⟨E z, (h1 z).2 z.property⟩)
      ⟨fun _ _ h => Subtype.ext (E.inj (congrArg Subtype.val h)), fun w => by
        obtain ⟨z, hz⟩ := h2 w w.property
        exact ⟨⟨z, (h1 z).1 (hz ▸ w.property)⟩, Subtype.ext hz.symm⟩⟩) fun _ _ =>
      coe_mem_coe.symm.trans (E.mem_iff.trans coe_mem_coe)
  let r₀ : Adj H r := ⟨r, inAdj_self H r⟩
  let x₀ : Adj H r := ⟨H.chkEmb x, inAdj_chk H r x⟩
  rw [adjSat_iff (r₀ := r₀) (x₀ := x₀) rfl rfl, adjSat_iff (r₀ := e r₀) (x₀ := e x₀) rfl (hE x)]
  rw [HoldsAt, HoldsAt, ← realize_equiv e]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext i; fin_cases i <;> rfl))

/-- For `r ∈ V`, the model `V[r]` is `V`. -/
theorem adjSat_chk_iff {G : Generic ℙ} {r x : V} :
    AdjSat G ψ (G.chkEmb r) x ↔ HoldsAt ψ r x := by
  let M : G.Ext → Prop := fun z => ∃ y, z = G.chkEmb y
  let e₀ : V ≃[L] classSub M :=
    equivOfMem (Equiv.ofBijective (fun y => ⟨G.chkEmb y, y, rfl⟩)
      ⟨fun _ _ h => G.chkEmb.inj (congrArg Subtype.val h), fun z =>
        z.property.imp fun _ h => Subtype.ext h.symm⟩) fun _ _ =>
      coe_mem_coe.symm.trans G.chkEmb.mem_iff
  have : IsZF (classSub M) := .of_equiv e₀
  have h1 : ∀ z, InAdj G (G.chkEmb r) z → M z := fun z hz =>
    hz.of_isZF (M := M) (fun u v ⟨y, hy⟩ hv => by
      obtain ⟨w, -, hw⟩ := G.chkEmb.mem_map.1 (hy ▸ hv)
      exact ⟨w, hw⟩) (fun y => ⟨y, rfl⟩) ⟨r, rfl⟩
  let e : V ≃[L] Adj G (G.chkEmb r) :=
    equivOfMem (Equiv.ofBijective (fun y => ⟨G.chkEmb y, inAdj_chk G _ y⟩)
      ⟨fun _ _ h => G.chkEmb.inj (congrArg Subtype.val h), fun z =>
        (h1 z z.property).imp fun _ h => Subtype.ext h.symm⟩) fun _ _ =>
      coe_mem_coe.symm.trans G.chkEmb.mem_iff
  rw [adjSat_iff (r₀ := e r) (x₀ := e x) rfl rfl, HoldsAt, HoldsAt, ← realize_equiv e]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext i; fin_cases i <;> rfl))

/-! ### Definability in the partial order -/

/-- The condition `p` of `(P, R)` forces `φ` at the set with the name `t` and at `c`. -/
def ForcesAt (φ : L.BoundedFormula Empty 2) (P R p t c : V) : Prop := Forces P R φ p ![t, chk c]

@[defn] protected theorem DP.forcesAt (φ : L.BoundedFormula Empty 2) {n : ℕ}
    {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun d => ForcesAt φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) := by
  refine (DP.forces φ (v := ![f₄, fun d => chk (f₅ d)]) h₁ h₂ h₃ ?_).congr fun d =>
    iff_of_eq (congrArg (Forces (f₁ d) (f₂ d) φ (f₃ d)) ?_)
  · intro i; fin_cases i
    · exact h₄
    · exact DT.chk h₅
  · ext i; fin_cases i <;> rfl

theorem holdsAt_iff_forcesAt (φ : L.BoundedFormula Empty 2) (G : Generic ℙ) (t c : V) :
    HoldsAt φ (G.val t) (G.chkEmb c) ↔ ∃ p, p ∈ G ∧ ForcesAt φ ℙ.P ℙ.R p t c := by
  have h := G.realize_iff φ ![t, chk c]
  rwa [show (fun i => G.val ((![t, chk c] : Fin 2 → V) i)) = ![G.val t, G.chkEmb c] from by
    ext i; fin_cases i <;> rfl] at h

theorem forcesAt_iff [Countable V] {φ : L.BoundedFormula Empty 2} {p t c : V} :
    ForcesAt φ ℙ.P ℙ.R p t c ↔
      p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → HoldsAt φ (H.val t) (H.chkEmb c) := by
  rw [ForcesAt, forces_iff]
  refine and_congr_right fun _ => forall_congr' fun H => forall_congr' fun _ => ?_
  rw [show (fun i => H.val ((![t, chk c] : Fin 2 → V) i)) = ![H.val t, H.chkEmb c] from by
    ext i; fin_cases i <;> rfl]
  exact Iff.rfl

theorem uP_bTrue : UP.{u} fun _ (v : Fin 2 → _) => BTrue (v 0) (v 1) := by prove_up

/-- A formula that says that a code is true at a set. -/
noncomputable def btF : L.BoundedFormula Empty 2 := (exists_holdsAt.{u} uP_bTrue).choose

theorem holdsAt_btF {A : Type u} [L.Structure A] [IsZF A] {r c : A} :
    HoldsAt btF.{u} r c ↔ BTrue r c := (exists_holdsAt.{u} uP_bTrue).choose_spec ⟨A⟩ r c

/-- The value `[[c]]` of the code `c`, for the partial order `(P, R)` and the name `t`. -/
noncomputable def btSetOf (P R t c : V) : V :=
  sep P fun p => ForcesAt btF.{u} P R p t c

@[defn] protected theorem DT.btSetOf {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun d => btSetOf (f₁ d) (f₂ d) (f₃ d) (f₄ d) := by
  unfold Larson2012.btSetOf; prove_def

theorem btSetOf_eq [Countable V] (t c : V) : btSetOf ℙ.P ℙ.R t c = btSet ℙ t c := by
  refine ext fun p => ?_
  rw [btSetOf, mem_sep, mem_btSet, forcesAt_iff]
  simp only [holdsAt_btF]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The nonzero elements of the subalgebra, for the partial order `(P, R)` and the name `t`. -/
noncomputable def subPOf (P R t : V) : V :=
  sep (power P) fun b => b ≠ ∅ ∧ ∃ c, b = btSetOf P R t c

@[defn] protected theorem DT.subPOf {n : ℕ} {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DT fun d => subPOf (f₁ d) (f₂ d) (f₃ d) := by
  unfold Larson2012.subPOf; prove_def

/-- The inclusion relation of the subalgebra. -/
noncomputable def subROf (P R t : V) : V :=
  sep (prod (subPOf P R t) (subPOf P R t)) fun z => pfst z ⊆ psnd z

@[defn] protected theorem DT.subROf {n : ℕ} {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DT fun d => subROf (f₁ d) (f₂ d) (f₃ d) := by
  unfold Larson2012.subROf; prove_def

theorem subPOf_eq [Countable V] (t : V) : subPOf ℙ.P ℙ.R t = subP ℙ t := by
  simp only [subPOf, btSetOf_eq]; rfl

theorem subROf_eq [Countable V] (t : V) : subROf ℙ.P ℙ.R t = subR ℙ t := by
  simp only [subROf, subPOf_eq]; rfl

/-- A name for the subset of `X` with the name `t`, for the subalgebra. -/
noncomputable def subNm (P R t X : V) : V :=
  selN (sep (prod X (subPOf P R t)) fun w => psnd w = btSetOf P R t (chk (pfst w)))

@[defn] protected theorem DT.subNm {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun d => subNm (f₁ d) (f₂ d) (f₃ d) (f₄ d) := by
  unfold Larson2012.subNm; prove_def

theorem subEmb_subNm [Countable V] (G : Generic ℙ) {t X : V} (hr : G.val t ⊆ G.chkEmb X) :
    subEmb G t ((subGen G t).val (subNm ℙ.P ℙ.R t X)) = G.val t := by
  refine ext fun u => ?_
  have h1 : ∀ x b, opair x b ∈ sep (prod X (subPOf ℙ.P ℙ.R t))
      (fun w => psnd w = btSetOf ℙ.P ℙ.R t (chk (pfst w))) ↔
        (x ∈ X ∧ b ∈ subP ℙ t) ∧ b = btSet ℙ t (chk x) := fun x b => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, subPOf_eq, btSetOf_eq]
  have h2 : ∀ x, btSet ℙ t (chk x) ∈ subGen G t ↔ G.chkEmb x ∈ G.val t := fun x =>
    (mem_subGen_iff G t).trans (EndEmb.bTrue_chk _)
  rw [EndEmb.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, b, h3, hb, rfl⟩ := (subGen G t).mem_sel.1 hw
    obtain ⟨-, rfl⟩ := (h1 x b).1 h3
    rw [← Generic.chkEmb_apply, subEmb_chk]
    exact (h2 x).1 hb
  · intro hu
    obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 (hr u hu)
    have h3 := (h2 x).2 hu
    exact ⟨_, (subGen G t).mem_sel.2 ⟨x, _, (h1 _ _).2 ⟨⟨hx, h3.1⟩, rfl⟩, h3, rfl⟩,
      (subEmb_chk G t x).symm⟩

/-- A name for the real that is given by the relation `τ` between conditions and pairs. -/
noncomputable def rdnN (τ : V) : V := selN (repl τ fun z => opair (psnd z) (pfst z))

@[defn] protected theorem DT.rdnN {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun d => rdnN (f d) := by unfold Larson2012.rdnN; prove_def

theorem val_rdnN {τ : V} (hτ : Coh ℙ.P ℙ.R τ) (G : Generic ℙ) :
    G.val (rdnN τ) = rdn (G.chkEmb τ) G.gen := by
  refine ext fun u => ?_
  have h1 : u ∈ G.val (rdnN τ) ↔ _ := G.mem_sel
  rw [h1, rdn, mem_sep, ← G.chkEmb.map_omega, ← G.chkEmb.map_prod]
  constructor
  · rintro ⟨x, p, h2, hp, rfl⟩
    obtain ⟨z, hz, h3⟩ := (mem_repl).1 h2
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 (hτ.1 z hz)
    rw [pfst_opair, psnd_opair] at h3
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    exact ⟨G.chkEmb.mem_iff.2 hw, _, G.chk_mem_gen.2 hp, by
      rw [← Generic.chkEmb_apply, ← Generic.chkEmb_apply, ← G.chkEmb.map_opair]
      exact G.chkEmb.mem_iff.2 hz⟩
  · rintro ⟨hu, q, hq, h2⟩
    obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 hu
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hq
    rw [← Generic.chkEmb_apply, ← G.chkEmb.map_opair, G.chkEmb.mem_iff] at h2
    exact ⟨x, p, (mem_repl).2 ⟨_, h2, by rw [pfst_opair, psnd_opair]⟩, hp, rfl⟩

/-- The condition `p` belongs to an element of the subalgebra generated by the real of `τ` that
forces `ψ` at this real and at `x`. -/
def SatF (ψ : L.BoundedFormula Empty 2) (x P R τ p : V) : Prop :=
  ∃ b, b ∈ subPOf P R (rdnN τ) ∧ p ∈ b ∧ ForcesAt ψ (subPOf P R (rdnN τ)) (subROf P R (rdnN τ))
    b (subNm P R (rdnN τ) (prod omega omega)) x

@[defn] protected theorem DP.satF (ψ : L.BoundedFormula Empty 2) {n : ℕ}
    {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun d => SatF ψ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) := by
  unfold Larson2012.SatF; prove_def

/-- **The truth lemma for `V[r]`.** -/
theorem adjSat_rdn_iff [Countable V] (G : Generic ℙ) {τ x : V} (hτ : Coh ℙ.P ℙ.R τ) :
    AdjSat G ψ (rdn (G.chkEmb τ) G.gen) x ↔ ∃ p, p ∈ G ∧ SatF ψ x ℙ.P ℙ.R τ p := by
  obtain ⟨t, ht⟩ : ∃ t, t = rdnN τ := ⟨_, rfl⟩
  have h1 : G.val t = rdn (G.chkEmb τ) G.gen := ht ▸ val_rdnN hτ G
  have hr : G.val t ⊆ G.chkEmb (prod omega omega) := fun u hu => by
    rw [h1] at hu
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega]
    exact ((mem_sep).1 hu).1
  let H := subGen G t
  let σ : V := subNm ℙ.P ℙ.R t (prod omega omega)
  have h2 : (adjEquiv hr (H.val σ)).val = G.val t := subEmb_subNm G hr
  have h3 : (adjEquiv hr (H.chkEmb x)).val = G.chkEmb x := subEmb_chk G t x
  rw [← h1, adjSat_iff h2 h3]
  have h4 : HoldsAt ψ (adjEquiv hr (H.val σ)) (adjEquiv hr (H.chkEmb x)) ↔
      HoldsAt ψ (H.val σ) (H.chkEmb x) := by
    rw [HoldsAt, HoldsAt, ← realize_equiv (adjEquiv hr)]
    exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (by ext i; fin_cases i <;> rfl))
  rw [h4, holdsAt_iff_forcesAt]
  simp only [SatF, ← ht, subPOf_eq, subROf_eq]
  constructor
  · rintro ⟨b, ⟨hb, p, hp, hpb⟩, h7⟩
    exact ⟨p, hp, b, hb, hpb, h7⟩
  · rintro ⟨p, hp, b, hb, hpb, h7⟩
    exact ⟨b, ⟨hb, p, hp, hpb⟩, h7⟩

/-! ### The code of the truths in the models `V[r]` -/

/-- The tuple of a partial order, a set of subsets of it, a name and a condition. -/
noncomputable def tupC (P R D τ p : V) : V := opair P (opair R (opair D (opair τ p)))

@[defn] protected theorem DT.tupC {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun d => tupC (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) := by
  unfold Larson2012.tupC; prove_def

/-- The set of the tuples `(P, R, P(P), τ, p) ∈ V_δ` such that the condition `p` of the partial
order `(P, R)` decides that `ψ` holds in `V[r]` at the real `r` of `τ` and at `x`. -/
noncomputable def satCode (ψ : L.BoundedFormula Empty 2) (x δ : V) : V :=
  sep (Vs δ) fun z => ∃ P R τ p, z = tupC P R (power P) τ p ∧ IsPoset P R ∧ Coh P R τ ∧
    SatF ψ x P R τ p

theorem mem_satCode {x δ z : V} : z ∈ satCode ψ x δ ↔ z ∈ Vs δ ∧ ∃ P R τ p,
    z = tupC P R (power P) τ p ∧ IsPoset P R ∧ Coh P R τ ∧ SatF ψ x P R τ p := by
  rw [satCode, mem_sep (by unfold IsPoset; prove_def)]

end Truth

section Codes

variable {A : Type u} [L.Structure A] [IsZF A]

/-- The set `r` is given by a tuple of the set `c` and a filter that meets the dense sets of the
tuple. -/
def AtCode (r c : A) : Prop := ∃ P R D τ p s, opair P (opair R (opair D (opair τ p))) ∈ c ∧
  GenIn P R D s ∧ p ∈ s ∧ r = rdn τ s

theorem uP_atCode : UP.{u} fun _ (d : Fin 2 → _) => AtCode (d 0) (d 1) := by
  unfold AtCode GenIn; prove_up

/-- A formula that says that a real is given by a tuple of a set and a filter. -/
noncomputable def atF : L.BoundedFormula Empty 2 := (exists_holdsAt.{u} uP_atCode).choose

theorem holdsAt_atF {r c : A} : HoldsAt atF.{u} r c ↔ AtCode r c :=
  (exists_holdsAt.{u} uP_atCode).choose_spec ⟨A⟩ r c

end Codes

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}
  {ψ : L.BoundedFormula Empty 2} {δ x : V}

/-- **The code of the truths in the models `V[r]`.** -/
theorem holdsAt_atF_iff (hδ : IsLim δ) (hω : omega ∈ δ) (G : Generic ℙ) (hP : ℙ.P ∈ Vs δ)
    (hR : ℙ.R ∈ Vs δ) {r : G.Ext} (hr : r ∈ Rl G.Ext) :
    HoldsAt atF.{u} r (G.chkEmb (satCode ψ x δ)) ↔ AdjSat G ψ r x := by
  rw [holdsAt_atF]
  constructor
  · rintro ⟨P, R, D, τ, p, s, h1, h2, hp, rfl⟩
    obtain ⟨z, hz, h3⟩ := G.chkEmb.mem_map.1 h1
    obtain ⟨-, P, R, τ, p, rfl, hPR, hτ, h4⟩ := mem_satCode.1 hz
    simp only [tupC, G.chkEmb.map_opair, opair_inj] at h3
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
    obtain ⟨k, hk⟩ := (G.chkEmb.genIn_iff (ℚ := ⟨P, R, hPR⟩)).1 h2
    have hk' : ∀ q, G.chkEmb q ∈ s ↔ q ∈ k := fun q => (hk _).trans
      ⟨fun ⟨q', h, h'⟩ => G.chkEmb.eq_iff.1 h' ▸ h, fun h => ⟨q, h, rfl⟩⟩
    let E : EndEmb k.Ext G.Ext := Generic.evEmb G.chkEmb hk'
    have hE : ∀ x, E (k.chkEmb x) = G.chkEmb x := fun x => Generic.evEmb_chk G.chkEmb hk' x
    have h5 : E k.gen = s := ext fun u => by
      rw [E.mem_map, hk]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨q, hq, rfl⟩ := k.mem_gen.1 hw
        exact ⟨q, hq, hE q⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, k.chk_mem_gen.2 hq, (hE q).symm⟩
    rw [← h5, ← hE, ← E.map_rdn, adjSat_map_iff E hE, adjSat_rdn_iff k hτ]
    exact ⟨p, (hk' p).1 hp, h4⟩
  · intro h
    obtain ⟨τ, hτ, h2, -⟩ := exists_coh_rdn G (mem_Rl.1 hr)
    rw [← h2, adjSat_rdn_iff G hτ] at h
    obtain ⟨p, hp, h3⟩ := h
    have hωV := ord_mem_Vs hδ hω
    have hτV : τ ∈ Vs δ := isTrans_mem_Vs hδ hτ.1 (prod_mem_Vs hδ hP (prod_mem_Vs hδ hωV hωV))
    refine ⟨_, _, _, _, G.chkEmb p, G.gen, ?_, (G.chkEmb.genIn_iff (ℚ := ℙ)).2 ⟨G, fun u => ?_⟩,
      G.chk_mem_gen.2 hp, h2.symm⟩
    · simp only [← G.chkEmb.map_opair]
      refine G.chkEmb.mem_iff.2 (mem_satCode.2 ⟨?_, ℙ.P, ℙ.R, τ, p, rfl, ℙ.isPoset, hτ, h3⟩)
      exact opair_mem_Vs hδ hP (opair_mem_Vs hδ hR (opair_mem_Vs hδ (power_mem_Vs hδ hP)
        (opair_mem_Vs hδ hτV (isTrans_Vs hδ.1 _ hP p (G.mem_P hp)))))
    · exact G.mem_gen

omit [Countable V] in
/-- The orders `Col(ω, <β)`, for `β < δ`, belong to `V_δ`. -/
theorem colR_mem_Vs {β : V} (hl : IsLim δ) (hω : omega ∈ δ) (hβ : β ∈ δ) : colR β ∈ Vs δ := by
  have h1 := colP_mem_Vs hl hω hβ
  exact isTrans_mem_Vs hl (fun z hz => ((mem_sep (by prove_def)).1 hz).1) (prod_mem_Vs hl h1 h1)

/-- **The code of the truths, in `V`.** The formula `atF` with the parameter `satCode ψ x δ` defines
the set of the reals `r` with `ψ(r, x)`. -/
theorem holdsAt_atF_iff_holdsAt (hδ : IsLim δ) (hω : omega ∈ δ) {r : V} (hr : r ∈ Rl V) :
    HoldsAt atF.{u} r (satCode ψ x δ) ↔ HoldsAt ψ r x := by
  -- the extension by a partial order with one element is `V`
  have h0 := empty_mem_lim hδ
  have hP := colP_mem_Vs hδ hω h0
  have hR := colR_mem_Vs hδ hω h0
  obtain ⟨p, hp⟩ := (levyCol (∅ : V)).isPoset.1
  obtain ⟨G, hG⟩ := exists_generic (levyCol ∅) hp
  have hg : ∀ q, EndEmb.id V q ∈ colP (∅ : V) ↔ q ∈ G := fun q =>
    ⟨fun hq => by rw [show q = p from (eq_empty_of_mem_colP hq).trans
      (eq_empty_of_mem_colP hp).symm]; exact hG, fun hq => G.mem_P hq⟩
  let E : EndEmb G.Ext V := Generic.evEmb (EndEmb.id V) hg
  have hE : ∀ y, E (G.chkEmb y) = y := Generic.evEmb_chk (EndEmb.id V) hg
  let e : V ≃[L] G.Ext := equivOfMem (Equiv.ofBijective G.chkEmb
    ⟨fun _ _ h => G.chkEmb.inj h, fun y => ⟨E y, E.inj (hE _)⟩⟩) fun _ _ => G.chkEmb.mem_iff
  rw [← adjSat_chk_iff (G := G) (ψ := ψ) (x := x),
    ← holdsAt_atF_iff hδ hω G hP hR (G.chkEmb.mem_Rl_iff.2 hr),
    HoldsAt, HoldsAt, ← realize_equiv e]
  exact iff_of_eq (congrArg (atF.Realize Empty.elim) (by ext i; fin_cases i <;> rfl))

end Main

end Larson2012
