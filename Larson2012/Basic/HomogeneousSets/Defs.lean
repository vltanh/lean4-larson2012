module

public import Larson2012.Basic.StationaryTower.Defs
public import Larson2012.Basic.SetTheory.Measurable

/-!
# Towers of measures, homogeneously Suslin and universally Baire sets

The definitions of Section 8 of P. B. Larson, *Six lectures on the stationary tower*. The set `Z^i`
is `funcs i Z`, the set of the functions from `i` to `Z`, for `i < ω`. The set `ω^{<ω}` is
`FinSeq ω`. A set of reals is a subset of `Rl V = ω^ω`.

* `IsMeasTower Z μ`: Definition 8.1; `IsTowerUlt Z μ N c`: the structure `N` is the ultrapower
  `Ult(V, μ̄)`, and `c i f` is the element that is represented by `f : Z^i → V`.
* `CtblComplete Z μ`: Definition 8.2.
* `IsHomSuslin κ A`, `IsHomSuslinLt κ A`: Definition 8.5.
* `IsWHomSuslin κ A`, `IsWHomSuslinLt κ A`: Definition 8.6.
* `ComplProj ℙ S T γ`: the trees `S` and `T` on `ω × γ` project to complements after forcing with
  `ℙ`.
* `IsUBIn κ A`, `IsUBLt κ A`: Definition 8.11.

A tree on `ω × X` is a set of pairs of finite sequences of the same length (`IsTreeOn T X`), and
`proj T X` is its projection. In Definition 8.10 it is a set of finite sequences of pairs.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Towers of measures -/

/-- **Definition 8.1** (`def:8.1`). `⟨μ_i : i < ω⟩` is a **tower of measures** on the powers of `Z`:
each `μ_i` is an ultrafilter on `Z^i`, and for `i < j < ω` and `A ⊆ Z^i`, `A ∈ μ_i` if and only if
`{σ ∈ Z^j : σ ↾ i ∈ A} ∈ μ_j`. The paper prints "`∈ μ_i`" for the last membership. -/
def IsMeasTower (Z μ : V) : Prop :=
  (∀ i, i ∈ (omega : V) → IsComplUF (app μ i) omega (funcs i Z)) ∧
    ∀ i j, j ∈ (omega : V) → i ∈ j → ∀ A, A ⊆ funcs i Z →
      (A ∈ app μ i ↔ sep (funcs j Z) (fun σ => rst σ i ∈ A) ∈ app μ j)

@[defn] protected theorem DP.isMeasTower {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsMeasTower (f c) (g c) := by unfold Larson2012.IsMeasTower; prove_def

/-- **Definition 8.2** (`def:8.2`). The tower `⟨μ_i : i < ω⟩` is **countably complete**: for all
`A_i ∈ μ_i` there is a thread `σ ∈ Z^ω`, with `σ ↾ i ∈ A_i` for all `i < ω`. -/
def CtblComplete (Z μ : V) : Prop :=
  ∀ A, (∀ i, i ∈ (omega : V) → app A i ∈ app μ i) →
    ∃ σ, IsFunc σ omega Z ∧ ∀ i, i ∈ (omega : V) → rst σ i ∈ app A i

@[defn] protected theorem DP.ctblComplete {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => CtblComplete (f c) (g c) := by unfold Larson2012.CtblComplete; prove_def

/-- `N` is the ultrapower `Ult(V, μ̄)`, the limit of the ultrapowers `Ult(V, μ_i)`, and `c i f` is
the element `[f]_μ̄` for `f : Z^i → V`. The relation `R ∈ {∈, =}` holds of `[f]` and `[g]`, for
`f : Z^i → V` and `g : Z^j → V`, if and only if `{σ ∈ Z^k : f(σ ↾ i) R g(σ ↾ j)} ∈ μ_k`, where
`k = max{i, j} = i ∪ j`. These properties determine `N` and `c` up to a unique isomorphism. -/
structure IsTowerUlt (Z μ : V) (N : Type u) [L.Structure N] (c : V → V → N) : Prop where
  surj : ∀ u, ∃ i f, i ∈ (omega : V) ∧ IsFn f (funcs i Z) ∧ u = c i f
  mem_iff : ∀ i j f g, i ∈ (omega : V) → j ∈ (omega : V) → IsFn f (funcs i Z) →
    IsFn g (funcs j Z) → (c i f ∈ c j g ↔
      sep (funcs (i ∪ j) Z) (fun σ => app f (rst σ i) ∈ app g (rst σ j)) ∈ app μ (i ∪ j))
  eq_iff : ∀ i j f g, i ∈ (omega : V) → j ∈ (omega : V) → IsFn f (funcs i Z) →
    IsFn g (funcs j Z) → (c i f = c j g ↔
      sep (funcs (i ∪ j) Z) (fun σ => app f (rst σ i) = app g (rst σ j)) ∈ app μ (i ∪ j))

/-- `N` is the ultrapower `Ult(V, U)` for the ultrafilter `U` on `S`, and `c f` is the element
`[f]_U` for a function `f` on `S`. -/
structure IsUlt (S U : V) (N : Type u) [L.Structure N] (c : V → N) : Prop where
  surj : ∀ u, ∃ f, IsFn f S ∧ u = c f
  mem_iff : ∀ f g, IsFn f S → IsFn g S → (c f ∈ c g ↔ sep S (fun s => app f s ∈ app g s) ∈ U)
  eq_iff : ∀ f g, IsFn f S → IsFn g S → (c f = c g ↔ sep S (fun s => app f s = app g s) ∈ U)

/-- `Ult(V, U)` is **wellfounded** in the sense of `V`, for an ultrafilter `U` on `S`: no sequence
of functions in `V` represents a descending sequence. -/
def UltWF (S U : V) : Prop :=
  ¬ ∃ f, IsFn f omega ∧ (∀ k, k ∈ (omega : V) → IsFn (app f k) S) ∧
    ∀ k, k ∈ (omega : V) → sep S (fun s => app (app f (succ k)) s ∈ app (app f k) s) ∈ U

/-- `Ult(V, μ̄)` is **wellfounded** in the sense of `V`: no sequence `⟨(i_k, f_k) : k < ω⟩` in `V`,
with functions `f_k` on `Z^{i_k}`, represents a descending sequence. -/
def TowerWF (Z μ : V) : Prop :=
  ¬ ∃ e f, IsFunc e omega omega ∧ IsFn f omega ∧
    (∀ k, k ∈ (omega : V) → IsFn (app f k) (funcs (app e k) Z)) ∧
    ∀ k, k ∈ (omega : V) → sep (funcs (app e (succ k) ∪ app e k) Z) (fun σ =>
      app (app f (succ k)) (rst σ (app e (succ k))) ∈ app (app f k) (rst σ (app e k))) ∈
        app μ (app e (succ k) ∪ app e k)

/-! ### Homogeneously Suslin sets -/

/-- **Definition 8.5** (`def:8.5`). The set `A ⊆ ω^ω` is **`κ`-homogeneously Suslin**: for some set
`Z` there are `κ`-complete ultrafilters `μ_s` on `Z^{|s|}`, for `s ∈ ω^{<ω}`, such that `A` is the
set of the `x ∈ ω^ω` for which `⟨μ_{x ↾ i} : i < ω⟩` is a countably complete tower. -/
def IsHomSuslin (κ A : V) : Prop :=
  A ⊆ Rl V ∧ ∃ Z μ : V, (∀ s, s ∈ FinSeq (omega : V) → IsComplUF (app μ s) κ (funcs (dom s) Z)) ∧
    ∀ x, x ∈ Rl V → (x ∈ A ↔ IsMeasTower Z (lam omega fun i => app μ (rst x i)) ∧
      CtblComplete Z (lam omega fun i => app μ (rst x i)))

@[defn] protected theorem DP.isHomSuslin {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsHomSuslin (f c) (g c) := by unfold Larson2012.IsHomSuslin; prove_def

/-- **Definition 8.5** (`def:8.5-lt`). `A` is **`<κ`-homogeneously Suslin**: it is
`γ`-homogeneously Suslin for all cardinals `γ < κ`. -/
def IsHomSuslinLt (κ A : V) : Prop := ∀ γ, γ ∈ κ → IsCard γ → IsHomSuslin γ A

@[defn] protected theorem DP.isHomSuslinLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsHomSuslinLt (f c) (g c) := by unfold Larson2012.IsHomSuslinLt; prove_def

/-- **Definition 8.6** (`def:8.6`). The set `A ⊆ ω^ω` is **`κ`-weakly homogeneously Suslin**: for
some set `Z` there are `κ`-complete ultrafilters `μ_{s,t}` on `Z^{|s|}`, for `s, t ∈ ω^{<ω}` of the
same length, such that `A` is the set of the `x ∈ ω^ω` for which there is a `y ∈ ω^ω` such that
`⟨μ_{x ↾ i, y ↾ i} : i < ω⟩` is a countably complete tower. The set is **weakly homogeneously
Suslin** if this holds for `κ = ℵ_1`; the paper prints "`ℵ_1`-homogeneously Suslin" here. -/
def IsWHomSuslin (κ A : V) : Prop :=
  A ⊆ Rl V ∧ ∃ Z μ : V, (∀ s t, s ∈ FinSeq (omega : V) → t ∈ FinSeq (omega : V) → dom s = dom t →
      IsComplUF (app μ (opair s t)) κ (funcs (dom s) Z)) ∧
    ∀ x, x ∈ Rl V → (x ∈ A ↔ ∃ y, y ∈ Rl V ∧
      IsMeasTower Z (lam omega fun i => app μ (opair (rst x i) (rst y i))) ∧
      CtblComplete Z (lam omega fun i => app μ (opair (rst x i) (rst y i))))

@[defn] protected theorem DP.isWHomSuslin {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsWHomSuslin (f c) (g c) := by unfold Larson2012.IsWHomSuslin; prove_def

/-- **Definition 8.6** (`def:8.6-lt`). `A` is **`<κ`-weakly homogeneously Suslin**: it is
`γ`-weakly homogeneously Suslin for all cardinals `γ < κ`. -/
def IsWHomSuslinLt (κ A : V) : Prop := ∀ γ, γ ∈ κ → IsCard γ → IsWHomSuslin γ A

@[defn] protected theorem DP.isWHomSuslinLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsWHomSuslinLt (f c) (g c) := by unfold Larson2012.IsWHomSuslinLt; prove_def

/-! ### The projective hierarchy -/

/-- `A` is a **coanalytic** set of reals: the complement of the projection of a tree on `ω × ω`. -/
def IsCoanalytic (A : V) : Prop := ∃ T, IsTreeOn T omega ∧ A = Rl V \ proj T omega

@[defn] protected theorem DP.isCoanalytic {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsCoanalytic (f c) := by unfold Larson2012.IsCoanalytic; prove_def

/-- The set of the `x` such that the real `(x, y)` belongs to `A` for some real `y`. -/
noncomputable def exReal (A : V) : V := sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A

@[defn] protected theorem DT.exReal {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => exReal (f c) := by unfold Larson2012.exReal; prove_def

/-- `A` is a `Π¹_{m+1}` set of reals: `Π¹_1` sets are the coanalytic sets, and a `Π¹_{m+2}` set is
the complement of a set `∃ y (x, y) ∈ B`, for a `Π¹_{m+1}` set `B`. -/
def IsPiSucc : ℕ → V → Prop
  | 0, A => IsCoanalytic A
  | m + 1, A => ∃ B, IsPiSucc m B ∧ A = Rl V \ exReal B

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Universally Baire sets -/

/-- After forcing with `ℙ`, the trees `S` and `T` on `ω × γ` project to complements:
`p[S] = ω^ω ∖ p[T]`. -/
def ComplProj (ℙ : ForcingNotion V) (S T γ : V) : Prop :=
  ∀ G : Generic ℙ, proj (G.chkEmb S) (G.chkEmb γ) = Rl G.Ext \ proj (G.chkEmb T) (G.chkEmb γ)

/-- **Definition 8.11** (`def:8.11`). The set `A ⊆ ω^ω` is **`κ`-universally Baire**: for some
ordinal `γ` there are trees `S` and `T` on `ω × γ` such that `A = p[S]` and `p[S] = ω^ω ∖ p[T]` in
all forcing extensions by partial orders of cardinality at most `κ`. -/
def IsUBIn (κ A : V) : Prop := ∃ γ S T, IsOrd γ ∧ IsTreeOn S γ ∧ IsTreeOn T γ ∧ A = proj S γ ∧
  ∀ ℙ : ForcingNotion V, ℙ.P ≼ᶜ κ → ComplProj ℙ S T γ

/-- **Definition 8.11** (`def:8.11-lt`). `A` is **`<κ`-universally Baire**: it is `λ`-universally
Baire for all cardinals `λ < κ`. -/
def IsUBLt (κ A : V) : Prop := ∀ l, l ∈ κ → IsCard l → IsUBIn l A

/-- The elements of the model `V[r]`, for an element `r` of a generic extension `V[G]`: the union of
the classes `L(V_α, r)` for the ordinals `α` of `V`. -/
def InAdj {ℙ : ForcingNotion V} (G : Generic ℙ) (r z : G.Ext) : Prop :=
  ∃ α, IsOrd α ∧ InL (opair (G.chkEmb (Vs α)) r) z

/-- The model `V[r]`, as a structure. -/
abbrev Adj {ℙ : ForcingNotion V} (G : Generic ℙ) (r : G.Ext) : L.Substructure G.Ext :=
  classSub (InAdj G r)

/-- The element `r'` of the generic ultrapower `Ult(V, G)` is the real `r` of `V[G]`: they are
functions from `ω` to `ω` with the same values. -/
def IsRealOf {o : Option V} {α : V} {h : Suits o α} (G : Generic (towF o α h)) (r : G.Ext)
    (r' : (uf G).Ult) : Prop :=
  r ∈ Rl G.Ext ∧ r' ∈ Rl (uf G).Ult ∧ ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) →
    (app r (G.chkEmb k) = G.chkEmb m ↔ app r' ((uf G).j k) = (uf G).j m)

end Larson2012
