module

public import Larson2012.Basic.SetTheory.SigmaOneReflection
public import Larson2012.Sharps.CommonInaccessibles
public import Larson2012.Sharps.LimitLevels
public import Larson2012.Sharps.LimitSharp
public import Larson2012.Sharps.SymmetricSharps

/-!
# The sharp of the reals of the limit model, for embeddings that map `α` into `α`
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

/-! ### Embeddings between transitive sets -/

namespace SetModel

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- An embedding with values in the set `T`, as an embedding in `(T, ∈)`. -/
noncomputable def EndEmb.toSub (e : EndEmb W U) {T : U} (h : ∀ x, e x ∈ T) :
    EndEmb W (setSub T) where
  toFun x := ⟨e x, h x⟩
  mem_iff' x y := SetModel.coe_mem_coe.symm.trans e.mem_iff
  inj x y h1 := e.inj (congrArg Subtype.val h1)
  exists_eq' x u hu := by
    obtain ⟨w, hw⟩ := e.exists_eq' x u (SetModel.coe_mem_coe.2 hu)
    exact ⟨w, Subtype.ext hw⟩

@[simp] theorem EndEmb.coe_toSub (e : EndEmb W U) {T : U} (h : ∀ x, e x ∈ T) (x : W) :
    (e.toSub h x : U) = e x := rfl

/-- An elementary embedding `j` restricts to an elementary embedding of `(a, ∈)` in
`(j(a), ∈)`. -/
theorem exists_restrict_emb [IsZF W] [IsZF U] (j : W ↪ₑ[L] U) (a : W) :
    ∃ j' : setSub a ↪ₑ[L] setSub (j a), ∀ x, (j' x : U) = j x := by
  have h1 : ∀ x : setSub a, j x ∈ j a := fun x =>
    (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![(x : W), a]).2 x.property
  refine ⟨elemOf (fun x => ⟨j x, h1 x⟩) fun n φ x => ?_, fun x => rfl⟩
  rw [← SetModel.rIn_iff, ← SetModel.rIn_iff]
  have h2 : UP.{u} fun A (c : Fin (n + 1) → A) => RIn (c (Fin.last n)) φ fun i => c i.castSucc :=
    UP.rIn φ (.var _) fun i => .var _
  have h3 := UP.map_iff h2 j (Fin.snoc (fun i => (x i : W)) a)
  simpa using h3

end SetModel

namespace Larson2012

variable {V N U : Type u} [L.Structure V] [L.Structure N] [L.Structure U] [IsZFC V] [IsZF N]
  [IsZF U]

/-- A real of a level `V_{j(Θ)}` of `N` is the same real as in `N`. -/
theorem SameReal.level {i : V → U} {j : V ↪ₑ[L] N} {a : V} (ha : IsTrans a) (hω : omega ∈ a)
    [IsZFC (setSub a)] [IsZF (setSub (j a))] {j' : setSub a ↪ₑ[L] setSub (j a)}
    (hj' : ∀ x, (j' x : N) = j x) {r : U} {r' : setSub (j a)} :
    SameReal (fun x : setSub a => i x) j' r r' ↔ SameReal i j r (r' : N) := by
  have hT : IsTrans (j a) :=
    (UP.map_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) j ![a]).2 ha
  let ε := setEmb ha
  let ε' := setEmb hT
  have h1 : ∀ x : setSub a, x ∈ (omega : setSub a) ↔ (x : V) ∈ (omega : V) := fun x => by
    rw [← ε.mem_iff, ε.map_omega]; rfl
  have h2 : ∀ k m : setSub a, app r' (j' k) = j' m ↔ app (r' : N) (j k) = j m := fun k m => by
    rw [← hj' k, ← hj' m]
    exact ⟨fun h => (ε'.map_app r' (j' k)).symm.trans (congrArg Subtype.val h),
      fun h => Subtype.ext ((ε'.map_app r' (j' k)).trans h)⟩
  have hωa : ∀ k, k ∈ (omega : V) → k ∈ a := fun k hk => ha _ hω k hk
  refine and_congr_right fun _ => and_congr ε'.mem_Rl_iff.symm ⟨fun h k m hk hm => ?_,
    fun h k m hk hm => ?_⟩
  · have h3 := h ⟨k, hωa k hk⟩ ⟨m, hωa m hm⟩ ((h1 _).2 hk) ((h1 _).2 hm)
    exact h3.trans (h2 _ _)
  · exact (h k m ((h1 _).1 hk) ((h1 _).1 hm)).trans (h2 k m).symm

namespace IsLimModel

variable {V : Type u} [L.Structure V] [IsZFC V] {d α β : V} {h : Suits none β}
  {G : Generic (towF none β h)} {h' : ∀ i, i ∈ (omega : V) → Suits (some omega) (app d i)}
  {G' : ∀ i hi, Generic (towF (some omega) (app d i) (h' i hi))} {N : Type u} [L.Structure N]
  [IsZF N] {jN : V ↪ₑ[L] N} {k : ∀ i hi, (uf (G' i hi)).Ult ↪ₑ[L] N}

/-- **The part of `N` that embeds in `V[G]`.** Suppose that `j` maps `α` into `α`. Then there is a
level `V_{j(Θ)}` of `N` that is a model of ZFC and isomorphic to a transitive set of `V[G]`, and it
has finite increasing sequences of inaccessible cardinals of each length in common with `V`, with
values above `λ`. -/
theorem exists_collapsed_level (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    (hα : IsInacc α) (hαβ : α ⊆ β) (hdα : supSeq d ∈ α) (hG : ctblGenSeq d ∈ G)
    (hJ : ∀ ζ, ζ ∈ α → ∃ γ, γ ∈ α ∧ (uf G).j ζ = wf G γ) :
    ∃ (Θ : V) (_ : IsLim Θ) (_ : omega ∈ Θ) (_ : IsZFC (setSub (Vs Θ)))
      (_ : IsZFC (setSub (jN (Vs Θ)))) (σ : EndEmb (setSub (jN (Vs Θ))) G.Ext),
        (∀ x, x ∈ Vs (omega : V) → ∀ hx, σ ⟨jN x, hx⟩ = G.chkEmb x) ∧
        ∀ n, n ∈ (omega : V) → ∀ hn, ∃ t κ t' κ', IsInaccSeq t n κ ∧ κ ∈ α ∧ supSeq d ∈ κ ∧
          (∀ i, i ∈ n → supSeq d ∈ app t i) ∧ IsInaccSeq t' ⟨jN n, hn⟩ κ' ∧
          σ t' = G.chkEmb t ∧ σ κ' = G.chkEmb κ := by
  have hαO := hα.1.1.1
  have hVV := Vs_mono hαO h.lim.1 hαβ
  obtain ⟨m, hm⟩ := hN.exists_emb hd
  obtain ⟨γ, hγ, hjd⟩ := hJ _ hdα
  -- the level
  obtain ⟨Θ, hΘ, hγΘ, hΘl, hΘZ⟩ := hα.exists_isZFC_level hγ
  obtain ⟨t₀, κ₀, -, hκ₀, h1, -, h2, -⟩ :=
    exists_isInaccSeq_wf hd hα hαβ hdα hG hγ hjd empty_mem_omega
  have hωΘ : omega ∈ Θ := hΘl.1.trans h1.1.2.1 (hΘl.1.trans hκ₀ hγΘ)
  obtain ⟨jΘ, hjΘ⟩ := exists_restrict_emb jN (Vs Θ)
  have hNZ : IsZFC (setSub (jN (Vs Θ))) := by
    have : setSub (jN (Vs Θ)) ⊨ ZFC := (jΘ.theory_model_iff ZFC).1 models_ZFC
    infer_instance
  obtain ⟨E, hE, hEΘ, hEO⟩ := hN.exists_level_emb hd hm hα hαβ hdα hΘ hΘl hωΘ
  obtain ⟨ζ, hζ, hjΘζ⟩ := hJ Θ hΘ
  obtain ⟨τ, hτ⟩ := exists_level_collapse (G := G) hΘl.1 (hαβ _ hζ) hjΘζ
  let σ : EndEmb (setSub (jN (Vs Θ))) G.Ext := τ.comp (E.toSub hEΘ)
  -- the elements of `V_α` in the range of `E`
  have := hα.isZFC_Vs
  let ε := wfEmbOf G hαO hαβ
  have hζV := ord_mem_Vs hα.1.1 hζ
  have hσ : ∀ x y, y ∈ Vs α → E x = wf G y → σ x = G.chkEmb y := fun x y hy hxy => by
    have h3 : wf G y ∈ Vs ((uf G).j Θ) := hxy ▸ hEΘ x
    have h4 : y ∈ Vs ζ := by
      have h4 : IsOrd (wf G ζ) := (isOrd_wf (hαO.mem hζ)).1
      have h5 : rk (wf G y) = wf G (rk y) := by
        refine (ε.map_rk ⟨y, hy⟩).symm.trans (congrArg (wf G) ?_)
        exact (setEmb (isTrans_Vs hαO)).map_rk ⟨y, hy⟩
      rw [hjΘζ, mem_Vs h4, h5, wf_mem_wf_iff (hVV _ (ord_mem_Vs hα.1.1 ((mem_Vs hαO).1 hy)))
        (hVV _ hζV)] at h3
      exact (mem_Vs (hαO.mem hζ)).2 h3
    exact (congrArg τ (Subtype.ext hxy)).trans (hτ y h4 h3)
  refine ⟨Θ, hΘl, hωΘ, hΘZ, hNZ, σ, fun x hx hx' => hσ _ x ?_ (hE x hx hx'), fun n hn hn' => ?_⟩
  · exact Vs_mono isOrd_omega hαO (hαO.1 _ hα.2.1) x hx
  · obtain ⟨t, κ, ht, hκ, h3, h4, h5, h6⟩ :=
      exists_isInaccSeq_wf hd hα hαβ hdα hG hγ hjd hn
    have hκα := hαO.trans hκ hγ
    have htα : t ∈ Vs α := isTrans_Vs hαO _ (FinSeq_mem_Vs hα.1.1 hα.2.1 (ord_mem_Vs hα.1.1 hγ)) _ ht
    obtain ⟨κ', hκ'⟩ := hEO κ (hΘl.1.trans hκ hγΘ)
    obtain ⟨γ', hγ'⟩ := hEO γ hγΘ
    obtain ⟨t', -, ht'⟩ : ∃ t', t' ∈ FinSeq γ' ∧ wf G t = E t' := by
      refine E.mem_map.1 ?_
      have hγV := ord_mem_Vs hα.1.1 hγ
      rw [E.map_FinSeq, hγ', show wf G γ = ε ⟨γ, hγV⟩ from rfl, ← ε.map_FinSeq]
      refine (ε.mem_iff (x := ⟨t, htα⟩)).2 ((setEmb (isTrans_Vs hαO)).mem_iff.1 ?_)
      rw [(setEmb (isTrans_Vs hαO)).map_FinSeq]
      exact ht
    have hnE : E ⟨jN n, hn'⟩ = wf G n := hE n (ord_mem_Vs isLim_omega hn) hn'
    refine ⟨t, κ, t', κ', h3, hκα, h5, h6, E.isInaccSeq_of_map ?_, hσ t' t htα ht'.symm,
      hσ κ' κ (ord_mem_Vs hα.1.1 hκα) hκ'⟩
    rw [hnE, ← ht', hκ']
    exact h4

end IsLimModel

end Larson2012
