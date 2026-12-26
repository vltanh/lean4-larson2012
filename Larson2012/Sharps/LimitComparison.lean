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
theorem SameReal.level {a : V} {i : V → U} {i' : setSub a → U} (hi : ∀ x, i' x = i x) {j : V ↪ₑ[L] N} (ha : IsTrans a) (hω : omega ∈ a)
    [IsZFC (setSub a)] [IsZF (setSub (j a))] {j' : setSub a ↪ₑ[L] setSub (j a)}
    (hj' : ∀ x, (j' x : N) = j x) {r : U} {r' : setSub (j a)} :
    SameReal i' j' r r' ↔ SameReal i j r (r' : N) := by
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
  obtain rfl : i' = fun x : setSub a => i x := funext hi
  refine and_congr_right fun _ => and_congr ε'.mem_Rl_iff.symm ⟨fun h k m hk hm => ?_,
    fun h k m hk hm => ?_⟩
  · have h3 := h ⟨k, hωa k hk⟩ ⟨m, hωa m hm⟩ ((h1 _).2 hk) ((h1 _).2 hm)
    exact h3.trans (h2 _ _)
  · exact (h k m ((h1 _).1 hk) ((h1 _).1 hm)).trans (h2 k m).symm

/-- **Comparison of the sharps.** -/
theorem sharps_of_level {W : Type u} [L.Structure W] [IsZFC W] {j : V ↪ₑ[L] N} {Θ : V}
    (hΘl : IsLim Θ) (hωΘ : omega ∈ Θ) [IsZFC (setSub (Vs Θ))] [IsZFC (setSub (j (Vs Θ)))]
    {i : EndEmb V U} {iW : EndEmb V W} {e : EndEmb W U} (he : ∀ x, e (iW x) = i x)
    {σ : EndEmb (setSub (j (Vs Θ))) U}
    (hσ : ∀ x, x ∈ Vs (omega : V) → ∀ hx, σ ⟨j x, hx⟩ = i x) {R : W}
    (h1 : ∀ r, r ∈ e R → ∃ r', SameReal i j r r')
    (h2 : ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal i j r r')
    (hseq : ∀ n, n ∈ (omega : V) → ∀ hn, ∃ t κ t' κ', IsInaccSeq t (iW n) κ ∧
      IsInaccSeq t' ⟨j n, hn⟩ κ' ∧ σ t' = e t ∧ σ κ' = e κ)
    {B₀ : V} (hB₀ : IsSharp (Rl V) B₀) : IsRealsOf R ∧ ∀ B, IsSharp R B →
      (∀ z, z ∈ sentences (Rl V) → (iW z ∈ B ↔ z ∈ B₀)) ∧
      ∀ u, IsEnumHF u → ∀ r r', SameReal i j (e r) r' →
        (r ∈ codeSet (iW u) B ↔ r' ∈ codeSet (j u) (j B₀)) := by
  have hT := isTrans_Vs hΘl.1
  have hTN : IsTrans (j (Vs Θ)) :=
    (UP.map_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) j ![Vs Θ]).2 hT
  have hfull := full_setEmb_Vs hΘl
  have hωV : omega ∈ Vs Θ := ord_mem_Vs hΘl hωΘ
  obtain ⟨jΘ, hjΘ⟩ := exists_restrict_emb j (Vs Θ)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = setEmb hT := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = setEmb hTN := ⟨_, rfl⟩
  have hεx : ∀ x, ε x = x := fun x => by rw [hε]; rfl
  have hεx' : ∀ x, ε' x = x := fun x => by rw [hε']; rfl
  obtain ⟨iΘ, hiΘ⟩ : ∃ iΘ : EndEmb (setSub (Vs Θ)) U, ∀ x, iΘ x = i x :=
    ⟨i.comp ε, fun x => congrArg i (hεx x)⟩
  -- the reals
  have hRl : ((Rl (setSub (Vs Θ)) : setSub (Vs Θ)) : V) = Rl V := hfull.map_Rl
  have hσ' : ∀ x, x ∈ Vs (omega : setSub (Vs Θ)) → σ (jΘ x) = iΘ x := fun x hx => by
    have h3 : j (x : V) ∈ j (Vs Θ) := hjΘ x ▸ (jΘ x).property
    rw [← ε.mem_iff, ε.map_Vs_omega, hεx] at hx
    rw [hiΘ, ← hσ x hx h3]
    exact congrArg σ (Subtype.ext (hjΘ x))
  have hRN : Rl N ⊆ j (Vs Θ) := (UP.map_iff (P := fun A c => Rl A ⊆ c 0) (by prove_up) j
    ![Vs Θ]).2 fun x hx => hT _ (hRl ▸ (Rl (setSub (Vs Θ))).property) x hx
  have hR : σ (Rl (setSub (j (Vs Θ)))) = e R := by
    refine map_Rl_eq_of_sameReal (i := iΘ) hσ' (fun r hr => ?_) fun r' hr' => ?_
    · obtain ⟨r', h3⟩ := h1 r hr
      exact ⟨⟨r', hRN _ h3.2.1⟩, (SameReal.level hiΘ hT hωV hjΘ).2 h3⟩
    · obtain ⟨r, hr, h3⟩ := h2 r' (hεx' r' ▸ ε'.mem_Rl_iff.2 hr')
      exact ⟨r, hr, (SameReal.level hiΘ hT hωV hjΘ).2 h3⟩
  -- the sharp of the reals of `V` belongs to `V_Θ`
  have hs : sentences (Rl V) ∈ Vs Θ := by
    have h3 := (sentences (Rl (setSub (Vs Θ)))).property
    rw [← hεx, ε.map_sentences, hεx, hRl] at h3
    exact h3
  have hBV : B₀ ∈ Vs Θ := isTrans_mem_Vs hΘl hB₀.2.1 hs
  let b : setSub (Vs Θ) := ⟨B₀, hBV⟩
  have hb : b ⊆ sentences (Rl (setSub (Vs Θ))) ∧
      ∀ κ, IsInacc κ → ∃ I, IsEM (Rl (setSub (Vs Θ))) b κ I ∧ ot I = κ := by
    refine ⟨?_, fun κ hκ => ?_⟩
    · rw [← ε.subset_iff, ε.map_sentences, hεx, hεx, hRl]
      exact hB₀.2.1
    · obtain ⟨I, h3, h4⟩ := IsEMTheory.exists_isEM_inacc hB₀.2 (Subset.refl _)
        (hfull.isInacc_iff.2 hκ)
      have h5 : I ∈ Vs Θ := isTrans_mem_Vs hΘl h3.subset κ.property
      refine ⟨⟨I, h5⟩, ε.isEM_iff.1 ?_, ε.inj ?_⟩
      · rw [hεx, hεx, hεx, hεx, hRl]; exact h3
      · rw [ε.map_ot, hεx, hεx]; exact h4
  have hb' : jΘ b ⊆ sentences (Rl (setSub (j (Vs Θ)))) ∧
      ∀ κ, IsInacc κ → ∃ I, IsEM (Rl (setSub (j (Vs Θ)))) (jΘ b) κ I ∧ ot I = κ :=
    (UP.map_iff (P := fun A c => c 0 ⊆ sentences (Rl A) ∧
      ∀ κ, IsInacc κ → ∃ I, IsEM (Rl A) (c 0) κ I ∧ ot I = κ) (by unfold IsInacc; prove_up) jΘ
        ![b]).2 hb
  -- `R` is the set of the reals of `L(R)`
  have hRR : R ⊆ Rl W := e.subset_iff.1 fun r hr => by
    rw [← hR] at hr
    obtain ⟨r', hr', rfl⟩ := σ.mem_map.1 hr
    obtain ⟨x, hx⟩ := e.exists_eq' _ _ (hR ▸ σ.mem_iff.2 hr')
    rw [hx]
    exact e.mem_iff.2 (e.mem_Rl_iff.1 (hx ▸ σ.mem_Rl_iff.2 hr'))
  have hjm : ∀ x, x ∈ Vs Θ → j x ∈ j (Vs Θ) := fun x hx =>
    (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![x, Vs Θ]).2 hx
  have hωΘ' : ∀ n, n ∈ (omega : V) → n ∈ Vs Θ := fun n hn => hT _ hωV n hn
  have hRr : IsRealsOf R := by
    refine ⟨hRR, fun r hr hLr => ?_⟩
    obtain ⟨t, κ, t', κ', h3, h4, -, h5⟩ :=
      hseq ∅ empty_mem_omega (hjm _ (hωΘ' _ empty_mem_omega))
    have h6 := h3.1.mem_Lv_of_inL (h3.1.mem_Vs_of_subset_Rl hRR) (isTrans_Vs h3.1.1.1.1 _
      (h3.1.mem_Vs_of_subset_Rl (Subset.refl _)) _ hr) hLr
    rw [← e.mem_iff, e.map_Lv, ← h5, ← hR, ← σ.map_Lv] at h6
    obtain ⟨r', -, h7⟩ := σ.mem_map.1 h6
    rw [← e.mem_iff, ← hR, h7, σ.mem_iff]
    exact σ.mem_Rl_iff.1 (h7 ▸ e.mem_Rl_iff.2 hr)
  refine ⟨hRr, fun B hB => ?_⟩
  have hBB : e B = σ (jΘ b) := by
    refine e.image_eq_of_isInaccSeq σ hRR (Subset.refl _) hR.symm hB.2.1 hb'.1
      (fun κ hκ => IsEMTheory.exists_isEM_inacc hB.2 hRR hκ) hb'.2 fun u hu => ?_
    rw [← i.map_omega] at hu
    obtain ⟨n, hn, rfl⟩ := i.mem_map.1 hu
    have h3 := hjm n (hωΘ' n hn)
    obtain ⟨t, κ, t', κ', h4, h5, h6, h7⟩ := hseq n hn h3
    exact ⟨t, iW n, κ, t', _, κ', he n, hσ n (ord_mem_Vs isLim_omega hn) h3, h6.symm, h7.symm, h4,
      h5⟩
  have hbm : ∀ (x : setSub (Vs Θ)), jΘ x ∈ jΘ b ↔ (x : V) ∈ B₀ := fun x =>
    (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) jΘ ![x, b]).trans
      (SetModel.coe_mem_coe (x := x) (y := b)).symm
  refine ⟨fun z hz => ?_, fun u hu r r' hr => ?_⟩
  · let z' : setSub (Vs Θ) := ⟨z, hT _ hs z hz⟩
    have hz' : z' ∈ sentences (Rl (setSub (Vs Θ))) := by
      rw [← ε.mem_iff, ε.map_sentences, hεx, hεx, hRl]; exact hz
    rw [← e.mem_iff, he, hBB, ← hbm z', ← σ.mem_iff, map_sentence_eq hσ' hz', hiΘ]
  · have huV : u ∈ Vs Θ := isTrans_mem_Vs hΘl hu.1.1
      (prod_mem_Vs hΘl hωV (Vs_mem_Vs hΘl hωΘ))
    let u' : setSub (Vs Θ) := ⟨u, huV⟩
    have hu' : IsEnumHF u' := ε.isEnumHF_of_map (by rwa [hεx])
    have h3 : r' ∈ j (Vs Θ) := hRN _ hr.2.1
    rw [codeSet_iff_of_sameReal (i := iΘ) hσ' hBB hu' (u' := iW u) ((he u).trans (hiΘ u').symm)
      ((SameReal.level hiΘ hT hωV hjΘ (r' := ⟨r', h3⟩)).2 hr), ← ε'.mem_codeSet_iff, hεx', hεx',
      hεx', hjΘ, hjΘ]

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

/-- **The sharp of the reals of the limit model.** Suppose that `j` maps `α` into `α`. Let `V[H]` be
a transitive class of `V[G][K]`, and `R` a set of `V[H]` with the same reals as `N`. Then `R` has a
sharp in `V[H]`, and `(ℝ^#)^N` is this sharp: the two sets contain the same sentences of `V`, and
the same reals code elements of them. -/
theorem exists_sharps_of_j_mem (hd : IsWoodinSeq d) (hN : IsLimModel G h' G' N jN k)
    (hα : IsInacc α) (hαβ : α ⊆ β) (hdα : supSeq d ∈ α) (hG : ctblGenSeq d ∈ G)
    (hJ : ∀ ζ, ζ ∈ α → ∃ γ, γ ∈ α ∧ (uf G).j ζ = wf G γ)
    (hE : ∀ η, η ∈ α → omega ⊆ η → ∃ S, IsEMTheory (Vs (succ η) \ omega) S)
    {ℚ : ForcingNotion G.Ext} (K : Generic ℚ) (H : Generic (levyCol (supSeq d)))
    (e : EndEmb H.Ext K.Ext) {R : H.Ext} (he : ∀ x, e (H.chkEmb x) = K.chkEmb (G.chkEmb x))
    (h1 : ∀ r, r ∈ e R → ∃ r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r')
    (h2 : ∀ r', r' ∈ Rl N → ∃ r, r ∈ e R ∧ SameReal (fun x => K.chkEmb (G.chkEmb x)) jN r r')
    {B₀ : V} (hB₀ : IsSharp (Rl V) B₀) : ∃ B : H.Ext, IsSharp R B ∧
      (∀ z, z ∈ sentences (Rl V) → (H.chkEmb z ∈ B ↔ z ∈ B₀)) ∧
      ∀ u, IsEnumHF u → ∀ r r', SameReal (fun x => K.chkEmb (G.chkEmb x)) jN (e r) r' →
        (r ∈ codeSet (H.chkEmb u) B ↔ r' ∈ codeSet (jN u) (jN B₀)) := by
  obtain ⟨Θ, hΘl, hωΘ, hΘZ, hNZ, σ₀, hσ₀, hseq⟩ :=
    hN.exists_collapsed_level hd hα hαβ hdα hG hJ
  have hlP : ∀ {κ}, IsInacc κ → supSeq d ∈ κ → (levyCol (supSeq d)).P ∈ Vs κ := fun hκ h =>
    (levyCol_mem_Vs hκ.1.1 hκ.2.1 h).1
  obtain ⟨h3, h4⟩ := sharps_of_level hΘl hωΘ (i := K.chkEmb.comp G.chkEmb) (iW := H.chkEmb)
    (e := e) he (σ := K.chkEmb.comp σ₀) (fun x hx hx' => congrArg K.chkEmb (hσ₀ x hx hx')) h1 h2
    (fun n hn hn' => by
      obtain ⟨t, κ, t', κ', h3, -, h4, h5, h6, h7, h8⟩ := hseq n hn hn'
      refine ⟨H.chkEmb t, H.chkEmb κ, t', κ', ⟨H.isInacc_chk h3.1 (hlP h3.1 h4),
        H.chkEmb.isIncr_iff.2 h3.2.1, H.chkEmb.forall_mem.2 fun i hi => ?_⟩, h6,
          (congrArg K.chkEmb h7).trans (he t).symm, (congrArg K.chkEmb h8).trans (he κ).symm⟩
      rw [← H.chkEmb.map_app]
      exact H.isInacc_chk (h3.2.2 i hi) (hlP (h3.2.2 i hi) (h5 i hi))) hB₀
  have h5 := levyCol_mem_Vs hα.1.1 hα.2.1 hdα
  obtain ⟨B, hB⟩ := exists_isEMTheory_ext hα hE h5.1 h5.2 H
    ((H.isInacc_chk hα h5.1).mem_Vs_of_subset_Rl h3.1) h3.isBase
  exact ⟨B, isSharp_iff.2 ⟨h3, hB⟩, h4 B (isSharp_iff.2 ⟨h3, hB⟩)⟩

end IsLimModel

end Larson2012
