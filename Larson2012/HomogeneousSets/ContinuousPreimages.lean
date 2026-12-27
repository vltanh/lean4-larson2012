module

public import Larson2012.Basic.HomogeneousSets.Defs
public import SetModel.UniversallyBaire.Flip
public import SetModel.UniversallyBaire.SuslinSets
public import SetModel.Suslin.SuslinTrees

/-!
# Continuous preimages of universally Baire sets

A continuous function `f` of `V` has an extension to the reals of each larger model: the first `j`
digits of the value at `x` are the first `j` digits of `f(x')`, for every real `x'` of `V` that
agrees with `x` on enough digits (`exists_ctsVal`). The trees of the attempts to build a real `x`,
its value and a branch of a given tree over this value project to the preimages of the projections,
in all extensions. So the `κ`-universally Baire sets are closed under continuous preimages
(`IsUBIn.pre`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Values

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] {f : V}

/-- The finite sequence `r` is an initial segment of the value of `f` at a real that extends `s`. -/
def CtsSeg (f k s r : V) : Prop :=
  ∃ x', x' ∈ Rl V ∧ rst x' (succ k) = s ∧ rst (app f x') (succ k) = r

/-- The real `w` of `U` is the value at the real `x` of the extension of `f` to the reals of `U`. -/
def CtsVal (e : EndEmb V U) (f : V) (x w : U) : Prop :=
  ∀ k s r, k ∈ (omega : V) → IsFunc s (succ k) omega → IsFunc r (succ k) omega →
    e s = rst x (e (succ k)) → e r = rst w (e (succ k)) → CtsSeg f k s r

theorem dp_ctsSeg (f : V) : DP fun c : Fin 3 → V => CtsSeg f (c 0) (c 1) (c 2) := by
  unfold CtsSeg; prove_def

/-- A real of a larger model has initial segments that decide `j` digits of the values of `f`: the
tree of the finite sequences that do not decide them has no branch in `V`. -/
theorem exists_decides (e : EndEmb V U) (hf : IsCts f) {x : U} (hx : IsFunc x omega omega) {j : V}
    (hj : j ∈ (omega : V)) : ∃ k s t, k ∈ (omega : V) ∧ IsFunc s (succ k) omega ∧
      e s = rst x (e (succ k)) ∧ IsFunc t j omega ∧
      ∀ y, y ∈ Rl V → rst y (succ k) = s → rst (app f y) j = t := by
  let C : V → V → V → Prop := fun k s _ => ¬ ∃ t, IsFunc t j omega ∧
    ∀ y, y ∈ Rl V → rst y (succ k) = s → rst (app f y) j = t
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  by_contra h
  have h0 : IsFunc (lam (omega : U) fun _ => ∅) omega (e (succ ∅)) :=
    (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi, e.map_succ, e.map_empty]; exact mem_succ.2 (.inr rfl)
  have h1 : x ∈ proj (e (iniTree (succ ∅) C)) (e (succ ∅)) :=
    e.mem_proj_iniTree hC hx h0 fun k s _ hk hs _ hs' _ ⟨t, ht, h2⟩ =>
      h ⟨k, s, t, hk, hs, hs', ht, h2⟩
  have h2 := WellOrderable.of_ord (isOrd_empty (V := V)).succ
  obtain ⟨y, hy, -⟩ := (e.disjoint_proj_of_ord (isTreeOn_iniTree hC) (isTreeOn_iniTree hC) h2 h2).1
    ⟨x, h1, h1⟩
  obtain ⟨hy, b, -, h3⟩ := (mem_proj_iniTree_iff hC).1 hy
  obtain ⟨N, hN, h4⟩ := hf.exists_rst (mem_Rl.2 hy) hj
  refine h3 N hN ⟨_, (mem_Rl.1 (hf.1.app_mem (mem_Rl.2 hy))).rst (mem_omega_subset hj),
    fun y' hy' h5 => h4 y' hy' (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) h5)⟩

/-- Two initial segments of a real of `U` have a common extension in `V`, with a given bound for the
length. -/
theorem exists_common (e : EndEmb V U) {x : U} (hx : IsFunc x omega omega) {k k' s s' : V}
    (hk : k ∈ (omega : V)) (hk' : k' ∈ (omega : V)) (hs : e s = rst x (e (succ k)))
    (hs' : e s' = rst x (e (succ k'))) :
    ∃ y, y ∈ Rl V ∧ rst y (succ k) = s ∧ rst y (succ k') = s' := by
  obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hk hk'
  obtain ⟨t, ht, ht'⟩ := e.exists_rst_real hx hK
  have h3 := pad_mem_nb (mem_FinSeq.2 ⟨_, succ_mem_omega hK, ht⟩)
  rw [mem_nb, ht.dom_eq] at h3
  have h4 : ∀ {i a : V}, i ∈ (omega : V) → i ⊆ K → e a = rst x (e (succ i)) →
      rst (pad t) (succ i) = a := by
    intro i a hi' hi ha
    have h5 : succ i ⊆ succ K := fun z hz => by
      rcases mem_succ.1 hz with hz | hz
      · exact mem_succ.2 (.inl (hi z hz))
      · exact hz ▸ mem_succ.2 (((isOrd_of_mem_omega hi').subset_iff (isOrd_of_mem_omega hK)).1 hi)
    rw [← rst_rst h5, h3.2, ← e.eq_iff, e.map_rst, ht', rst_rst (e.subset_iff.2 h5), ha]
  exact ⟨pad t, mem_Rl.2 h3.1, h4 hk h1 hs,
    h4 hk' ((isOrd_of_mem_omega hK).1 _ h2) hs'⟩

/-- **The extension of a continuous function to the reals of a larger model.** -/
theorem exists_ctsVal (e : EndEmb V U) (hf : IsCts f) {x : U} (hx : IsFunc x omega omega) :
    ∃ w, IsFunc w omega omega ∧ CtsVal e f x w ∧
      ∀ w', IsFunc w' omega omega → CtsVal e f x w' → w' = w := by
  let E : V := sep (prod (FinSeq omega) (FinSeq omega)) fun z => ∀ y, y ∈ Rl V →
    rst y (dom (pfst z)) = pfst z → rst (app f y) (dom (psnd z)) = psnd z
  have hE : ∀ {s t}, opair s t ∈ E ↔ (s ∈ FinSeq omega ∧ t ∈ FinSeq omega) ∧
      ∀ y, y ∈ Rl V → rst y (dom s) = s → rst (app f y) (dom t) = t := fun {s t} => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  let P : U → U → Prop := fun n v => ∃ k, k ∈ (omega : U) ∧
    ∃ t, opair (rst x (succ k)) t ∈ e E ∧ n ∈ dom t ∧ app t n = v
  have hP : ∀ {n v}, P (e n) v → ∃ k s t, k ∈ (omega : V) ∧ IsFunc s (succ k) omega ∧
      e s = rst x (e (succ k)) ∧ opair s t ∈ E ∧ n ∈ dom t ∧ v = e (app t n) := by
    rintro n v ⟨k, hk, t, h1, h2, rfl⟩
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk'
    rw [← e.map_succ, ← hs'] at h1
    obtain ⟨s₁, t, h3, h4, rfl⟩ := e.opair_mem.1 h1
    obtain rfl := e.inj h4
    rw [← e.map_dom, e.mem_iff] at h2
    exact ⟨k, s, t, hk', hs, hs', h3, h2, (e.map_app _ _).symm⟩
  -- the digits that are decided by the initial segments of `x`
  have h1 : ∀ {j k s t : V}, k ∈ (omega : V) → IsFunc s (succ k) omega →
      e s = rst x (e (succ k)) → IsFunc t j omega → j ∈ (omega : V) →
      (∀ y, y ∈ Rl V → rst y (succ k) = s → rst (app f y) j = t) → ∀ i, i ∈ j →
      P (e i) (e (app t i)) := fun {j k s t} hk hs hs' ht hj h i hi =>
    ⟨e k, e.mem_omega_iff.2 hk, e t, by
      rw [← e.map_succ, ← hs', ← e.map_opair, e.mem_iff]
      exact hE.2 ⟨⟨mem_FinSeq.2 ⟨_, succ_mem_omega hk, hs⟩, mem_FinSeq.2 ⟨_, hj, ht⟩⟩, by
        rwa [hs.dom_eq, ht.dom_eq]⟩, by
      rw [← e.map_dom, e.mem_iff, ht.dom_eq]; exact hi, (e.map_app _ _).symm⟩
  have h2 : ∀ {n v v'}, n ∈ (omega : V) → P (e n) v → P (e n) v' → v = v' := by
    intro n v v' hn h h'
    obtain ⟨k, s, t, hk, hs, hs', hst, hnt, rfl⟩ := hP h
    obtain ⟨k', s', t', hk', hs₁, hs₁', hst', hnt', rfl⟩ := hP h'
    obtain ⟨y, hy, h3, h4⟩ := exists_common e hx hk hk' hs' hs₁'
    have h5 := mem_Rl.1 (hf.1.app_mem hy)
    have h6 := mem_omega_subset (mem_FinSeq_dom (hE.1 hst).1.2).1
    have h7 := mem_omega_subset (mem_FinSeq_dom (hE.1 hst').1.2).1
    rw [← (hE.1 hst).2 y hy (by rwa [hs.dom_eq]), ← (hE.1 hst').2 y hy (by rwa [hs₁.dom_eq]),
      h5.app_rst h6 hnt, h5.app_rst h7 hnt']
  obtain ⟨w, hw, hw'⟩ := exists_fn_of_unique (R := P) (omega : U) (fun n hn => by
      obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      obtain ⟨k, s, t, hk, hs, hs', ht, h3⟩ := exists_decides e hf hx (succ_mem_omega hn')
      exact ⟨_, h1 hk hs hs' ht (succ_mem_omega hn') h3 n (mem_succ.2 (.inr rfl))⟩)
    fun n hn v v' h h' => by
      obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      exact h2 hn' h h'
  have h3 : IsFunc w omega omega := hw.isFunc fun n hn => by
    have h4 := hw' n hn
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    obtain ⟨k, s, t, -, -, -, h5, h6, h7⟩ := hP h4
    rw [h7]
    exact e.mem_omega_iff.2 ((mem_FinSeq_dom (hE.1 h5).1.2).2.app_mem h6)
  have h4 : ∀ {j k s t : V}, k ∈ (omega : V) → IsFunc s (succ k) omega →
      e s = rst x (e (succ k)) → IsFunc t j omega → j ∈ (omega : V) →
      (∀ y, y ∈ Rl V → rst y (succ k) = s → rst (app f y) j = t) → e t = rst w (e j) := by
    intro j k s t hk hs hs' ht hj h
    have h5 := mem_omega_subset (e.mem_omega_iff.2 hj)
    refine (e.isFunc_iff.2 ht).ext (h3.rst h5) fun i hi => ?_
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    have h6 := mem_omega_subset hj i hi'
    rw [h3.app_rst h5 hi, ← e.map_app]
    exact h2 h6 (h1 hk hs hs' ht hj h i hi') (hw' _ (e.mem_omega_iff.2 h6))
  refine ⟨w, h3, fun k s r hk hs hr hs' hr' => ?_, fun w' hw₁ h5 => ?_⟩
  · obtain ⟨k₁, s₁, t, hk₁, hs₁, hs₁', ht, h5⟩ := exists_decides e hf hx (succ_mem_omega hk)
    obtain ⟨y, hy, h6, h7⟩ := exists_common e hx hk hk₁ hs' hs₁'
    refine ⟨y, hy, h6, ?_⟩
    rw [h5 y hy h7, ← e.eq_iff, h4 hk₁ hs₁ hs₁' ht (succ_mem_omega hk) h5, hr']
  · refine hw₁.ext h3 fun n hn => ?_
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    obtain ⟨k₁, s₁, t, hk₁, hs₁, hs₁', ht, h6⟩ := exists_decides e hf hx (succ_mem_omega hn')
    obtain ⟨K, hK, h7, h8⟩ := exists_omega_max hk₁ hn'
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hK
    obtain ⟨r, hr, hr'⟩ := e.exists_rst_real hw₁ hK
    obtain ⟨y, hy, h9, h10⟩ := h5 K s r hK hs hr hs' hr'
    have hK' := mem_omega_subset (succ_mem_omega hK)
    have hn1 := mem_omega_subset (succ_mem_omega hn')
    have h11 : succ k₁ ⊆ succ K := fun z hz => by
      rcases mem_succ.1 hz with hz | hz
      · exact mem_succ.2 (.inl (h7 z hz))
      · exact hz ▸ mem_succ.2 (((isOrd_of_mem_omega hk₁).subset_iff (isOrd_of_mem_omega hK)).1 h7)
    have h12 : rst y (succ k₁) = s₁ := by
      rw [← rst_rst h11, h9, ← e.eq_iff, e.map_rst, hs', rst_rst (e.subset_iff.2 h11), hs₁']
    have h13 := h6 y hy h12
    have h14 := mem_Rl.1 (hf.1.app_mem hy)
    have h15 : n ∈ succ K := mem_succ.2 (.inl h8)
    have h16 : n ∈ succ n := mem_succ.2 (.inr rfl)
    rw [← h3.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hn'))) (e.mem_iff.2 h16),
      ← h4 hk₁ hs₁ hs₁' ht (succ_mem_omega hn') h6, ← h13,
      ← hw₁.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hK))) (e.mem_iff.2 h15),
      ← hr', ← h10, ← e.map_app, ← e.map_app, h14.app_rst hK' h15, h14.app_rst hn1 h16]

/-- The value in `V` itself is the value of the function. -/
theorem ctsVal_id_iff (hf : IsCts f) {x w : V} (hx : x ∈ Rl V) (hw : IsFunc w omega omega) :
    CtsVal (EndEmb.id V) f x w ↔ w = app f x := by
  have hv := hf.1.app_mem hx
  have h1 : CtsVal (EndEmb.id V) f x (app f x) := fun k s r _ _ _ hs hr => ⟨x, hx, hs.symm, hr.symm⟩
  obtain ⟨w₀, -, -, h2⟩ := exists_ctsVal (EndEmb.id V) hf (mem_Rl.1 hx)
  exact ⟨fun h => (h2 w hw h).trans (h2 _ (mem_Rl.1 hv) h1).symm, fun h => h ▸ h1⟩

/-- The tree of the attempts to build a real, its value under `f` and a branch of `T` over the
value. -/
noncomputable def preTree (T γ f : V) : V := imgTree T γ (CtsSeg f)

theorem mem_proj_preTree (e : EndEmb V U) {T γ : V} (hT : IsTreeOn T γ) {x : U} :
    x ∈ proj (e (preTree T γ f)) (e (prod omega γ)) ↔ IsFunc x omega omega ∧
      ∃ w, w ∈ proj (e T) (e γ) ∧ CtsVal e f x w :=
  e.mem_proj_imgTree hT (dp_ctsSeg f)

end Values

variable {V : Type u} [L.Structure V] [IsZFC V] {κ A f : V}

/-- **The `κ`-universally Baire sets are closed under continuous preimages.** -/
theorem IsUBIn.pre (hA : IsUBIn κ A) (hf : IsCts f) : IsUBIn κ (pre (Rl V) f A) := by
  obtain ⟨γ, S, T, hγ, hS, hT, rfl, hc⟩ := hA
  obtain ⟨β, hβ, g, hg⟩ := (WellOrderable.of_ord (isOrd_omega (V := V))).prod (.of_ord hγ)
  have hS' : IsTreeOn (preTree S γ f) (prod omega γ) := isTreeOn_imgTree (dp_ctsSeg f)
  have hT' : IsTreeOn (preTree T γ f) (prod omega γ) := isTreeOn_imgTree (dp_ctsSeg f)
  refine ⟨β, _, _, hβ, isTreeOn_ordTree g (preTree S γ f) (prod omega γ) β,
    isTreeOn_ordTree g (preTree T γ f) (prod omega γ) β, ?_, fun ℙ hP G => ?_⟩
  · refine Eq.trans (SetModel.ext fun x => ?_) ((EndEmb.id V).proj_ordTree hS' hg).symm
    rw [mem_pre, mem_proj_preTree (EndEmb.id V) hS, mem_Rl]
    refine and_congr_right fun hx => ⟨fun h => ⟨_, h, (ctsVal_id_iff hf (mem_Rl.2 hx)
      (mem_proj.1 h).1).2 rfl⟩, fun ⟨w, hw, h⟩ => ?_⟩
    rwa [← (ctsVal_id_iff hf (mem_Rl.2 hx) (mem_proj.1 hw).1).1 h]
  · rw [G.chkEmb.proj_ordTree hS' hg, G.chkEmb.proj_ordTree hT' hg]
    refine SetModel.ext fun x => ?_
    rw [mem_sdiff, mem_proj_preTree _ hS, mem_proj_preTree _ hT, mem_Rl]
    refine and_congr_right fun hx => ?_
    obtain ⟨w, hw, h1, h2⟩ := exists_ctsVal G.chkEmb hf hx
    have h3 : ∀ R γ' : G.Ext, (∃ w, w ∈ proj R γ' ∧ CtsVal G.chkEmb f x w) ↔ w ∈ proj R γ' :=
      fun R γ' => ⟨fun ⟨w', h4, h5⟩ => h2 w' (mem_proj.1 h4).1 h5 ▸ h4, fun h4 => ⟨w, h4, h1⟩⟩
    rw [h3, hc ℙ hP G, mem_sdiff, and_iff_right (mem_Rl.2 hw)]
    exact not_congr ⟨fun h4 => ⟨hx, (h3 _ _).2 h4⟩, fun h4 => (h3 _ _).1 h4.2⟩

/-- The `<κ`-universally Baire sets are closed under continuous preimages. -/
theorem IsUBLt.pre (hA : IsUBLt κ A) (hf : IsCts f) : IsUBLt κ (pre (Rl V) f A) :=
  fun l hl hlc => IsUBIn.pre (hA l hl hlc) hf

end Larson2012
