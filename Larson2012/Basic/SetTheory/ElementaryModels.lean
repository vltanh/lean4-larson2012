module

public import Larson2012.Basic.SetTheory.ElementaryCorrespondence
public import SetModel.SetTheory.LevyLevels

/-!
# Transitive sets that are locally elementarily equivalent to models of ZF

* `Cor.eq_of_mem_Vs_omega`: an elementary correspondence with a transitive set fixes the
  hereditarily finite sets.
* `isZFs_of_local`: the transitive set `N` satisfies ZF if each finite sequence of elements of `N`
  corresponds elementarily to a finite sequence of elements of a transitive model of ZF. The schemes
  of separation and collection are instances of one formula for each code.
* `eq_Lv_of_forall_inL`: a transitive model of ZF that satisfies `V = L(X)` is a level `L_β(X)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M M' N ρ s q w c x x' : V}

/-! ### Hereditarily finite sets -/

/-- A finite set of elements that correspond to themselves is defined by the same formula in both
structures. -/
theorem Cor.exists_code_fins (h : Cor M M' ρ) {D : V} (hD : ∀ y, y ∈ D → opair y y ∈ ρ)
    (hs : s ∈ fins D) : ∃ c q, c ∈ Vs (omega : V) ∧ q ∈ FinSeq ρ ∧
      (∀ z, z ∈ M → (snoc (fsq q) z ∈ Sat M c ↔ z ∈ s)) ∧
        ∀ z, z ∈ M' → (snoc (snq q) z ∈ Sat M' c ↔ z ∈ s) := by
  refine fins_induction (P := fun s => ∃ c q, c ∈ Vs (omega : V) ∧ q ∈ FinSeq ρ ∧
      (∀ z, z ∈ M → (snoc (fsq q) z ∈ Sat M c ↔ z ∈ s)) ∧
        ∀ z, z ∈ M' → (snoc (snq q) z ∈ Sat M' c ↔ z ∈ s)) ?_ (fun s a _ ha ih => ?_) hs
  · refine ⟨∅, ∅, mem_Vs_omega_of_mem_omega empty_mem_omega, empty_mem_FinSeq _, fun z hz => ?_,
      fun z hz => ?_⟩
    · exact iff_of_false (not_mem_Sat_empty (snoc_mem_FinSeq (fsq_mem_FinSeq h.1
        (empty_mem_FinSeq _)) hz)) (notMem_empty z)
    · exact iff_of_false (not_mem_Sat_empty (snoc_mem_FinSeq (snq_mem_FinSeq h.1
        (empty_mem_FinSeq _)) hz)) (notMem_empty z)
  · obtain ⟨c, q, hc, hq, h1, h2⟩ := ih
    have hqd := mem_FinSeq_dom hq
    have hl := hqd.1
    have haρ := hD a ha
    have hid : IsFunc (lam (dom q) fun i => i) (dom q) (succ (dom q)) :=
      (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)
    obtain ⟨e, he, h3⟩ := exists_rename_snoc hc hl (succ_mem_omega hl) hid
    -- the formula holds of `z` if `c` does or `z` is the new parameter
    have key : ∀ K t, t ∈ FinSeq K → a ∈ K → dom t = dom q → (∀ z, z ∈ K →
        (snoc t z ∈ Sat K c ↔ z ∈ s)) → ∀ z, z ∈ K → (snoc (snoc t a) z ∈ Sat K
          (cImp (cNot e) (cEq (succ (dom q)) (dom q))) ↔ z ∈ s ∪ upair a a) := by
      intro K t ht haK htd h4 z hz
      have hta := snoc_mem_FinSeq ht haK
      have htz := snoc_mem_FinSeq hta hz
      have hda : dom (snoc t a) = succ (dom q) := by rw [dom_snoc ht haK, htd]
      rw [mem_Sat_cImp htz, mem_Sat_cNot htz, mem_Sat_cEq htz, ← h3 K t _ z ht hta hz htd hda
        fun i hi => by rw [app_lam hi, app_snoc ht haK (htd ▸ hi)], h4 z hz, ← hda,
        app_snoc_dom hta hz, app_snoc hta hz (by rw [hda]; exact mem_succ.2 (.inr rfl)), ← htd,
        app_snoc_dom ht haK, mem_union, mem_upair]
      tauto
    refine ⟨_, snoc q (opair a a), cImp_mem (cNot_mem he) (cEq_mem (mem_Vs_omega_of_mem_omega
      (succ_mem_omega hl)) (mem_Vs_omega_of_mem_omega hl)), snoc_mem_FinSeq hq haρ, ?_, ?_⟩
    · rw [fsq_snoc_pair h.1 hq haρ]
      exact key M _ (fsq_mem_FinSeq h.1 hq) (h.fst_mem haρ) (dom_fsq q) h1
    · rw [snq_snoc_pair h.1 hq haρ]
      exact key M' _ (snq_mem_FinSeq h.1 hq) (h.snd_mem haρ) (dom_snq q) h2

/-- A finite set of elements that correspond to themselves corresponds only to itself. -/
theorem Cor.eq_of_fins (h : Cor M M' ρ) (hM' : IsTrans M') {D : V}
    (hD : ∀ y, y ∈ D → opair y y ∈ ρ) (hs : x ∈ fins D) (hx : opair x x' ∈ ρ) : x' = x := by
  have hsD := fins_subset hs
  refine ext fun z => ⟨fun hz => ?_, fun hz => (h.mem_iff (hD z (hsD z hz)) hx).1 hz⟩
  obtain ⟨c, q, hc, hq, h1, h2⟩ := h.exists_code_fins hD hs
  have hl := (mem_FinSeq_dom hq).1
  have hid : IsFunc (lam (dom q) fun i => i) (dom q) (succ (dom q)) :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)
  obtain ⟨e, he, h3⟩ := exists_rename_snoc hc hl (succ_mem_omega hl) hid
  -- the formula says that all elements of the last parameter satisfy `c`
  have key : ∀ K t y, t ∈ FinSeq K → y ∈ K → dom t = dom q →
      (snoc t y ∈ Sat K (cAll (cImp (cMem (succ (dom q)) (dom q)) e)) ↔
        ∀ z, z ∈ K → z ∈ y → snoc t z ∈ Sat K c) := by
    intro K t y ht hy htd
    have hty := snoc_mem_FinSeq ht hy
    have hdy : dom (snoc t y) = succ (dom q) := by rw [dom_snoc ht hy, htd]
    rw [mem_Sat_cAll hty]
    refine forall₂_congr fun z hz => ?_
    have htz := snoc_mem_FinSeq hty hz
    rw [mem_Sat_cImp htz, mem_Sat_cMem htz, ← h3 K t _ z ht hty hz htd hdy
      fun i hi => by rw [app_lam hi, app_snoc ht hy (htd ▸ hi)], ← hdy, app_snoc_dom hty hz,
      app_snoc hty hz (by rw [hdy]; exact mem_succ.2 (.inr rfl)), ← htd, app_snoc_dom ht hy]
  have hq' := snoc_mem_FinSeq hq hx
  have h4 := h.2 _ (cAll_mem (cImp_mem (cMem_mem (mem_Vs_omega_of_mem_omega (succ_mem_omega hl))
    (mem_Vs_omega_of_mem_omega hl)) he)) _ hq'
  rw [fsq_snoc_pair h.1 hq hx, snq_snoc_pair h.1 hq hx,
    key M _ x (fsq_mem_FinSeq h.1 hq) (h.fst_mem hx) (dom_fsq q),
    key M' _ x' (snq_mem_FinSeq h.1 hq) (h.snd_mem hx) (dom_snq q)] at h4
  have hzM := hM' x' (h.snd_mem hx) z hz
  exact (h2 z hzM).1 (h4.1 (fun y hy hyx => (h1 y hy).2 hyx) z hzM hz)

/-- **Hereditarily finite sets are fixed** by an elementary correspondence with a transitive set. -/
theorem Cor.eq_of_mem_Vs_omega (h : Cor M M' ρ) (hM' : IsTrans M')
    (hV : ∀ y, y ∈ Vs (omega : V) → ∃ y', opair y y' ∈ ρ) :
    ∀ x, x ∈ Vs (omega : V) → ∀ x', opair x x' ∈ ρ → x' = x := by
  refine fun x => mem_induction (P := fun x => x ∈ Vs (omega : V) → ∀ x', opair x x' ∈ ρ → x' = x)
    (by prove_def) (fun x ih hxV x' hx => ?_) x
  obtain ⟨k, hk, hxk⟩ := mem_Vs'.1 hxV
  refine h.eq_of_fins hM' (D := x) (fun y hy => ?_)
    (mem_fins_of_subset (fins_of_subset (Vs_mem_fins hk) hxk) (Subset.refl x)) hx
  have hyV := isTrans_Vs isOrd_omega x hxV y hy
  obtain ⟨y', hy'⟩ := hV y hyV
  rwa [ih y hy hyV y' hy'] at hy'

/-! ### The axioms of ZF -/

/-- Each finite sequence of elements of `N` corresponds elementarily to a finite sequence of
elements of a transitive model of ZF. -/
def LocZF (N : V) : Prop := ∀ s, s ∈ FinSeq N → ∃ M ρ q, IsZFs M ∧ Cor M N ρ ∧
  q ∈ FinSeq ρ ∧ snq q = s

/-- A formula that holds of all sequences of length `l` in transitive models of ZF. -/
theorem LocZF.valid (h : LocZF N) {l : V} (hc : c ∈ Vs (omega : V))
    (hM : ∀ M, IsZFs M → ∀ t, t ∈ FinSeq M → dom t = l → t ∈ Sat M c) (hs : s ∈ FinSeq N)
    (hd : dom s = l) : s ∈ Sat N c := by
  obtain ⟨M, ρ, q, h1, h2, h3, rfl⟩ := h s hs
  exact (h2.2 c hc q h3).1 (hM M h1 _ (fsq_mem_FinSeq h2.1 h3) (by rw [dom_fsq, ← dom_snq, hd]))

theorem dom_sq {c : Fin n → V} (hc : ∀ i, c i ∈ M) : dom (sq c) = num n := (isFunc_sq hc).dom_eq

theorem exists_eq_num : ∀ {n : ℕ} {j : V}, j ∈ (num n : V) → ∃ i : Fin n, j = num i
  | 0, _, h => (notMem_empty _ h).elim
  | n + 1, j, h => by
    rcases mem_succ.1 h with h | rfl
    · obtain ⟨i, rfl⟩ := exists_eq_num h
      exact ⟨i.castSucc, rfl⟩
    · exact ⟨Fin.last n, rfl⟩

/-- A formula of the language of set theory that holds in all transitive models of ZF. -/
theorem LocZF.realize (h : LocZF N) (φ : L.BoundedFormula Empty n)
    (hM : ∀ M : V, IsZFs M → ∀ c : Fin n → setSub M, φ.Realize Empty.elim c)
    (c : Fin n → setSub N) : φ.Realize Empty.elim c := by
  rw [← SetModel.rIn_iff, ← sq_mem_Sat φ fun i => (c i).property]
  refine h.valid (l := num n) (code_mem_Vs φ) (fun M h1 t ht hd => ?_)
    (sq_mem_FinSeq fun i => (c i).property) (dom_sq fun i => (c i).property)
  have ht' := mem_FinSeq_dom ht
  have h2 : ∀ i : Fin n, app t (num i) ∈ M := fun i =>
    ht'.2.app_mem (hd ▸ num_mem_num i.isLt)
  have h3 : t = sq fun i : Fin n => app t (num i) := by
    refine ht'.2.ext (hd ▸ isFunc_sq h2) fun j hj => ?_
    obtain ⟨i, rfl⟩ := exists_eq_num (hd ▸ hj)
    rw [app_sq h2]
  rw [h3, sq_mem_Sat φ h2]
  exact (SetModel.rIn_iff φ fun i => (⟨_, h2 i⟩ : setSub M)).2 (hM M h1 _)

/-- The existence of the set of the elements with a property is expressed by a formula. -/
theorem exists_compr_code {l : V} (hc : c ∈ Vs (omega : V)) (hl : l ∈ (omega : V)) :
    ∃ c', c' ∈ Vs (omega : V) ∧ ∀ M s, s ∈ FinSeq M → dom s = l →
      (s ∈ Sat M c' ↔ ∃ b, b ∈ M ∧ ∀ z, z ∈ M → (z ∈ b ↔ snoc s z ∈ Sat M c)) := by
  have hid : IsFunc (lam l fun i => i) l (succ l) := (isFn_lam l).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_succ.2 (.inl hi)
  obtain ⟨e, he, h1⟩ := exists_rename_snoc hc hl (succ_mem_omega hl) hid
  refine ⟨cEx (cAll (cIff (cMem (succ l) l) e)), cEx_mem (cAll_mem (cIff_mem (cMem_mem
    (mem_Vs_omega_of_mem_omega (succ_mem_omega hl)) (mem_Vs_omega_of_mem_omega hl)) he)),
    fun M s hs hds => ?_⟩
  rw [mem_Sat_cEx hs]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  have hsb := snoc_mem_FinSeq hs hb
  have hdb : dom (snoc s b) = succ l := by rw [dom_snoc hs hb, hds]
  rw [mem_Sat_cAll hsb]
  refine forall₂_congr fun z hz => ?_
  rw [mem_Sat_cIff (snoc_mem_FinSeq hsb hz), mem_Sat_cMem (snoc_mem_FinSeq hsb hz), ← h1 M s _ z hs
    hsb hz hds hdb fun i hi => by rw [app_lam hi, app_snoc hs hb (hds ▸ hi)], ← hdb,
    app_snoc_dom hsb hz, app_snoc hsb hz (by rw [hdb]; exact mem_succ.2 (.inr rfl)), ← hds,
    app_snoc_dom hs hb]

/-- The formula with the code `c` can be stated for the pair of two variables. -/
theorem exists_opair_code {l m f i j : V} (hc : c ∈ Vs (omega : V)) (hl : l ∈ (omega : V))
    (hm : m ∈ (omega : V)) (hf : IsFunc f l m) (hi : i ∈ m) (hj : j ∈ m) :
    ∃ e, e ∈ Vs (omega : V) ∧ ∀ M s t, IsTrans M → s ∈ FinSeq M → t ∈ FinSeq M → dom s = l →
      dom t = m → (∀ k, k ∈ l → app t (app f k) = app s k) →
      (t ∈ Sat M e ↔ opair (app t i) (app t j) ∈ M ∧
        snoc s (opair (app t i) (app t j)) ∈ Sat M c) := by
  obtain ⟨φ, hφ, h1⟩ := D0.isOpair (n := 3) (f := fun _ c => c 0) (g := fun _ c => c 1)
    (h := fun _ c => c 2) ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
  have hg : ∀ k : Fin 3, (![m, i, j] : Fin 3 → V) k ∈ succ m := fun k => by
    fin_cases k
    exacts [mem_succ.2 (.inr rfl), mem_succ.2 (.inl hi), mem_succ.2 (.inl hj)]
  obtain ⟨o, ho, h2⟩ := exists_rename (code φ) (code_mem_Vs φ) (num 3) (succ m) (sq ![m, i, j])
    (num_mem_omega 3) (succ_mem_omega hm) (isFunc_sq hg)
  obtain ⟨c₁, hc₁, h3⟩ := exists_rename_snoc hc hl hm hf
  refine ⟨cEx (cAnd o c₁), cEx_mem (cAnd_mem ho hc₁), fun M s t hM hs ht hds hdt h4 => ?_⟩
  have ht' := (mem_FinSeq_dom ht).2
  have hti := ht'.app_mem (hdt ▸ hi)
  have htj := ht'.app_mem (hdt ▸ hj)
  have h5 : ∀ p, p ∈ M → (snoc t p ∈ Sat M (cAnd o c₁) ↔
      p = opair (app t i) (app t j) ∧ snoc s p ∈ Sat M c) := fun p hp => by
    have htp := snoc_mem_FinSeq ht hp
    have hp' : ∀ k : Fin 3, (![p, app t i, app t j] : Fin 3 → V) k ∈ M := fun k => by
      fin_cases k
      exacts [hp, hti, htj]
    rw [mem_Sat_cAnd htp, ← h3 M s t p hs ht hp hds hdt h4,
      ← h2 M (sq ![p, app t i, app t j]) _ (sq_mem_FinSeq hp') htp (dom_sq hp')
        (by rw [dom_snoc ht hp, hdt]) fun k hk => ?_, sq_mem_Sat φ hp', rIn_iff_of_delta0 hM hφ hp',
      ← h1 ⟨V⟩]
    · exact Iff.rfl
    · obtain ⟨k, rfl⟩ := exists_eq_num hk
      rw [app_sq hg, app_sq hp']
      fin_cases k
      · change app (snoc t p) m = p
        rw [← hdt, app_snoc_dom ht hp]
      · exact app_snoc ht hp (hdt ▸ hi)
      · exact app_snoc ht hp (hdt ▸ hj)
  rw [mem_Sat_cEx ht]
  constructor
  · rintro ⟨p, hp, h6⟩
    obtain ⟨rfl, h7⟩ := (h5 p hp).1 h6
    exact ⟨hp, h7⟩
  · exact fun h6 => ⟨_, h6.1, (h5 _ h6.1).2 ⟨rfl, h6.2⟩⟩

/-- The instance of collection for the formula with the code `c` is expressed by a formula. -/
theorem exists_coll_code {l : V} (hc : c ∈ Vs (omega : V)) (hl : l ∈ (omega : V)) :
    ∃ e, e ∈ Vs (omega : V) ∧ ∀ M s a, IsTrans M → s ∈ FinSeq M → a ∈ M → dom s = l →
      (snoc s a ∈ Sat M e ↔
        ((∀ x, x ∈ M → x ∈ a → ∃ y, y ∈ M ∧ opair x y ∈ M ∧ snoc s (opair x y) ∈ Sat M c) →
          ∃ b, b ∈ M ∧ ∀ x, x ∈ M → x ∈ a → ∃ y, y ∈ M ∧ y ∈ b ∧ opair x y ∈ M ∧
            snoc s (opair x y) ∈ Sat M c)) := by
  have h1 := succ_mem_omega hl
  have h2 := succ_mem_omega h1
  have h3 := succ_mem_omega h2
  have h4 := succ_mem_omega h3
  have hV : ∀ {i : V}, i ∈ (omega : V) → i ∈ Vs (omega : V) := mem_Vs_omega_of_mem_omega
  have hself : ∀ i : V, i ∈ succ i := fun i => mem_succ.2 (.inr rfl)
  have hup : ∀ {i j : V}, i ∈ j → i ∈ succ j := fun h => mem_succ.2 (.inl h)
  have hid : ∀ {m : V}, (∀ i, i ∈ l → i ∈ m) → IsFunc (lam l fun i => i) l m := fun h =>
    (isFn_lam l).isFunc fun i hi => by rw [app_lam hi]; exact h i hi
  obtain ⟨e₁, he₁, k1⟩ := exists_opair_code hc hl h3 (hid fun i hi => hup (hup (hup hi)))
    (hup (hself (succ l))) (hself (succ (succ l)))
  obtain ⟨e₂, he₂, k2⟩ := exists_opair_code hc hl h4 (hid fun i hi => hup (hup (hup (hup hi))))
    (hup (hself (succ (succ l)))) (hself (succ (succ (succ l))))
  refine ⟨cImp (cAll (cImp (cMem (succ l) l) (cEx e₁)))
    (cEx (cAll (cImp (cMem (succ (succ l)) l) (cEx (cAnd (cMem (succ (succ (succ l))) (succ l))
      e₂))))), ?_, fun M s a hM hs ha hds => ?_⟩
  · exact cImp_mem (cAll_mem (cImp_mem (cMem_mem (hV h1) (hV hl)) (cEx_mem he₁)))
      (cEx_mem (cAll_mem (cImp_mem (cMem_mem (hV h2) (hV hl)) (cEx_mem (cAnd_mem
        (cMem_mem (hV h3) (hV h1)) he₂)))))
  have hsa := snoc_mem_FinSeq hs ha
  have da : dom (snoc s a) = succ l := by rw [dom_snoc hs ha, hds]
  have va : app (snoc s a) l = a := hds ▸ app_snoc_dom hs ha
  rw [mem_Sat_cImp hsa]
  refine imp_congr ?_ ?_
  · rw [mem_Sat_cAll hsa]
    refine forall₂_congr fun x hx => ?_
    have hsx := snoc_mem_FinSeq hsa hx
    have dx : dom (snoc (snoc s a) x) = succ (succ l) := by rw [dom_snoc hsa hx, da]
    have vx : app (snoc (snoc s a) x) (succ l) = x := da ▸ app_snoc_dom hsa hx
    have vxa : app (snoc (snoc s a) x) l = a := by rw [app_snoc hsa hx (da ▸ hself l), va]
    rw [mem_Sat_cImp hsx, mem_Sat_cMem hsx, vx, vxa, mem_Sat_cEx hsx]
    refine imp_congr_right fun _ => exists_congr fun y => and_congr_right fun hy => ?_
    have hsy := snoc_mem_FinSeq hsx hy
    have dy : dom (snoc (snoc (snoc s a) x) y) = succ (succ (succ l)) := by rw [dom_snoc hsx hy, dx]
    rw [k1 M s _ hM hs hsy hds dy fun i hi => ?_, app_snoc hsx hy (dx ▸ hself _), vx,
      show app (snoc (snoc (snoc s a) x) y) (succ (succ l)) = y from dx ▸ app_snoc_dom hsx hy]
    rw [app_lam hi, app_snoc hsx hy (dx ▸ hup (hup hi)), app_snoc hsa hx (da ▸ hup hi),
      app_snoc hs ha (hds ▸ hi)]
  · rw [mem_Sat_cEx hsa]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    have hsb := snoc_mem_FinSeq hsa hb
    have db : dom (snoc (snoc s a) b) = succ (succ l) := by rw [dom_snoc hsa hb, da]
    have vb : app (snoc (snoc s a) b) (succ l) = b := da ▸ app_snoc_dom hsa hb
    have vba : app (snoc (snoc s a) b) l = a := by rw [app_snoc hsa hb (da ▸ hself l), va]
    rw [mem_Sat_cAll hsb]
    refine forall₂_congr fun x hx => ?_
    have hsx := snoc_mem_FinSeq hsb hx
    have dx : dom (snoc (snoc (snoc s a) b) x) = succ (succ (succ l)) := by rw [dom_snoc hsb hx, db]
    have vx : app (snoc (snoc (snoc s a) b) x) (succ (succ l)) = x := db ▸ app_snoc_dom hsb hx
    have vxb : app (snoc (snoc (snoc s a) b) x) (succ l) = b := by
      rw [app_snoc hsb hx (db ▸ hself _), vb]
    have vxa : app (snoc (snoc (snoc s a) b) x) l = a := by
      rw [app_snoc hsb hx (db ▸ hup (hself l)), vba]
    rw [mem_Sat_cImp hsx, mem_Sat_cMem hsx, vx, vxa, mem_Sat_cEx hsx]
    refine imp_congr_right fun _ => exists_congr fun y => and_congr_right fun hy => ?_
    have hsy := snoc_mem_FinSeq hsx hy
    have dy : dom (snoc (snoc (snoc (snoc s a) b) x) y) = succ (succ (succ (succ l))) := by
      rw [dom_snoc hsx hy, dx]
    have vy : app (snoc (snoc (snoc (snoc s a) b) x) y) (succ (succ (succ l))) = y :=
      dx ▸ app_snoc_dom hsx hy
    rw [mem_Sat_cAnd hsy, mem_Sat_cMem hsy, vy, app_snoc hsx hy (dx ▸ hup (hself _)), vxb,
      k2 M s _ hM hs hsy hds dy fun i hi => ?_, app_snoc hsx hy (dx ▸ hself _), vx, vy]
    rw [app_lam hi, app_snoc hsx hy (dx ▸ hup (hup (hup hi))), app_snoc hsb hx (db ▸ hup (hup hi)),
      app_snoc hsa hb (da ▸ hup hi), app_snoc hs ha (hds ▸ hi)]

/-- The pair of the variables `0` and `1` exists. -/
def pairF : L.BoundedFormula Empty 2 :=
  ∃' ∀' ((Term.var (.inr 3) ∈' Term.var (.inr 2)) ⇔
    ((Term.var (.inr 3) =' Term.var (.inr 0)) ⊔ (Term.var (.inr 3) =' Term.var (.inr 1))))

/-- The union of the variable `0` exists. -/
def unionF : L.BoundedFormula Empty 1 :=
  ∃' ∀' ((Term.var (.inr 2) ∈' Term.var (.inr 1)) ⇔
    ∃' ((Term.var (.inr 3) ∈' Term.var (.inr 0)) ⊓ (Term.var (.inr 2) ∈' Term.var (.inr 3))))

/-- The power set of the variable `0` exists. -/
def powerF : L.BoundedFormula Empty 1 :=
  ∃' ∀' ((Term.var (.inr 2) ∈' Term.var (.inr 1)) ⇔
    ∀' ((Term.var (.inr 3) ∈' Term.var (.inr 2)) ⟹ (Term.var (.inr 3) ∈' Term.var (.inr 0))))

section Formulas

variable {S : Type u} [L.Structure S]

theorem realize_pairF (c : Fin 2 → S) :
    pairF.Realize Empty.elim c ↔ ∃ b : S, ∀ z : S, z ∈ b ↔ z = c 0 ∨ z = c 1 := by
  simp [pairF, Fin.snoc]

theorem realize_unionF (c : Fin 1 → S) :
    unionF.Realize Empty.elim c ↔ ∃ b : S, ∀ z : S, z ∈ b ↔ ∃ w : S, w ∈ c 0 ∧ z ∈ w := by
  simp [unionF, Fin.snoc]

theorem realize_powerF (c : Fin 1 → S) :
    powerF.Realize Empty.elim c ↔ ∃ b : S, ∀ z : S, z ∈ b ↔ ∀ w : S, w ∈ z → w ∈ c 0 := by
  simp [powerF, Fin.snoc]

end Formulas

/-- A finite sequence of positive length arises from a shorter one by adding an entry. -/
theorem exists_eq_snoc {t l : V} (ht : t ∈ FinSeq N) (hd : dom t = succ l) :
    ∃ s a, s ∈ FinSeq N ∧ a ∈ N ∧ dom s = l ∧ t = snoc s a := by
  have key : t = ∅ ∨ ∃ s a, s ∈ FinSeq N ∧ a ∈ N ∧ t = snoc s a :=
    FinSeq_induction_mem (Q := fun t => t = ∅ ∨ ∃ s a, s ∈ FinSeq N ∧ a ∈ N ∧ t = snoc s a)
      (.inl rfl) (fun s x hs hx _ => .inr ⟨s, x, hs, hx, rfl⟩) ht
  rcases key with rfl | ⟨s, a, hs, ha, rfl⟩
  · rw [dom_empty_eq] at hd
    exact (notMem_empty l (hd ▸ mem_succ.2 (.inr rfl))).elim
  · refine ⟨s, a, hs, ha, ?_, rfl⟩
    rw [dom_snoc hs ha] at hd
    exact succ_inj hd

/-- A transitive set that satisfies the axiom of pairing is closed under pairs. -/
theorem upair_mem_of_realize {y : V} (hN : IsTrans N)
    (h : ∀ c : Fin 2 → setSub N, pairF.Realize Empty.elim c) (hx : x ∈ N) (hy : y ∈ N) :
    upair x y ∈ N := by
  obtain ⟨b, hb⟩ := (realize_pairF ![(⟨x, hx⟩ : setSub N), ⟨y, hy⟩]).1 (h _)
  rw [show upair x y = b from ext fun z => ?_]
  · exact b.2
  · rw [mem_upair]
    refine ⟨?_, fun hz => ?_⟩
    · rintro (rfl | rfl)
      exacts [SetModel.coe_mem_coe.2 ((hb ⟨_, hx⟩).2 (.inl rfl)),
        SetModel.coe_mem_coe.2 ((hb ⟨_, hy⟩).2 (.inr rfl))]
    · exact ((hb ⟨z, hN _ b.2 _ hz⟩).1 (SetModel.coe_mem_coe.1 hz)).imp (congrArg Subtype.val)
        (congrArg Subtype.val)

/-- A transitive set that satisfies the axiom of union is closed under unions. -/
theorem sUnion_mem_of_realize (hN : IsTrans N)
    (h : ∀ c : Fin 1 → setSub N, unionF.Realize Empty.elim c) (hx : x ∈ N) : sUnion x ∈ N := by
  obtain ⟨b, hb⟩ := (realize_unionF ![(⟨x, hx⟩ : setSub N)]).1 (h _)
  rw [show sUnion x = b from ext fun z => ?_]
  · exact b.2
  · rw [mem_sUnion]
    refine ⟨fun ⟨w, h2, h3⟩ => ?_, fun hz => ?_⟩
    · have hw := hN _ hx w h2
      exact SetModel.coe_mem_coe.2 ((hb ⟨z, hN _ hw z h3⟩).2
        ⟨⟨w, hw⟩, SetModel.coe_mem_coe.1 h2, SetModel.coe_mem_coe.1 h3⟩)
    · obtain ⟨w, h2, h3⟩ := (hb ⟨z, hN _ b.2 _ hz⟩).1 (SetModel.coe_mem_coe.1 hz)
      exact ⟨w, SetModel.coe_mem_coe.2 h2, SetModel.coe_mem_coe.2 h3⟩

/-- A transitive set that satisfies the power set axiom contains the set of its elements that are
subsets of a given element. -/
theorem sep_subset_mem_of_realize (hN : IsTrans N)
    (h : ∀ c : Fin 1 → setSub N, powerF.Realize Empty.elim c) (hx : x ∈ N) :
    sep N (fun y => y ⊆ x) ∈ N := by
  obtain ⟨b, hb⟩ := (realize_powerF ![(⟨x, hx⟩ : setSub N)]).1 (h _)
  rw [show sep N (fun y => y ⊆ x) = b from ext fun z => ?_]
  · exact b.2
  · rw [mem_sep]
    refine ⟨fun h2 => SetModel.coe_mem_coe.2 ((hb ⟨z, h2.1⟩).2 fun w hw =>
      SetModel.coe_mem_coe.1 (h2.2 w (SetModel.coe_mem_coe.2 hw))), fun hz => ?_⟩
    have hzN := hN _ b.2 _ hz
    exact ⟨hzN, fun w hw => SetModel.coe_mem_coe.2 ((hb ⟨z, hzN⟩).1
      (SetModel.coe_mem_coe.1 hz) ⟨w, hN _ hzN w hw⟩ (SetModel.coe_mem_coe.1 hw))⟩

theorem IsZFs.realize_pairF (h : IsZFs M) (c : Fin 2 → setSub M) :
    pairF.Realize Empty.elim c := (SetModel.realize_pairF c).2 ⟨⟨_, h.2.2.1 _ _ (c 0).2 (c 1).2⟩,
  fun z => by rw [← SetModel.coe_mem_coe, Subtype.ext_iff, Subtype.ext_iff]; exact mem_upair⟩

theorem IsZFs.realize_unionF (h : IsZFs M) (c : Fin 1 → setSub M) :
    unionF.Realize Empty.elim c := (SetModel.realize_unionF c).2 ⟨⟨_, h.2.2.2.1 _ (c 0).2⟩,
  fun z => by
    rw [← SetModel.coe_mem_coe]
    exact mem_sUnion.trans ⟨fun ⟨w, h2, h3⟩ => ⟨⟨w, h.1 _ (c 0).2 w h2⟩,
      SetModel.coe_mem_coe.1 h2, SetModel.coe_mem_coe.1 h3⟩,
      fun ⟨w, h2, h3⟩ => ⟨w, SetModel.coe_mem_coe.2 h2, SetModel.coe_mem_coe.2 h3⟩⟩⟩

theorem IsZFs.realize_powerF (h : IsZFs M) (c : Fin 1 → setSub M) :
    powerF.Realize Empty.elim c := (SetModel.realize_powerF c).2 ⟨⟨_, h.2.2.2.2.1 _ (c 0).2⟩,
  fun z => by
    rw [← SetModel.coe_mem_coe]
    change (z : V) ∈ sep M (fun y => y ⊆ c 0) ↔ _
    rw [mem_sep]
    exact ⟨fun h2 w hw => SetModel.coe_mem_coe.1 (h2.2 w (SetModel.coe_mem_coe.2 hw)),
      fun h2 => ⟨z.2, fun w hw =>
        SetModel.coe_mem_coe.2 (h2 ⟨w, h.1 _ z.2 w hw⟩ (SetModel.coe_mem_coe.1 hw))⟩⟩⟩

/-- **A transitive set that is locally elementarily equivalent to models of ZF is a model of ZF.**
-/
theorem isZFs_of_local (hN : IsTrans N) (hω : omega ∈ N) (h : LocZF N) : IsZFs N := by
  have hS : ∀ {M D : V}, D ∈ PDef M → ∃ c s, c ∈ Vs (omega : V) ∧ s ∈ FinSeq M ∧
      ∀ x, x ∈ M → (x ∈ D ↔ snoc s x ∈ Sat M c) := fun hD => by
    obtain ⟨-, c, hc, s, hs, h1⟩ := mem_PDef.1 hD
    exact ⟨c, s, hc, hs, h1⟩
  have hD : ∀ {M s c : V}, c ∈ Vs (omega : V) → s ∈ FinSeq M →
      (sep M fun z => snoc s z ∈ Sat M c) ∈ PDef M := fun hc hs =>
    mem_PDef.2 ⟨fun z hz => ((mem_sep (by prove_def)).1 hz).1, _, hc, _, hs, fun x hx => by
      rw [mem_sep]; tauto⟩
  refine ⟨hN, ⟨omega, hω, empty_mem_omega, fun x => succ_mem_omega⟩, fun x y hx hy => ?_,
    fun x hx => ?_, fun x hx => ?_, fun D hDN => ⟨fun a ha => ?_, fun a ha h1 => ?_⟩⟩
  · exact upair_mem_of_realize hN (h.realize pairF fun M hM => hM.realize_pairF) hx hy
  · exact sUnion_mem_of_realize hN (h.realize unionF fun M hM => hM.realize_unionF) hx
  · exact sep_subset_mem_of_realize hN (h.realize powerF fun M hM => hM.realize_powerF) hx
  · -- separation
    obtain ⟨c, s, hc, hs, h1⟩ := hS hDN
    have hl := (mem_FinSeq_dom hs).1
    have hid : IsFunc (lam (dom s) fun i => i) (dom s) (succ (dom s)) :=
      (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_succ.2 (.inl hi)
    obtain ⟨e, he, h2⟩ := exists_rename_snoc hc hl (succ_mem_omega hl) hid
    obtain ⟨c', hc', h3⟩ := exists_compr_code (cAnd_mem (cMem_mem (mem_Vs_omega_of_mem_omega
      (succ_mem_omega hl)) (mem_Vs_omega_of_mem_omega hl)) he) (succ_mem_omega hl)
    have key : ∀ M t a, t ∈ FinSeq M → a ∈ M → dom t = dom s → ∀ z, z ∈ M →
        (snoc (snoc t a) z ∈ Sat M (cAnd (cMem (succ (dom s)) (dom s)) e) ↔
          z ∈ a ∧ snoc t z ∈ Sat M c) := by
      intro M t a ht ha hd z hz
      have hta := snoc_mem_FinSeq ht ha
      have hda : dom (snoc t a) = succ (dom s) := by rw [dom_snoc ht ha, hd]
      rw [mem_Sat_cAnd (snoc_mem_FinSeq hta hz), mem_Sat_cMem (snoc_mem_FinSeq hta hz),
        ← h2 M t _ z ht hta hz hd hda fun i hi => by rw [app_lam hi, app_snoc ht ha (hd ▸ hi)],
        ← hda, app_snoc_dom hta hz, app_snoc hta hz (by rw [hda]; exact mem_succ.2 (.inr rfl)),
        ← hd, app_snoc_dom ht ha]
    have h4 := h.valid hc' (fun M hM t ht hd => ?_) (snoc_mem_FinSeq hs ha) (dom_snoc hs ha)
    · obtain ⟨b, hb, h5⟩ := (h3 N _ (snoc_mem_FinSeq hs ha) (dom_snoc hs ha)).1 h4
      rw [show a ∩ D = b from ext fun z => ?_]
      · exact hb
      · rw [mem_inter]
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · have hzN := hN _ ha _ hz.1
          exact (h5 z hzN).2 ((key N s a hs ha rfl z hzN).2 ⟨hz.1, (h1 z hzN).1 hz.2⟩)
        · have hzN := hN _ hb _ hz
          have h6 := (key N s a hs ha rfl z hzN).1 ((h5 z hzN).1 hz)
          exact ⟨h6.1, (h1 z hzN).2 h6.2⟩
    · -- the instance of separation holds in the models of ZF
      obtain ⟨t, a, ht₁, ha', hd', rfl⟩ := exists_eq_snoc ht hd
      refine (h3 M _ (snoc_mem_FinSeq ht₁ ha') hd).2 ⟨_, (hM.2.2.2.2.2 _ (hD hc ht₁)).1 a ha',
        fun z hz => ?_⟩
      rw [key M t a ht₁ ha' hd' z hz, mem_inter, mem_sep]
      tauto
  · -- collection
    obtain ⟨c, s, hc, hs, h2⟩ := hS hDN
    have hl := (mem_FinSeq_dom hs).1
    obtain ⟨e, he, h3⟩ := exists_coll_code hc hl
    have h4 := h.valid he (fun M hM t ht hd => ?_) (snoc_mem_FinSeq hs ha) (dom_snoc hs ha)
    · have hDs : D ⊆ N := (mem_PDef.1 hDN).1
      obtain ⟨b, hb, h5⟩ := (h3 N s a hN hs ha rfl).1 h4 fun x _ hxa =>
        (h1 x hxa).imp fun y hy => ⟨hy.1, hDs _ hy.2, (h2 _ (hDs _ hy.2)).1 hy.2⟩
      exact ⟨b, hb, fun x hx => (h5 x (hN _ ha _ hx) hx).imp fun y hy =>
        ⟨hy.2.1, (h2 _ hy.2.2.1).2 hy.2.2.2⟩⟩
    · -- the instance of collection holds in the models of ZF
      obtain ⟨t, a, ht₁, ha', hd', rfl⟩ := exists_eq_snoc ht hd
      refine (h3 M t a hM.1 ht₁ ha' hd').2 fun h5 => ?_
      obtain ⟨b, hb, h6⟩ := (hM.2.2.2.2.2 _ (hD hc ht₁)).2 a ha' fun x hx =>
        (h5 x (hM.1 _ ha' _ hx) hx).imp fun y hy => ⟨hy.1, by rw [mem_sep]; exact hy.2⟩
      refine ⟨b, hb, fun x _ hx => (h6 x hx).imp fun y hy => ?_⟩
      have h7 := hy.2
      rw [mem_sep] at h7
      exact ⟨hM.1 _ hb _ hy.1, hy.1, h7⟩

/-- The hereditarily finite sets belong to every transitive model of ZF. -/
theorem IsZFs.Vs_omega_mem (hN : IsZFs N) : Vs omega ∈ N := by
  have := hN.isZF
  have h1 := (Vs omega : setSub N).2
  rwa [show ((Vs omega : setSub N) : V) = Vs omega from (setEmb hN.1).map_Vs_omega] at h1

theorem IsZFs.Vs_omega_subset (hN : IsZFs N) : Vs omega ⊆ N := hN.1 _ hN.Vs_omega_mem

theorem IsZFs.omega_mem (hN : IsZFs N) : omega ∈ N := by
  have := hN.isZF
  have h1 := (omega : setSub N).2
  rwa [show ((omega : setSub N) : V) = omega from (setEmb hN.1).map_omega] at h1

/-- An elementary correspondence between transitive sets relates `ω` only to `ω`. -/
theorem Cor.eq_omega (h : Cor M M' ρ) (hM : IsTrans M) (hM' : IsTrans M')
    (hx : opair omega x' ∈ ρ) : x' = omega := by
  obtain ⟨φ, hφ, h1⟩ := D0.isOmega (n := 1) (f := fun _ c => c 0) ⟨0, fun _ _ => rfl⟩
  have h2 := h.rIn_iff φ (c := ![omega]) (c' := ![x']) fun i => by fin_cases i; exact hx
  rw [rIn_iff_of_delta0 hM hφ fun i => by fin_cases i; exact h.fst_mem hx,
    rIn_iff_of_delta0 hM' hφ fun i => by fin_cases i; exact h.snd_mem hx, ← h1 ⟨V⟩, ← h1 ⟨V⟩] at h2
  exact h2.1 rfl

/-- Corresponding elements of transitive sets are ordinals at the same time. -/
theorem Cor.isOrd_iff (h : Cor M M' ρ) (hM : IsTrans M) (hM' : IsTrans M')
    (hx : opair x x' ∈ ρ) : IsOrd x ↔ IsOrd x' := by
  obtain ⟨φ, hφ, h1⟩ : D0 fun A (c : Fin 1 → A) => IsOrd (c 0) :=
    .and (.isTrans ⟨0, fun _ _ => rfl⟩) (.ball ⟨0, fun _ _ => rfl⟩ (.isTrans ⟨_, fun _ _ => rfl⟩))
  have h2 := h.rIn_iff φ (c := ![x]) (c' := ![x']) fun i => by fin_cases i; exact hx
  rwa [rIn_iff_of_delta0 hM hφ fun i => by fin_cases i; exact h.fst_mem hx,
    rIn_iff_of_delta0 hM' hφ fun i => by fin_cases i; exact h.snd_mem hx, ← h1 ⟨V⟩, ← h1 ⟨V⟩] at h2

/-- The ordinals of a level `L_β(X)` that is a model of ZF are the elements of `β`. -/
theorem IsZFs.mem_of_isOrd {X β ξ : V} (hβ : IsOrd β) (h : IsZFs (Lv X β)) (hξ : IsOrd ξ)
    (h1 : ξ ∈ Lv X β) : ξ ∈ β := by
  by_contra h2
  have := h.isZF
  have h3 := (Lv (⟨X, self_mem_Lv X β⟩ : setSub (Lv X β)) ⟨ξ, h1⟩).2
  rw [show ((Lv (⟨X, self_mem_Lv X β⟩ : setSub (Lv X β)) ⟨ξ, h1⟩ : setSub (Lv X β)) : V) = Lv X ξ
    from (setEmb h.1).map_Lv _ _] at h3
  exact mem_irrefl _ (Lv_mono ((hξ.not_mem_iff hβ).1 h2) _ h3)

/-- **Condensation, the last step.** A transitive model of ZF that satisfies `V = L(X)` is a level
`L_β(X)`, where `β` is the set of its ordinals: the levels of `L(X)` are absolute. -/
theorem eq_Lv_of_forall_inL {X : V} (hN : IsZFs N) [IsZF (setSub N)] (hX : X ∈ N)
    (h : ∀ x : setSub N, InL (⟨X, hX⟩ : setSub N) x) :
    IsOrd (sep N fun ξ => IsOrd ξ) ∧ N = Lv X (sep N fun ξ => IsOrd ξ) := by
  let e := setEmb hN.1
  have hmem : ∀ ξ : V, ξ ∈ (sep N fun ξ => IsOrd ξ) ↔ ξ ∈ N ∧ IsOrd ξ := fun ξ =>
    mem_sep (by prove_def)
  refine ⟨⟨fun ξ hξ η hη => ?_, fun ξ hξ => ((hmem ξ).1 hξ).2.1⟩, ext fun x => ⟨fun hx => ?_,
    fun hx => ?_⟩⟩
  · have h1 := (hmem ξ).1 hξ
    exact (hmem η).2 ⟨hN.1 _ h1.1 _ hη, h1.2.mem hη⟩
  · obtain ⟨α, hα, h1⟩ := h ⟨x, hx⟩
    have h2 : x ∈ Lv X (α : V) := by
      have := e.mem_iff.2 h1
      rwa [e.map_Lv] at this
    have h3 : IsOrd (α : V) := e.isOrd_iff.2 hα
    exact mem_Lv.2 ((mem_Lv.1 h2).imp_right fun ⟨γ, hγ, h4⟩ =>
      ⟨γ, (hmem γ).2 ⟨hN.1 _ α.2 _ hγ, h3.mem hγ⟩, h4⟩)
  · rcases mem_Lv.1 hx with h1 | ⟨γ, hγ, h1⟩
    · have h2 : tc (upair X X) ∈ N := by
        have := (tc (upair (⟨X, hX⟩ : setSub N) ⟨X, hX⟩)).2
        rwa [show ((tc (upair (⟨X, hX⟩ : setSub N) ⟨X, hX⟩) : setSub N) : V) = tc (upair X X) by
          change e _ = _
          rw [e.map_tc, e.map_upair]; rfl] at this
      exact hN.1 _ h2 _ h1
    · have h3 := (hmem γ).1 hγ
      have h2 : PDef (Lv X γ) ∈ N := by
        have := (PDef (Lv (⟨X, hX⟩ : setSub N) ⟨γ, h3.1⟩)).2
        rwa [show ((PDef (Lv (⟨X, hX⟩ : setSub N) ⟨γ, h3.1⟩) : setSub N) : V) = PDef (Lv X γ) by
          change e _ = _
          rw [e.map_PDef, e.map_Lv]; rfl] at this
      exact hN.1 _ h2 _ h1

end SetModel
