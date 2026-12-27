module

public import Larson2012.Basic.SetTheory.BoundedDigits
public import Larson2012.Sharps.ConditionsFormula
public import Larson2012.Sharps.InnerModels
public import Larson2012.Sharps.SetsOfReals
public import SetModel.StationaryTower.HullPair

/-!
# Theories that are coded by sets of reals (Section 7)

The set `A` is the set of the reals of `L(A)`, and `u` is an enumeration of `V_ω`. A set `C ⊆ A`
codes the set `decodeSet u C` of the sentences `decode u x` for `x ∈ C`.

* `Codes u x y q`: the real `x` codes the sentence `(y, q)`. The definition compares digits and has
  only quantifiers over `V_ω`.
* `exists_code`: every sentence of the language of `A^#` has a code in `A`.
* `IsThyCodes S A u C`: the elements of `C` code sentences, `C` contains all codes in `A` of these
  sentences, and the set of the sentences satisfies the conditions `IsThy`. One `Δ₀` formula with
  the parameters `V_ω`, `S = FinSeq (A ∪ ω)`, `A`, `u` and `C` says this
  (`exists_delta0_isThyCodes`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A C S i k p q u w x y z : V}

/-- The set of the sentences that are coded by the elements of `C`. -/
noncomputable def decodeSet (u C : V) : V := repl C fun x => decode u x

theorem mem_decodeSet : z ∈ decodeSet u C ↔ ∃ x, x ∈ C ∧ z = decode u x := mem_repl (by prove_def)

/-! ### The digits of a code -/

/-- The digit `k` of the row `i` of the real `odd (odd x)` is the digit `n` of `x`. -/
def IsDig (i k n : V) : Prop :=
  (k ∈ (omega : V) ∧ i ∈ (omega : V)) ∧ n = pos (succ (succ i)) (dbl k)

theorem app_row_odd (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    app (row i (odd (odd x))) k = app x (pos (succ (succ i)) (dbl k)) := by
  rw [row, app_evn hk, od_odd _ hi, od_odd _ (succ_mem_omega hi),
    app_od (succ_mem_omega (succ_mem_omega hi)) (dbl_mem hk)]

/-- A statement about a digit of a row is a statement about a digit of `x`. -/
theorem exists_isDig {P : V → Prop} (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    (∃ n, n ∈ Vs (omega : V) ∧ IsDig i k n ∧ P (app x n)) ↔ P (app (row i (odd (odd x))) k) := by
  rw [app_row_odd hi hk]
  exact ⟨by rintro ⟨_, -, ⟨-, rfl⟩, h⟩; exact h, fun h => ⟨_, omega_subset_Vs_omega _ (pos_mem
    (succ_mem_omega (succ_mem_omega hi)) (dbl_mem hk)), ⟨⟨hk, hi⟩, rfl⟩, h⟩⟩

/-- The entry `e` of a sequence of constants is given by the row `i` of the real `odd (odd x)`, if
`t` is the first digit of this row. -/
def IsEntryAt (x i e t : V) : Prop :=
  (t = ∅ → ∃ b, b ∈ Vs (omega : V) ∧ IsDig i (num 1) b ∧ e = app x b) ∧
    (¬ t = ∅ → ∀ w, w ∈ Vs (omega : V) → (w ∈ e ↔ ∃ k, k ∈ Vs (omega : V) ∧
      ∃ m, m ∈ Vs (omega : V) ∧ (k ∈ (omega : V) ∧ m = dbl k) ∧
        ∃ b, b ∈ Vs (omega : V) ∧ IsDig i (succ m) b ∧
          ∃ v, v ∈ Vs (omega : V) ∧ v = app x b ∧ w = opair k v))

/-- The entry `e` of a sequence of constants is given by the row `i` of the real `odd (odd x)`. -/
def IsEntry (x i e : V) : Prop := ∃ a, a ∈ Vs (omega : V) ∧ IsDig i ∅ a ∧
  ∃ t, t ∈ Vs (omega : V) ∧ t = app x a ∧ IsEntryAt x i e t

theorem isEntry_iff {e : V} (hx : x ∈ Rl V) (hi : i ∈ (omega : V)) (he : e ⊆ Vs (omega : V)) :
    IsEntry x i e ↔ e = cases (tg (row i (odd (odd x))) = ∅) (tg (odd (row i (odd (odd x)))))
      (odd (row i (odd (odd x)))) := by
  have hr := row_mem (odd_mem (odd_mem hx)) hi
  refine (exists_isDig (x := x) (P := fun d => ∃ t, t ∈ Vs (omega : V) ∧ t = d ∧ IsEntryAt x i e t)
    hi empty_mem_omega).trans ?_
  have hHF : ∀ {k r}, r ∈ Rl V → k ∈ (omega : V) → app r k ∈ Vs (omega : V) := fun hr hk =>
    omega_subset_Vs_omega _ ((mem_Rl.1 hr).app_mem hk)
  have h2 : (∃ t, t ∈ Vs (omega : V) ∧ t = app (row i (odd (odd x))) ∅ ∧ IsEntryAt x i e t) ↔
      IsEntryAt x i e (tg (row i (odd (odd x)))) :=
    ⟨by rintro ⟨_, -, rfl, h⟩; exact h, fun h => ⟨_, hHF hr empty_mem_omega, rfl, h⟩⟩
  rw [h2, IsEntryAt]
  by_cases h : tg (row i (odd (odd x))) = ∅
  · rw [cases_pos h, and_iff_left fun h' => (h' h).elim, forall_prop_of_true h,
      exists_isDig (P := fun d => e = d) hi (num_mem_omega 1), tg, app_odd empty_mem_omega,
      dbl_empty]
    rfl
  · rw [cases_neg h, and_iff_right fun h' => (h h').elim, forall_prop_of_true h]
    have hor := odd_mem hr
    have key : ∀ w, w ∈ odd (row i (odd (odd x))) ↔ ∃ k, k ∈ Vs (omega : V) ∧
        ∃ m, m ∈ Vs (omega : V) ∧ (k ∈ (omega : V) ∧ m = dbl k) ∧ ∃ b, b ∈ Vs (omega : V) ∧
          IsDig i (succ m) b ∧ ∃ v, v ∈ Vs (omega : V) ∧ v = app x b ∧ w = opair k v := fun w => by
      rw [(mem_Rl.1 hor).mem_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k, omega_subset_Vs_omega _ hk, _, omega_subset_Vs_omega _ (dbl_mem hk), ⟨hk, rfl⟩,
          (exists_isDig (P := fun d => ∃ v, v ∈ Vs (omega : V) ∧ v = d ∧ _ = opair k v) hi
            (succ_mem_omega (dbl_mem hk))).2 ⟨_, hHF hor hk, app_odd hk, rfl⟩⟩
      · rintro ⟨k, -, _, -, ⟨hk, rfl⟩, h1⟩
        obtain ⟨v, -, rfl, h3⟩ := (exists_isDig (P := fun d => ∃ v, v ∈ Vs (omega : V) ∧ v = d ∧
          w = opair k v) hi (succ_mem_omega (dbl_mem hk))).1 h1
        exact ⟨k, hk, by rw [h3, app_odd hk]⟩
    simp only [← key]
    refine ⟨fun h3 => SetModel.ext fun w => ⟨fun h4 => (h3 w (he w h4)).1 h4,
      fun h4 => (h3 w ?_).2 h4⟩, fun h3 w _ => h3 ▸ Iff.rfl⟩
    obtain ⟨k, hk, rfl⟩ := (mem_Rl.1 hor).mem_iff.1 h4
    exact opair_mem_Vs_omega (omega_subset_Vs_omega _ hk) (hHF hor hk)

/-- **The real `x` codes the sentence `(y, q)`.** -/
def Codes (u x y q : V) : Prop :=
  (∃ k, k ∈ Vs (omega : V) ∧ k = app x ∅ ∧ y = app u k) ∧
    ∃ l, l ∈ Vs (omega : V) ∧ l = app x (num 1) ∧ dom q = l ∧ ∀ i, i ∈ l → IsEntry x i (app q i)

theorem codes_iff {X : V} (hx : x ∈ Rl V) (hq : q ∈ FinSeq X)
    (hX : ∀ e, e ∈ X → e ⊆ Vs (omega : V)) : Codes u x y q ↔ decode u x = opair y q := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hq
  have h1 : app x (num 1) = tg (odd x) := by rw [tg, app_odd empty_mem_omega, dbl_empty]; rfl
  have hHF : ∀ {k}, k ∈ (omega : V) → app x k ∈ (omega : V) := (mem_Rl.1 hx).app_mem
  have hl := hHF (num_mem_omega 1)
  rw [decode, opair_inj, Codes]
  refine and_congr ⟨by rintro ⟨_, -, rfl, rfl⟩; rfl, fun h => ⟨_, omega_subset_Vs_omega _
    (hHF empty_mem_omega), rfl, h.symm⟩⟩ ?_
  constructor
  · rintro ⟨_, -, rfl, h2, h3⟩
    rw [← h1]
    refine (isFn_lam _).ext (h2 ▸ hf.isFn) fun i hi => ?_
    rw [app_lam hi]
    exact ((isEntry_iff hx (mem_omega_subset hl _ hi) (hX _ (hf.app_mem (h2 ▸ hi)))).1
      (h3 i hi)).symm
  · intro h2
    have h3 : dom q = app x (num 1) := by rw [← h2, (isFn_lam _).dom_eq, h1]
    refine ⟨_, omega_subset_Vs_omega _ hl, rfl, h3, fun i hi => ?_⟩
    refine (isEntry_iff hx (mem_omega_subset hl _ hi) (hX _ (hf.app_mem (h3 ▸ hi)))).2 ?_
    rw [← h2, app_lam (h1 ▸ hi)]

/-- For every finite sequence `p` of constants and every number `k`, some real with the first digit
`k` codes the sentence `(u(k), p)`, for all `u`. -/
theorem exists_decode (hk : k ∈ (omega : V)) (hp : p ∈ FinSeq (Rl V ∪ omega)) :
    ∃ x, x ∈ Rl V ∧ tg x = k ∧ ∀ u, decode u x = opair (app u k) p := by
  obtain ⟨r, hr, h1⟩ := exists_row_entries hp
  obtain ⟨hd, hpf⟩ := mem_FinSeq_dom hp
  have h2 := mk_mem hd hr
  refine ⟨mk k (mk (dom p) r), mk_mem hk h2, tg_mk hk h2, fun u => ?_⟩
  rw [decode, tg_mk hk h2, odd_mk hk h2, tg_mk hd hr, odd_mk hd hr]
  congr 1
  exact (isFn_lam _).ext hpf.isFn fun i hi => by rw [app_lam hi, h1 i hi]

/-- **Every sentence of the language of `A^#` has a code in `A`**, because its sequence of constants
belongs to `L(A)` and has a code there. -/
theorem exists_code (hA : IsRealsOf A) (hu : IsEnumHF u) (hz : z ∈ sentences A) :
    ∃ x, x ∈ A ∧ decode u x = z := by
  obtain ⟨c, p, hc, hp, rfl⟩ := mem_prod.1 hz
  obtain ⟨k, hk, rfl⟩ := hu.2 c hc
  let e := InL.emb A
  have he : e (InL.base A) = A := rfl
  rw [← he, ← e.map_omega, ← e.map_union, ← e.map_FinSeq] at hp
  obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
  rw [← e.map_omega] at hk
  obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
  have hAR : ∀ a, a ∈ InL.base A ∪ omega → a ∈ Rl (classSub (InL A)) ∪ omega := fun a ha =>
    mem_union.2 ((mem_union.1 ha).imp (fun h => e.mem_Rl_iff.1 (hA.1 _ (e.mem_iff.2 h))) id)
  obtain ⟨x, hx, h1, h2⟩ := exists_decode hk' (FinSeq_mono hAR _ hp')
  refine ⟨e x, hA.2 _ (e.mem_Rl_iff.2 hx) x.property, ?_⟩
  have h3 := congrArg e (h2 ∅)
  rw [e.map_decode, e.map_opair, decode, opair_inj] at h3
  rw [decode, ← e.map_tg, h1, h3.2]

/-! ### The conditions on a set of codes -/

/-- The set of the sentences `(y, q)` with `q ∈ S` that are coded by the elements of `C`. -/
noncomputable def decSet (S u C : V) : V := sep (prod (Vs omega) S) fun z =>
  ∃ x, x ∈ C ∧ Codes u x (pfst z) (psnd z)

@[defn] protected theorem DP.codes {f g h l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hl : DT l) : DP fun c => Codes (f c) (g c) (h c) (l c) := by
  unfold Codes IsEntry IsEntryAt IsDig; prove_def

theorem opair_mem_decSet : opair y q ∈ decSet S u C ↔
    (y ∈ Vs (omega : V) ∧ q ∈ S) ∧ ∃ x, x ∈ C ∧ Codes u x y q := by
  rw [decSet, mem_sep (by prove_def), pfst_opair, psnd_opair, opair_mem_prod]

/-- The conditions on a set `C` of codes, where `S = FinSeq (A ∪ ω)`: the elements of `C` code
sentences, the elements of `A` with the same values belong to `C`, and the set of these sentences
satisfies the conditions `IsThy`. -/
@[mk_iff isThyCodes_def]
structure IsThyCodes (S A u C : V) : Prop where
  codes : ∀ x, x ∈ C → ∃ y, y ∈ Vs (omega : V) ∧ ∃ q, q ∈ S ∧ Codes u x y q
  closed : ∀ x, x ∈ C → ∀ x', x' ∈ A → ∀ y, y ∈ Vs (omega : V) → ∀ q, q ∈ S →
    Codes u x y q → Codes u x' y q → x' ∈ C
  isThy : IsThy S (decSet S u C)

/-- For `C ⊆ A` the conditions say that `C` is the set of the codes of the sentences of a theory
with the conditions `IsThy`. -/
theorem isThyCodes_iff (hA : IsRealsOf A) (hC : C ⊆ A) :
    IsThyCodes (FinSeq (A ∪ omega)) A u C ↔ decodeSet u C ⊆ sentences A ∧
      C = A ∩ codeSet u (decodeSet u C) ∧ IsThy (FinSeq (A ∪ omega)) (decodeSet u C) := by
  have hX : ∀ e, e ∈ A ∪ omega → e ⊆ Vs (omega : V) := fun e he w hw => by
    rcases mem_union.1 he with he | he
    · obtain ⟨k, hk, rfl⟩ := (mem_Rl.1 (hA.1 e he)).mem_iff.1 hw
      exact opair_mem_Vs_omega (omega_subset_Vs_omega _ hk)
        (omega_subset_Vs_omega _ ((mem_Rl.1 (hA.1 e he)).app_mem hk))
    · exact omega_subset_Vs_omega _ (mem_omega_subset he _ hw)
  have h1 : ∀ {x y q}, x ∈ A → q ∈ FinSeq (A ∪ omega) →
      (Codes u x y q ↔ decode u x = opair y q) := fun hx hq => codes_iff (hA.1 _ hx) hq hX
  have h2 : (∀ x, x ∈ C → decode u x ∈ sentences A) →
      decSet (FinSeq (A ∪ omega)) u C = decodeSet u C := fun h => SetModel.ext fun z => by
    rw [mem_decodeSet]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨y, q, -, -, rfl⟩ := mem_prod.1 ((mem_sep (by prove_def)).1 hz).1
      obtain ⟨⟨-, hq⟩, x, hx, h3⟩ := opair_mem_decSet.1 hz
      exact ⟨x, hx, ((h1 (hC x hx) hq).1 h3).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, q, hy, hq, h3⟩ := mem_prod.1 (h x hx)
      rw [h3, opair_mem_decSet]
      exact ⟨⟨hy, hq⟩, x, hx, (h1 (hC x hx) hq).2 h3⟩
  have h3 : decodeSet u C ⊆ sentences A ↔ ∀ x, x ∈ C → decode u x ∈ sentences A :=
    ⟨fun h x hx => h _ (mem_decodeSet.2 ⟨x, hx, rfl⟩), fun h z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_decodeSet.1 hz; exact h x hx⟩
  have h4 : ∀ x, x ∈ codeSet u (decodeSet u C) ↔ x ∈ Rl V ∧
      ∃ x', x' ∈ C ∧ decode u x = decode u x' := fun x => by
    rw [codeSet, mem_sep (by prove_def), mem_decodeSet]
  rw [h3]
  constructor
  · intro h
    have h5 : ∀ x, x ∈ C → decode u x ∈ sentences A := fun x hx => by
      obtain ⟨y, hy, q, hq, h5⟩ := h.codes x hx
      exact (h1 (hC x hx) hq).1 h5 ▸ opair_mem_prod.2 ⟨hy, hq⟩
    refine ⟨h5, SetModel.ext fun x => ?_, h2 h5 ▸ h.isThy⟩
    rw [mem_inter, h4]
    refine ⟨fun hx => ⟨hC x hx, hA.1 x (hC x hx), x, hx, rfl⟩, fun ⟨hx, _, x', hx', h6⟩ => ?_⟩
    obtain ⟨y, q, hy, hq, h7⟩ := mem_prod.1 (h5 x' hx')
    exact h.closed x' hx' x hx y hy q hq ((h1 (hC x' hx') hq).2 h7) ((h1 hx hq).2 (h6.trans h7))
  · rintro ⟨h5, h6, h7⟩
    refine ⟨fun x hx => ?_, fun x hx x' hx' y _ q hq h8 h9 => ?_, (h2 h5).symm ▸ h7⟩
    · obtain ⟨y, q, hy, hq, h8⟩ := mem_prod.1 (h5 x hx)
      exact ⟨y, hy, q, hq, (h1 (hC x hx) hq).2 h8⟩
    · rw [h6, mem_inter, h4]
      exact ⟨hx', hA.1 x' hx', x, hx, ((h1 hx' hq).1 h9).trans ((h1 (hC x hx) hq).1 h8).symm⟩

/-- A set of sentences is determined by its codes in `A`. -/
theorem decodeSet_inter_codeSet {B : V} (hA : IsRealsOf A) (hu : IsEnumHF u)
    (hB : B ⊆ sentences A) : decodeSet u (A ∩ codeSet u B) = B := SetModel.ext fun z => by
  rw [mem_decodeSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((mem_sep (by prove_def)).1 (mem_inter.1 hx).2).2
  · intro hz
    obtain ⟨x, hx, rfl⟩ := exists_code hA hu (hB z hz)
    exact ⟨x, mem_inter.2 ⟨hx, (mem_sep (by prove_def)).2 ⟨hA.1 x hx, hz⟩⟩, rfl⟩

end Codes

/-! ### The formula -/

section Formula

variable {n : ℕ} {G : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [IsCx G]
  {x u i k m y q : ∀ A : ZModel.{u}, (Fin n → A) → A}

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine HP.dbl ?_ ?_) <;> (prove_ht; done)
    | fail)

theorem hp_isDig (hi : HT G i) (hk : HT G k) (hm : HT G m) :
    HP G fun A c => IsDig (i A c) (k A c) (m A c) := by
  have h : HP (CxH (CxH (CxH CxB.{u}))) fun A c => c 1 ∈ (omega : A) ∧ ∃ d, d ∈ Vs (omega : A) ∧
      (c 2 ∈ (omega : A) ∧ d = dbl (c 2)) ∧ (d ∈ (omega : A) ∧ succ (succ (c 1)) ∈ (omega : A)) ∧
        c 3 = pos (succ (succ (c 1))) d :=
    .and (by prove_hp) (.bex (.and (by prove_hp) (.pos (by prove_ht) (by prove_ht) (by prove_ht))))
  refine HP.comp₃ (R := fun _ x y z => IsDig x y z) (h.congr fun A c _ => ?_) hi hk hm
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, _, omega_subset_Vs_omega _ (dbl_mem h1), ⟨h1, rfl⟩,
      ⟨dbl_mem h1, succ_mem_omega (succ_mem_omega h2)⟩, h3⟩
  · rintro ⟨h1, _, -, ⟨h2, rfl⟩, -, h3⟩
    exact ⟨⟨h2, h1⟩, h3⟩

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_isDig ?_ ?_ ?_) <;> (prove_ht; done)
    | fail)

theorem hp_codes (hu : Vr u) (hx : Vr x) (hy : HT G y) (hq : Vr q) :
    HP G fun A c => Codes (u A c) (x A c) (y A c) (q A c) :=
  HP.compM (k := 1) (l := 3) (R := fun _ x z => Codes (z 0) (z 1) (x 0) (z 2))
    ((show HP (CxV (CxV (CxV (CxH CxB)))) fun _ x => Codes (x 2) (x 3) (x 1) (x 4) by
      unfold Codes IsEntry IsEntryAt; prove_hp).mono fun _ _ h => ⟨h.1, h.2 0⟩)
    (f := ![y]) (g := ![u, x, q]) (fun i => by fin_cases i; assumption)
    fun i => by fin_cases i <;> assumption

end Formula

macro_rules
  | `(tactic| hp_step) => `(tactic| first
    | (with_reducible refine hp_codes ?_ ?_ ?_ ?_) <;> hp_args
    | fail)

/-- The set of the sentences that are coded by the elements of `C` is an example. -/
instance : BddPairs.{u} fun _ S u C => decSet S u C := ⟨by
  simp only [opair_mem_decSet]
  refine .and (.and ?_ (.of_d0 (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (by prove_hp)
  exact (HP.of_d0 ⟨⊤, .imp .falsum .falsum, fun _ _ => by simp⟩).congr (P := fun _ _ => True)
    fun _ _ hc => iff_true_intro hc.2⟩

/-- **The conditions on a set of codes are given by a formula.** One `Δ₀` formula says of `V_ω`,
`S`, `A`, `u` and `C` that `IsThyCodes S A u C` holds. -/
theorem exists_delta0_isThyCodes : ∃ ψ : L.BoundedFormula Empty 5, IsDelta0 ψ ∧
    ∀ {V : Type u} [L.Structure V] [IsZF V] (S A u C : V),
      IsThyCodes S A u C ↔ ψ.Realize Empty.elim ![Vs omega, S, A, u, C] := by
  have h : HP (CxV (CxV (CxV (CxV CxB)))) fun _ c => IsThyCodes (c 1) (c 2) (c 3) (c 4) := by
    simp only [isThyCodes_def]
    refine .and (by prove_hp) (.and (.ballV ⟨_, fun _ _ => rfl⟩ (.ballV ⟨_, fun _ _ => rfl⟩ (.ball
      (.ballV ⟨_, fun _ _ => rfl⟩ (.imp (by prove_hp) (.imp (by prove_hp) (.of_d0
        (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))) ?_)
    exact (hp_isThy (β := fun _ S u C => decSet S u C)).rename ![0, 1, 1, 3, 4] fun _ _ h => h
  obtain ⟨Q, ⟨ψ, hψ, h1⟩, h2⟩ := h
  exact ⟨ψ, hψ, fun {V} _ _ S A u C => (h2 ⟨V⟩ ![Vs omega, S, A, u, C] rfl).trans (h1 ⟨V⟩ _)⟩

end Larson2012
