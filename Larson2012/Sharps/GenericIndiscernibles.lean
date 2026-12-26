module

public import Larson2012.Basic.Forcing.UniformEvaluation
public import Larson2012.Basic.SetTheory.CorrespondenceClosure
public import Larson2012.Sharps.RemarkableModels
public import Larson2012.Sharps.SymmetricTransfer

/-!
# Indiscernibles in generic extensions (Section 7)

Let `A` be the set of the subsets of a transitive set `v` in the models `L_β(A)`, without the
natural numbers (`IsPowBase`), and let `g` be a filter on a partial order `P ∈ A` that meets the
dense sets in `A` (`IsGenOver`). Then `g` is generic over each model `L_β(A)` of ZF.

If `Γ(S, α)` and `Γ(S, α')` are two models of the theory `S` over `A`, then a property of `g`, of a
finite sequence of elements of `A` and of an increasing sequence of indiscernibles does not depend
on the model or on the sequence (`IsGenOver.iff_of_isIncr`): by the forcing theorem it is a property
of a condition in `g` in the model, and all conditions are elements of `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

section Base

variable {V : Type u} [L.Structure V] [IsZF V] {A v x β β' ρ p : V}

/-- In the models `L_β(A)` the set `A` consists of the subsets of the transitive set `v ∈ A` that
are not natural numbers. -/
structure IsPowBase (A v : V) : Prop where
  trans : IsTrans v
  omega_subset : omega ⊆ v
  self_mem : v ∈ A
  mem_iff : ∀ β x, IsOrd β → x ∈ Lv A β → (x ∈ A ↔ x ⊆ v ∧ x ∉ (omega : V))

theorem isPowBase_Vs {γ : V} (hγ : IsOrd γ) (hω : omega ⊆ γ) :
    IsPowBase (Vs (succ γ) \ omega) (Vs γ) := by
  have hω' : (omega : V) ⊆ Vs γ := fun n hn => ord_subset_Vs_self hγ n (hω n hn)
  have h1 : ∀ x : V, x ∈ Vs (succ γ) \ omega ↔ x ⊆ Vs γ ∧ x ∉ (omega : V) := fun x => by
    rw [mem_sdiff, Vs_succ hγ, mem_power]
  exact ⟨isTrans_Vs hγ, hω', (h1 _).2 ⟨Subset.refl _, fun h => mem_irrefl _ (hω' _ h)⟩,
    fun _ x _ _ => h1 x⟩

namespace IsPowBase

variable (h : IsPowBase A v)

theorem subset_Lv : A ⊆ Lv A β := isTrans_Lv A β _ (self_mem_Lv A β)

include h

theorem mem_of_subset (hβ : IsOrd β) (hx : x ∈ Lv A β) (hxv : x ⊆ v) : x ∈ A ∪ omega := by
  by_cases h1 : x ∈ (omega : V)
  · exact mem_union.2 (.inr h1)
  · exact mem_union.2 (.inl ((h.mem_iff β x hβ hx).2 ⟨hxv, h1⟩))

theorem subset_of_mem (hx : x ∈ A ∪ omega) : x ⊆ v := by
  rcases mem_union.1 hx with h1 | h1
  · exact ((h.mem_iff ∅ x isOrd_empty (subset_Lv _ h1)).1 h1).1
  · exact h.trans _ (h.omega_subset _ h1)

theorem notMem : ∀ a, a ∈ A → a ∉ (omega : V) := fun a ha =>
  ((h.mem_iff ∅ a isOrd_empty (subset_Lv _ ha)).1 ha).2

theorem isTrans : IsTrans (A ∪ omega) := fun a ha x hx => by
  rcases mem_union.1 ha with h1 | h1
  · exact h.mem_of_subset isOrd_empty (isTrans_Lv A ∅ _ (subset_Lv _ h1) _ hx)
      (h.trans _ (h.subset_of_mem ha _ hx))
  · exact mem_union.2 (.inr (mem_omega_subset h1 _ hx))

theorem isBase : IsBase A := by
  refine ⟨h.notMem, fun a ha x hx => (mem_union.1 (h.isTrans _ (mem_union.2 (.inl ha)) x hx)).imp id
    mem_Vs_omega_of_mem_omega, ?_⟩
  obtain ⟨c, hc, h1⟩ := exists_defBy_of_up.{u} (V := V) (n := 1)
    (P := fun _ c => c 1 = power (c 0) \ omega) (by prove_up)
  refine ⟨c, SetModel.sq ![v], hc, sq_mem_FinSeq fun i => by fin_cases i; exact h.self_mem,
    fun β hβ hZ => ?_⟩
  have := hZ.isZF
  let e := setEmb hZ.1
  let v' : setSub (Lv A β) := ⟨v, subset_Lv _ h.self_mem⟩
  have h2 := h1 _ hZ ![v'] (power v' \ omega) fun z => Iff.rfl
  rw [show ((power v' \ omega : setSub (Lv A β)) : V) = A from by
    refine (e.map_sdiff _ _).trans ?_
    rw [e.map_omega]
    refine ext fun z => ?_
    rw [mem_sdiff, e.mem_map]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h3⟩
      exact (h.mem_iff β _ hβ w.2).2 ⟨e.subset_iff.2 (mem_power.1 hw), h3⟩
    · intro hz
      obtain ⟨h3, h4⟩ := (h.mem_iff β z hβ (subset_Lv _ hz)).1 hz
      exact ⟨⟨⟨z, subset_Lv _ hz⟩, mem_power.2 (e.subset_iff.1 h3), rfl⟩, h4⟩] at h2
  convert h2 using 2
  exact funext fun i => by fin_cases i; rfl

omit h in
/-- The elements of `A ∪ ω` are fixed by the elementary correspondences between models `L_β(A)`
that are the identity on `A`. -/
theorem diag_mem (hC : Cor (Lv A β) (Lv A β') ρ) (hZ : IsZFs (Lv A β)) (hZ' : IsZFs (Lv A β'))
    (hAρ : idR A ⊆ ρ) (hx : x ∈ A ∪ omega) : opair x x ∈ corCl (Lv A β) (Lv A β') ρ := by
  rcases mem_union.1 hx with h1 | h1
  · exact hC.subset_corCl _ (hAρ _ (opair_mem_idR.2 ⟨h1, rfl⟩))
  · exact diag_mem_corCl hC hZ hZ' (mem_Vs_omega_of_mem_omega h1)

omit h in
theorem diag_mem_FinSeq (hC : Cor (Lv A β) (Lv A β') ρ) (hZ : IsZFs (Lv A β))
    (hZ' : IsZFs (Lv A β')) (hAρ : idR A ⊆ ρ) (hp : p ∈ FinSeq (A ∪ omega)) :
    opair p p ∈ corCl (Lv A β) (Lv A β') ρ := by
  obtain ⟨q, hq, h1, h2⟩ := exists_diag hp
  have h3 := fsq_snq_mem_corCl hC hZ hZ' (FinSeq_mono (fun w hw => by
    obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (idR_subset _ hw)
    obtain ⟨ha, rfl⟩ := opair_mem_idR.1 hw
    exact diag_mem hC hZ hZ' hAρ ha) _ hq)
  rwa [h1, h2] at h3

end IsPowBase

end Base

/-! ### One formula for the values of names -/

/-- One formula defines, in all models of ZF and for all partial orders, the conditions that force a
property of the generic filter and of the elements `w, y, e` of the model. -/
theorem exists_forces_params {Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop}
    (hΦ : UP fun B (c : Fin 4 → B) => Φ B (c 0) (c 1) (c 2) (c 3)) :
    ∃ F : ∀ B : ZModel.{u}, (Fin 6 → B) → Prop, UP F ∧ ∀ (W : Type u) [L.Structure W] [IsZF W]
      (ℙ : ForcingNotion W) (G : Generic ℙ) (w y e : W),
        Φ ⟨G.Ext⟩ G.gen (G.chkEmb w) (G.chkEmb y) (G.chkEmb e) ↔
          ∃ q, q ∈ G ∧ F ⟨W⟩ ![ℙ.P, ℙ.R, q, w, y, e] := by
  obtain ⟨φ, hφ⟩ := hΦ
  refine ⟨fun B c => Forces (c 0) (c 1) φ (c 2) ![genN (c 0), chk (c 3), chk (c 4), chk (c 5)],
    ?_, fun W _ _ ℙ G w y e => ?_⟩
  · refine (UP.forces φ (m := 6) (f := fun _ c => c 0) (g := fun _ c => c 1)
      (h := fun _ c => c 2) (v := ![fun _ c => genN (c 0), fun _ c => chk (c 3),
        fun _ c => chk (c 4), fun _ c => chk (c 5)]) (by prove_up) (by prove_up) (by prove_up)
        fun i => ?_).congr fun B c => iff_of_eq (congrArg (Forces (c 0) (c 1) φ (c 2)) ?_)
    · fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; prove_up)
    · ext i; fin_cases i <;> rfl
  · refine Iff.trans ?_ (G.realize_iff φ ![genN ℙ.P, chk w, chk y, chk e])
    refine Iff.trans (hφ ⟨G.Ext⟩ ![G.gen, G.chkEmb w, G.chkEmb y, G.chkEmb e]) (iff_of_eq
      (congrArg (φ.Realize Empty.elim) (funext fun i => ?_)))
    fin_cases i <;> rfl

/-- Two finite sequences with corresponding entries correspond. -/
theorem opair_mem_corCl_of_seqs {V : Type u} [L.Structure V] [IsZF V] {M M' ρ N e e' : V}
    (hC : Cor M M' ρ) (hZ : IsZFs M) (hZ' : IsZFs M') (hN : N ∈ (omega : V)) (he : IsFn e N)
    (he' : IsFn e' N) (h : ∀ k, k ∈ N → opair (app e k) (app e' k) ∈ corCl M M' ρ) :
    opair e e' ∈ corCl M M' ρ := by
  obtain ⟨q, hq⟩ : ∃ q, q = lam N fun k => opair (app e k) (app e' k) := ⟨_, rfl⟩
  have h1 : IsFn q N := hq ▸ isFn_lam _
  have h2 : ∀ k, k ∈ N → app q k = opair (app e k) (app e' k) := fun k hk => hq ▸ app_lam hk
  have h3 := fsq_snq_mem_corCl hC hZ hZ' (mem_FinSeq_of_isFunc hN (h1.isFunc fun k hk =>
    h2 k hk ▸ h k hk))
  have h4 : fsq q = e := (h1.dom_eq ▸ isFn_fsq q).ext he fun k hk => by
    rw [app_fsq_of_mem (h1.dom_eq.symm ▸ hk), h2 k hk, pfst_opair]
  have h5 : snq q = e' := (h1.dom_eq ▸ isFn_snq q).ext he' fun k hk => by
    rw [app_snq_of_mem (h1.dom_eq.symm ▸ hk), h2 k hk, psnd_opair]
  rwa [h4, h5] at h3

/-! ### Filters that are generic over the models `L_β(A)` -/

/-- The set `g` is a filter on the partial order `(P, R)`, with `P, R ∈ A ∪ ω`, and it meets all
dense subsets of `P` in `A ∪ ω`. -/
structure IsGenOver {V : Type u} [L.Structure V] [IsZF V] (A v P R g : V) : Prop where
  base : IsPowBase A v
  memP : P ∈ A ∪ omega
  memR : R ∈ A ∪ omega
  poset : IsPoset P R
  sub : ∀ q, q ∈ g → q ∈ P
  up : ∀ p q, p ∈ g → Le P R p q → q ∈ g
  dir : ∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D, D ∈ A ∪ omega → D ⊆ P → (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ g

namespace IsGenOver

variable {V : Type u} [L.Structure V] [IsZF V] {A v P R g β β' S I I' N e e' w y : V}
  (h : IsGenOver A v P R g)

theorem mem_Lv {x : V} (hZ : IsZFs (Lv A β)) (hx : x ∈ A ∪ omega) : x ∈ Lv A β :=
  (mem_union.1 hx).elim (IsPowBase.subset_Lv x) fun h => hZ.1 _ hZ.omega_mem _ h

include h

/-- The filter is generic over the models `L_β(A)` of ZF. -/
theorem exists_generic (hβ : IsOrd β) (hZ : IsZFs (Lv A β)) [IsZF (setSub (Lv A β))] :
    ∃ (ℙ : ForcingNotion (setSub (Lv A β))) (G : Generic ℙ), (ℙ.P : V) = P ∧ (ℙ.R : V) = R ∧
      IsImg (setEmb hZ.1) G g := by
  let e := setEmb hZ.1
  let P' : setSub (Lv A β) := ⟨P, mem_Lv hZ h.memP⟩
  let R' : setSub (Lv A β) := ⟨R, mem_Lv hZ h.memR⟩
  have hle : ∀ {q p : setSub (Lv A β)}, Le P' R' q p ↔ Le P R (q : V) p := fun {q p} =>
    (e.le_iff (P := P') (R := R') (q := q) (p := p)).symm
  have hPL : ∀ {q : V}, q ∈ P → q ∈ Lv A β := fun hq => hZ.1 _ P'.2 _ hq
  have hpo : IsPoset P' R' := by
    obtain ⟨⟨p, hp⟩, h2, h3⟩ := h.poset
    exact ⟨⟨⟨p, hPL hp⟩, SetModel.coe_mem_coe.1 hp⟩, fun p hp => hle.2 (h2 p (coe_mem_coe.2 hp)),
      fun p q r h4 h5 => hle.2 (h3 p q r (hle.1 h4) (hle.1 h5))⟩
  let ℙ : ForcingNotion (setSub (Lv A β)) := ⟨P', R', hpo⟩
  let G : Generic ℙ :=
    { carrier := {q | (q : V) ∈ g}
      mem_P := fun {p} hp => coe_mem_coe.1 (h.sub p hp)
      up := fun {p q} hp hpq => h.up p q hp (hle.1 hpq)
      dir := fun {p q} hp hq => by
        obtain ⟨r, hr, h1, h2⟩ := h.dir p q hp hq
        exact ⟨⟨r, hPL (h.sub r hr)⟩, hr, hle.2 h1, hle.2 h2⟩
      meets := fun D hD => by
        have h1 : ((D ∩ P' : setSub (Lv A β)) : V) = (D : V) ∩ P := e.map_inter D P'
        obtain ⟨d, hd, hdg⟩ := h.meets ((D : V) ∩ P) (h.base.mem_of_subset hβ
          (h1 ▸ (D ∩ P' : setSub (Lv A β)).2) fun z hz =>
            h.base.subset_of_mem h.memP _ (mem_inter.1 hz).2) (fun z hz => (mem_inter.1 hz).2)
          fun p hp => by
            obtain ⟨d, hd, h2⟩ := hD ⟨p, hPL hp⟩ (coe_mem_coe.1 hp)
            exact ⟨d, mem_inter.2 ⟨coe_mem_coe.2 hd, (hle.1 h2).1⟩, hle.1 h2⟩
        obtain ⟨hd, hdP⟩ := mem_inter.1 hd
        exact ⟨⟨d, hPL hdP⟩, coe_mem_coe.1 hd, hdg⟩ }
  exact ⟨ℙ, G, rfl, rfl, fun u => ⟨fun hu => ⟨⟨u, hPL (h.sub u hu)⟩, hu, rfl⟩,
    fun ⟨q, hq, h1⟩ => h1 ▸ hq⟩⟩

/-- **The forcing theorem in the models `L_β(A)`.** An absolute property of `g` and of elements of
the model is forced by a condition in `g`. -/
theorem iff_exists_forces {Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop} (hΦ : AbsProp Φ)
    {F : ∀ B : ZModel.{u}, (Fin 6 → B) → Prop} (hF : ∀ (W : Type u) [L.Structure W] [IsZF W]
      (ℙ : ForcingNotion W) (G : Generic ℙ) (w y e : W),
        Φ ⟨G.Ext⟩ G.gen (G.chkEmb w) (G.chkEmb y) (G.chkEmb e) ↔
          ∃ q, q ∈ G ∧ F ⟨W⟩ ![ℙ.P, ℙ.R, q, w, y, e])
    (hβ : IsOrd β) (hZ : IsZFs (Lv A β)) [IsZF (setSub (Lv A β))] (w y e : setSub (Lv A β)) :
    Φ ⟨V⟩ g w y e ↔ ∃ q : setSub (Lv A β), (q : V) ∈ g ∧
      F ⟨setSub (Lv A β)⟩ ![⟨P, mem_Lv hZ h.memP⟩, ⟨R, mem_Lv hZ h.memR⟩, q, w, y, e] := by
  obtain ⟨ℙ, G, rfl, rfl, h1⟩ := h.exists_generic hβ hZ
  have h2 := (hF _ ℙ G w y e).symm.trans (hΦ.iff h1.emb _ _ _ _).symm
  rw [h1.emb_gen, h1.emb_chk, h1.emb_chk, h1.emb_chk] at h2
  exact h2.symm.trans (exists_congr fun q => and_congr_left' (h1.mem_iff (q := q)).symm)

/-- **Indiscernibility in the extension.** An absolute property of `g`, of elements `w` and
`⟨c, p⟩` that are given by elements of `A ∪ ω`, and of an increasing sequence of indiscernibles does
not depend on the sequence, for all models `Γ(S, α)` of a theory `S`. -/
theorem iff_of_isIncr {Φ : ∀ B : ZModel.{u}, B → B → B → B → Prop} (hΦ : AbsProp Φ)
    (hE : IsEM A S β I) (hE' : IsEM A S β' I') (hw : w ∈ A ∪ omega) {c p : V}
    (hc : c ∈ Vs (omega : V)) (hp : p ∈ FinSeq (A ∪ omega)) (hN : N ∈ (omega : V))
    (he : IsIncr e N I) (he' : IsIncr e' N I') :
    Φ ⟨V⟩ g w (opair c p) e ↔ Φ ⟨V⟩ g w (opair c p) e' := by
  have hZ := hE.isZF
  have hZ' := hE'.isZF
  have := hZ.isZF
  have := hZ'.isZF
  obtain ⟨F, hF, hF'⟩ := exists_forces_params hΦ.up
  have hC := hE.cor hE' h.base.notMem (seqPairs_subset he he')
    (presMem_seqPairs (isOrd_of_mem_omega hN) he he')
  have hAρ : idR A ⊆ idR A ∪ seqPairs N e e' := fun z hz => mem_union.2 (.inl hz)
  -- the corresponding elements
  have h1 : ∀ x, x ∈ A ∪ omega →
      opair x x ∈ corCl (Lv A β) (Lv A β') (idR A ∪ seqPairs N e e') := fun x hx =>
    IsPowBase.diag_mem hC hZ hZ' hAρ hx
  have h2 := IsPowBase.diag_mem_FinSeq hC hZ hZ' hAρ hp
  have h3 := diag_mem_corCl hC hZ hZ' hc
  have h4 : opair (opair c p) (opair c p) ∈
      corCl (Lv A β) (Lv A β') (idR A ∪ seqPairs N e e') := by
    have h5 := opair_mem_corCl_of_up hC hZ hZ' (P := fun _ v => v 2 = opair (v 0) (v 1))
      (by prove_up) (v := ![⟨c, hC.corCl.fst_mem h3⟩, ⟨p, hC.corCl.fst_mem h2⟩])
      (v' := ![⟨c, hC.corCl.snd_mem h3⟩, ⟨p, hC.corCl.snd_mem h2⟩])
      (fun i => by fin_cases i <;> [exact h3; exact h2]) (x := opair _ _) (x' := opair _ _)
      (fun z => Iff.rfl) fun z => Iff.rfl
    rwa [show ((opair ⟨c, hC.corCl.fst_mem h3⟩ ⟨p, hC.corCl.fst_mem h2⟩ : setSub (Lv A β)) : V) =
      opair c p from (setEmb hZ.1).map_opair _ _, show ((opair ⟨c, hC.corCl.snd_mem h3⟩
        ⟨p, hC.corCl.snd_mem h2⟩ : setSub (Lv A β')) : V) = opair c p from
          (setEmb hZ'.1).map_opair _ _] at h5
  have h5 := opair_mem_corCl_of_seqs hC hZ hZ' hN he.1.isFn he'.1.isFn fun k hk =>
    hC.subset_corCl _ (mem_union.2 (.inr (opair_mem_seqPairs hk)))
  rw [h.iff_exists_forces hΦ hF' hE.isOrd hZ ⟨w, hC.corCl.fst_mem (h1 w hw)⟩
      ⟨opair c p, hC.corCl.fst_mem h4⟩ ⟨e, hC.corCl.fst_mem h5⟩,
    h.iff_exists_forces hΦ hF' hE'.isOrd hZ' ⟨w, hC.corCl.snd_mem (h1 w hw)⟩
      ⟨opair c p, hC.corCl.snd_mem h4⟩ ⟨e', hC.corCl.snd_mem h5⟩]
  have h6 : ∀ q, q ∈ g → opair q q ∈ corCl (Lv A β) (Lv A β') (idR A ∪ seqPairs N e e') :=
    fun q hq => h1 q (h.base.isTrans _ h.memP _ (h.sub q hq))
  have h7 : ∀ q (hq : q ∈ g), F ⟨setSub (Lv A β)⟩ ![⟨P, mem_Lv hZ h.memP⟩, ⟨R, mem_Lv hZ h.memR⟩,
      ⟨q, hC.corCl.fst_mem (h6 q hq)⟩, ⟨w, hC.corCl.fst_mem (h1 w hw)⟩,
      ⟨opair c p, hC.corCl.fst_mem h4⟩, ⟨e, hC.corCl.fst_mem h5⟩] ↔
    F ⟨setSub (Lv A β')⟩ ![⟨P, mem_Lv hZ' h.memP⟩, ⟨R, mem_Lv hZ' h.memR⟩,
      ⟨q, hC.corCl.snd_mem (h6 q hq)⟩, ⟨w, hC.corCl.snd_mem (h1 w hw)⟩,
      ⟨opair c p, hC.corCl.snd_mem h4⟩, ⟨e', hC.corCl.snd_mem h5⟩] := fun q hq =>
    hC.corCl.up_iff hF fun i => by
      fin_cases i
      exacts [h1 P h.memP, h1 R h.memR, h6 q hq, h1 w hw, h4, h5]
  exact ⟨fun ⟨q, hq, h8⟩ => ⟨_, hq, (h7 q hq).1 h8⟩, fun ⟨q, hq, h8⟩ => ⟨_, hq, (h7 q hq).2 h8⟩⟩

end IsGenOver

end Larson2012
