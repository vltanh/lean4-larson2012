module

public import Larson2012.ForcingApplications.BooleanAlgebras
public import Larson2012.Basic.Forcing.MaximalPrinciple
public import SetModel.Forcing.Quotient
public import SetModel.SetTheory.UniformTerms

/-!
# The quotient of a Boolean algebra by a generic filter

Let `B` be a complete Boolean algebra and `σ` a `B`-name for a `V`-generic filter on the partial
order `ℙ`. For a generic filter `g` on `ℙ`, the relation `E ∧ π(p) ≤ F` for some `p ∈ g`, where
`π(p) = [[p̌ ∈ σ]]`, is a preorder on `B`. The algebra `τ_g` of its classes is a complete Boolean
algebra in `V[g]` (`exists_quo`), and it has names (`exists_quo_names`). The iteration `ℙ ∗ τ` has a
dense embedding in `B` (`isDenseEmb_iter`). Together these are the general form of Remark 4.1 of the
paper, for a partial order in place of the complete Boolean algebra `C` (`exists_quo_iter`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

/-! ### The quotient of a preorder -/

section Preorder

variable {U : Type u} [L.Structure U]

/-- The definition of a complete Boolean algebra, for models of ZF. -/
def CBAx [IsZF U] (B R : U) : Prop :=
  IsPoset B R ∧ (∀ a b, Le B R a b → Le B R b a → a = b) ∧
  (∀ S, S ⊆ B → ∃ s, s ∈ B ∧ (∀ x, x ∈ S → Le B R x s) ∧
    ∀ u, u ∈ B → (∀ x, x ∈ S → Le B R x u) → Le B R s u) ∧
  (∀ b, b ∈ B → ∃ b', b' ∈ B ∧ ∀ a, a ∈ B →
    (Le B R a b' ↔ ∀ x, Le B R x a → Le B R x b → ∀ y, y ∈ B → Le B R x y) ∧
    (Le B R a b ↔ ∀ x, Le B R x a → Le B R x b' → ∀ y, y ∈ B → Le B R x y)) ∧
  ∃ a b, a ∈ B ∧ b ∈ B ∧ a ≠ b

theorem isCBA_iff [IsZFC U] {B R : U} : IsCBA B R ↔ CBAx B R :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- `(A, Q)` is the complete Boolean algebra of the classes of the elements of `B` for the preorder
`E ≤ F` given by `((E, F), p) ∈ S` for some `p ∈ G`, and `k` maps each element of `B` to its class.
-/
def IsQuo [IsZF U] (B S G A Q k : U) : Prop :=
  CBAx A Q ∧ IsFn k B ∧ (∀ u, u ∈ A ↔ ∃ E, E ∈ B ∧ u = app k E) ∧
    ∀ E F, E ∈ B → F ∈ B →
      (Le A Q (app k E) (app k F) ↔ ∃ p, p ∈ G ∧ opair (opair E F) p ∈ S)

/-- **The quotient of a preorder** that has the properties of a complete Boolean algebra up to
equivalence. -/
theorem exists_quotient_cba [IsZFC U] {B S : U} (hr : ∀ E, E ∈ B → opair E E ∈ S)
    (ht : ∀ E F G, E ∈ B → F ∈ B → G ∈ B → opair E F ∈ S → opair F G ∈ S → opair E G ∈ S)
    (hs : ∀ X, X ⊆ B → ∃ s, s ∈ B ∧ (∀ E, E ∈ X → opair E s ∈ S) ∧
      ∀ F, F ∈ B → (∀ E, E ∈ X → opair E F ∈ S) → opair s F ∈ S)
    (hc : ∀ E, E ∈ B → ∃ E', E' ∈ B ∧ ∀ X, X ∈ B →
      (opair X E' ∈ S ↔ ∀ Y, Y ∈ B → opair Y X ∈ S → opair Y E ∈ S → ∀ Z, Z ∈ B → opair Y Z ∈ S) ∧
      (opair X E ∈ S ↔ ∀ Y, Y ∈ B → opair Y X ∈ S → opair Y E' ∈ S → ∀ Z, Z ∈ B → opair Y Z ∈ S))
    (hn : ∃ E F, E ∈ B ∧ F ∈ B ∧ opair E F ∉ S) :
    ∃ A Q k, IsCBA A Q ∧ IsFn k B ∧ (∀ u, u ∈ A ↔ ∃ E, E ∈ B ∧ u = app k E) ∧
      ∀ E F, E ∈ B → F ∈ B → (Le A Q (app k E) (app k F) ↔ opair E F ∈ S) := by
  let cls : U → U := fun E => sep B fun F => opair E F ∈ S ∧ opair F E ∈ S
  have hcls : ∀ {E F}, F ∈ cls E ↔ F ∈ B ∧ opair E F ∈ S ∧ opair F E ∈ S := fun {E F} => mem_sep
  have hd : DT fun c : Fin 1 → U => cls (c 0) := by simp only [cls]; prove_def
  have hd' : ∀ {n : ℕ} {f : (Fin n → U) → U}, DT f → DT fun c => cls (f c) := fun hf =>
    hd.subst fun _ => hf
  have heq : ∀ {E F}, E ∈ B → F ∈ B → cls E = cls F → opair E F ∈ S := fun {E F} hE hF h =>
    (hcls.1 (h ▸ hcls.2 ⟨hF, hr F hF, hr F hF⟩ : F ∈ cls E)).2.1
  let k := lam B cls
  have hk : ∀ {E}, E ∈ B → app k E = cls E := fun hE => app_lam hE
  let A := repl B cls
  have hA : ∀ u, u ∈ A ↔ ∃ E, E ∈ B ∧ u = app k E := fun u => (mem_repl hd).trans
    ⟨fun ⟨E, hE, h⟩ => ⟨E, hE, by rw [h, hk hE]⟩, fun ⟨E, hE, h⟩ => ⟨E, hE, by rw [h, hk hE]⟩⟩
  let Q := sep (prod A A) fun w => ∃ E F, E ∈ B ∧ F ∈ B ∧ w = opair (cls E) (cls F) ∧ opair E F ∈ S
  have hAk : ∀ {E}, E ∈ B → app k E ∈ A := fun hE => (hA _).2 ⟨_, hE, rfl⟩
  have hQ : ∀ E F, E ∈ B → F ∈ B → (Le A Q (app k E) (app k F) ↔ opair E F ∈ S) := by
    intro E F hE hF
    refine ⟨fun h => ?_, fun h => ⟨hAk hE, hAk hF, (mem_sep (by prove_def)).2
      ⟨opair_mem_prod.2 ⟨hAk hE, hAk hF⟩, E, F, hE, hF, by rw [hk hE, hk hF], h⟩⟩⟩
    obtain ⟨-, E', F', hE', hF', h1, h2⟩ := (mem_sep (by prove_def)).1 h.2.2
    rw [opair_inj, hk hE, hk hF] at h1
    exact ht _ _ _ hE hE' hF (heq hE hE' h1.1)
      (ht _ _ _ hE' hF' hF h2 (heq hF' hF h1.2.symm))
  refine ⟨A, Q, k, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, isFn_lam B hd, hA, hQ⟩
  · obtain ⟨E, -, hE, -⟩ := hn
    exact ⟨_, hAk hE⟩
  · intro u hu
    obtain ⟨E, hE, rfl⟩ := (hA u).1 hu
    exact (hQ E E hE hE).2 (hr E hE)
  · intro u v w h1 h2
    obtain ⟨E, hE, rfl⟩ := (hA u).1 h1.1
    obtain ⟨F, hF, rfl⟩ := (hA v).1 h1.2.1
    obtain ⟨G, hG, rfl⟩ := (hA w).1 h2.2.1
    exact (hQ E G hE hG).2 (ht E F G hE hF hG ((hQ E F hE hF).1 h1) ((hQ F G hF hG).1 h2))
  · intro u v h1 h2
    obtain ⟨E, hE, rfl⟩ := (hA u).1 h1.1
    obtain ⟨F, hF, rfl⟩ := (hA v).1 h1.2.1
    have h3 := (hQ E F hE hF).1 h1
    have h4 := (hQ F E hF hE).1 h2
    rw [hk hE, hk hF]
    exact SetModel.ext fun G => hcls.trans (Iff.trans (and_congr_right fun hG =>
      ⟨fun h => ⟨ht _ _ _ hF hE hG h4 h.1, ht _ _ _ hG hE hF h.2 h3⟩,
        fun h => ⟨ht _ _ _ hE hF hG h3 h.1, ht _ _ _ hG hF hE h.2 h4⟩⟩) hcls.symm)
  · intro X hX
    obtain ⟨s, hs, h1, h2⟩ := hs (sep B fun E => app k E ∈ X) fun E hE => ((mem_sep).1 hE).1
    refine ⟨app k s, hAk hs, fun x hx => ?_, fun u hu h3 => ?_⟩
    · obtain ⟨E, hE, rfl⟩ := (hA x).1 (hX x hx)
      exact (hQ E s hE hs).2 (h1 E ((mem_sep).2 ⟨hE, hx⟩))
    · obtain ⟨F, hF, rfl⟩ := (hA u).1 hu
      refine (hQ s F hs hF).2 (h2 F hF fun E hE => ?_)
      obtain ⟨hE, h4⟩ := (mem_sep).1 hE
      exact (hQ E F hE hF).1 (h3 _ h4)
  · intro u hu
    obtain ⟨E, hE, rfl⟩ := (hA u).1 hu
    obtain ⟨E', hE', h1⟩ := hc E hE
    have h2 : ∀ {X E}, X ∈ B → E ∈ B → (DisjIn A Q (app k X) (app k E) ↔ ∀ Y, Y ∈ B →
        opair Y X ∈ S → opair Y E ∈ S → ∀ Z, Z ∈ B → opair Y Z ∈ S) := fun {X E} hX hE => by
      constructor
      · exact fun h Y hY h3 h4 Z hZ => (hQ Y Z hY hZ).1
          (h _ ((hQ Y X hY hX).2 h3) ((hQ Y E hY hE).2 h4) _ (hAk hZ))
      · intro h x h3 h4 z hz
        obtain ⟨Y, hY, rfl⟩ := (hA x).1 h3.1
        obtain ⟨Z, hZ, rfl⟩ := (hA z).1 hz
        exact (hQ Y Z hY hZ).2 (h Y hY ((hQ Y X hY hX).1 h3) ((hQ Y E hY hE).1 h4) Z hZ)
    refine ⟨app k E', hAk hE', fun a ha => ?_⟩
    obtain ⟨X, hX, rfl⟩ := (hA a).1 ha
    rw [hQ X E' hX hE', hQ X E hX hE, h2 hX hE, h2 hX hE']
    exact h1 X hX
  · obtain ⟨E, F, hE, hF, h⟩ := hn
    refine ⟨_, _, hAk hE, hAk hF, fun h1 => h ?_⟩
    rw [hk hE, hk hF] at h1
    exact heq hE hF h1

end Preorder

/-! ### The quotient in the generic extension -/

section Quotient

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {n : ℕ}

/-- `σ` is a `ℚ`-name for a `V`-generic filter on `ℙ`. -/
def NamesGen (ℚ ℙ : ForcingNotion V) (σ : V) : Prop :=
  ∀ H : Generic ℚ, ∃ g : Generic ℙ, ∀ x, x ∈ H.val σ ↔ ∃ p, p ∈ g ∧ x = H.chkEmb p

/-- The generic filter `σ_H`. -/
noncomputable def NamesGen.gen {ℚ ℙ : ForcingNotion V} {σ : V} (hσ : NamesGen ℚ ℙ σ)
    (H : Generic ℚ) : Generic ℙ := (hσ H).choose

omit [Countable V] in
theorem NamesGen.mem_gen {ℚ ℙ : ForcingNotion V} {σ : V} (hσ : NamesGen ℚ ℙ σ) {H : Generic ℚ}
    {p : V} : p ∈ hσ.gen H ↔ H.chkEmb p ∈ H.val σ := by
  refine Iff.trans ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, hq, h⟩ => ?_⟩ ((hσ H).choose_spec _).symm
  rwa [H.chkEmb.eq_iff.1 h]

variable {B R σ E F p q s t : V} (hB : IsCBA B R) {ℙ : ForcingNotion V}

/-- `E ∧ π(p) ≤ F` in `B`, where `π(p) = [[p̌ ∈ σ]]`. -/
def QuoRel (σ E F p : V) : Prop :=
  ∀ H : Generic (cbaF B R hB), E ∈ H → H.chkEmb p ∈ H.val σ → F ∈ H

@[defn] protected theorem DP.quoRel {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => QuoRel hB σ (f c) (g c) (h c) := by
  have hU : UP.{u} fun _ (c : Fin 4 → _) => c 0 ∈ c 1 → c 2 ∈ c 3 := by prove_up
  have h1 : DP fun c => f c ∈ cbaP B R ∧ ∀ H : Generic (cbaF B R hB), f c ∈ H →
      H.val (chk (h c)) ∈ H.val σ → H.val (chk (g c)) ∈ H.val (genN (cbaP B R)) :=
    (hU.forced (cbaF B R hB)).subst (t := ![f, fun c => chk (h c), fun _ => σ, fun c => chk (g c),
      fun _ => genN (cbaP B R)]) fun i => by
        fin_cases i
        exacts [hf, DT.chk hh, .const _, DT.chk hg, .const _]
  refine ((DP.mem hf (.const (cbaP B R))).imp h1).congr fun c => ⟨fun h2 h3 => ⟨h3, fun H h4 h5 =>
    H.chk_mem_gen.2 (h2 H h4 h5)⟩, fun h2 H h3 h4 =>
      H.chk_mem_gen.1 ((h2 (H.mem_P h3)).2 H h3 h4)⟩

/-- The set of the triples `((E, F), p)` with `E ∧ π(p) ≤ F`. -/
noncomputable def quoS (σ P : V) : V :=
  sep (prod (prod B B) P) fun z => QuoRel hB σ (pfst (pfst z)) (psnd (pfst z)) (psnd z)

theorem mem_quoS {P : V} : opair (opair E F) p ∈ quoS hB σ P ↔
    ((E ∈ B ∧ F ∈ B) ∧ p ∈ P) ∧ QuoRel hB σ E F p := by
  rw [quoS, mem_sep, opair_mem_prod, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]

/-- The preorder of the quotient: `E ∧ π(p) ≤ F` for some `p ∈ g`. -/
def QLe (σ : V) (g : Generic ℙ) (E F : V) : Prop := ∃ p, p ∈ g ∧ QuoRel hB σ E F p

/-- `(A, Q)` is the quotient algebra in `V[g]`, and `k` is the class map. -/
def IsQuoAt (σ : V) (g : Generic ℙ) (A Q k : g.Ext) : Prop :=
  IsCBA A Q ∧ IsFn k (g.chkEmb B) ∧ (∀ u, u ∈ A ↔ ∃ E, E ∈ B ∧ u = app k (g.chkEmb E)) ∧
    ∀ E F, E ∈ B → F ∈ B →
      (Le A Q (app k (g.chkEmb E)) (app k (g.chkEmb F)) ↔ QLe hB σ g E F)

variable {hB}

theorem quoS_iff {g : Generic ℙ} (hE : E ∈ B) (hF : F ∈ B) :
    (∃ p, p ∈ g.gen ∧ opair (opair (g.chkEmb E) (g.chkEmb F)) p ∈ g.chkEmb (quoS hB σ ℙ.P)) ↔
      QLe hB σ g E F := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨p, hp, rfl⟩ := g.mem_gen.1 hx
    change opair _ (g.chkEmb p) ∈ _ at h
    rw [← EndEmb.map_opair, ← EndEmb.map_opair, EndEmb.mem_iff, mem_quoS] at h
    exact ⟨p, hp, h.2⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨g.chkEmb p, g.chk_mem_gen.2 hp, ?_⟩
    rw [← EndEmb.map_opair, ← EndEmb.map_opair, EndEmb.mem_iff, mem_quoS]
    exact ⟨⟨⟨hE, hF⟩, g.mem_P hp⟩, h⟩

theorem isQuo_iff {g : Generic ℙ} {A Q k : g.Ext} :
    IsQuo (g.chkEmb B) (g.chkEmb (quoS hB σ ℙ.P)) g.gen A Q k ↔ IsQuoAt hB σ g A Q k := by
  unfold IsQuo IsQuoAt
  rw [isCBA_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun u => iff_congr Iff.rfl ?_
    exact g.chkEmb.exists_mem (P := fun x => u = app k x)
  · constructor
    · exact fun h E F hE hF => (h _ _ (g.chkEmb.mem_iff.2 hE) (g.chkEmb.mem_iff.2 hF)).trans
        (quoS_iff hE hF)
    · intro h x y hx hy
      obtain ⟨E, hE, rfl⟩ := g.chkEmb.mem_map.1 hx
      obtain ⟨F, hF, rfl⟩ := g.chkEmb.mem_map.1 hy
      exact (h E F hE hF).trans (quoS_iff hE hF).symm

variable (hσ : NamesGen (cbaF B R hB) ℙ σ)

include hσ

omit [Countable V] in
theorem QuoRel.mono (h : QuoRel hB σ E F p) (hq : Le ℙ.P ℙ.R q p) : QuoRel hB σ E F q :=
  fun H hE hH => h H hE (hσ.mem_gen.1 ((hσ.gen H).up (hσ.mem_gen.2 hH) hq))

omit [Countable V] in
/-- The generic filter `H` respects the preorder of the quotient by `σ_H`. -/
theorem QLe.mem {H : Generic (cbaF B R hB)} (h : QLe hB σ (hσ.gen H) E F) (hE : E ∈ H) : F ∈ H :=
  let ⟨_, hp, h1⟩ := h; h1 H hE (hσ.mem_gen.1 hp)

omit [Countable V] in
theorem QLe.trans {g : Generic ℙ} {D : V} (h1 : QLe hB σ g D E) (h2 : QLe hB σ g E F) :
    QLe hB σ g D F := by
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  obtain ⟨r, hr, h3, h4⟩ := g.dir hp hq
  exact ⟨r, hr, fun H h5 h6 => h2.mono hσ h4 H (h1.mono hσ h3 H h5 h6) h6⟩

/-- **The quotient is a complete Boolean algebra in `V[g]`.** The least upper bound of the set with
the name `X` is the class of the least upper bound of the `F ∧ π(p)`, for the `F` and `p` such that
`p` forces `F` to be in `X`. -/
theorem exists_quo (hπ : ∀ p, p ∈ ℙ.P → ∃ H : Generic (cbaF B R hB), H.chkEmb p ∈ H.val σ)
    (g : Generic ℙ) : ∃ A Q k, IsQuoAt hB σ g A Q k := by
  let S : g.Ext := sep (prod (g.chkEmb B) (g.chkEmb B)) fun w =>
    ∃ p, p ∈ g.gen ∧ opair w p ∈ g.chkEmb (quoS hB σ ℙ.P)
  have hS : ∀ {E F}, E ∈ B → F ∈ B → (opair (g.chkEmb E) (g.chkEmb F) ∈ S ↔ QLe hB σ g E F) :=
    fun {E F} hE hF => by
      rw [mem_sep, opair_mem_prod, quoS_iff hE hF, EndEmb.mem_iff, EndEmb.mem_iff]
      exact ⟨fun h => h.2, fun h => ⟨⟨hE, hF⟩, h⟩⟩
  obtain ⟨p₀, hp₀⟩ := g.exists_mem
  have hle : ∀ {E F}, (∀ H : Generic (cbaF B R hB), E ∈ H → F ∈ H) → QLe hB σ g E F :=
    fun h => ⟨p₀, hp₀, fun H hE _ => h H hE⟩
  refine Exists.elim (exists_quotient_cba (B := g.chkEmb B) (S := S) ?_ ?_ ?_ ?_ ?_)
    fun A ⟨Q, k, h1, h2, h3, h4⟩ => ⟨A, Q, k, h1, h2, fun u => (h3 u).trans
      (g.chkEmb.exists_mem (P := fun x => u = app k x)), fun E F hE hF =>
        (h4 _ _ (g.chkEmb.mem_iff.2 hE) (g.chkEmb.mem_iff.2 hF)).trans (hS hE hF)⟩
  · refine g.chkEmb.forall_mem.2 fun E hE => (hS hE hE).2 (hle fun _ h => h)
  · intro x y z hx hy hz
    obtain ⟨D, hD, rfl⟩ := g.chkEmb.mem_map.1 hx
    obtain ⟨E, hE, rfl⟩ := g.chkEmb.mem_map.1 hy
    obtain ⟨F, hF, rfl⟩ := g.chkEmb.mem_map.1 hz
    rw [hS hD hE, hS hE hF, hS hD hF]
    exact fun h1 h2 => h1.trans hσ h2
  · intro X hX
    obtain ⟨X, rfl⟩ := g.val_surjective X
    -- `D` forces `F` and `p` to be in the filters, and `p` forces `F` to be in `X`
    let T : V := sep (cbaP B R) fun D => ∃ F, F ∈ B ∧ ∃ p, Iteration.FP ℙ X p (chk F) ∧
      Le B R D F ∧ QuotientForcing.In (cbaF B R hB) σ D p
    have hT : ∀ D, D ∈ T ↔ D ∈ cbaP B R ∧ ∃ F, F ∈ B ∧ ∃ p, Iteration.FP ℙ X p (chk F) ∧
        Le B R D F ∧ QuotientForcing.In (cbaF B R hB) σ D p := fun D => mem_sep
    have hTB : T ⊆ B := fun D hD => (mem_cbaP.1 ((hT D).1 hD).1).1
    have hs : ∀ H : Generic (cbaF B R hB), lubOf B R T ∈ H ↔
        ∃ F, F ∈ H ∧ (hσ.gen H).chkEmb F ∈ (hσ.gen H).val X := fun H => by
      rw [hB.gen_lub hTB]
      constructor
      · rintro ⟨D, hD, hDH⟩
        obtain ⟨-, F, -, p, h1, h2, h3⟩ := (hT D).1 hD
        exact ⟨F, hB.gen_up hDH h2, h1.2 _ (hσ.mem_gen.2 (h3.2 H hDH))⟩
      · rintro ⟨F, hF, h1⟩
        have hU : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
        obtain ⟨p, hp, h2⟩ := hU.exists_forced (hσ.gen H) ![chk F, X] h1
        obtain ⟨D, hD, h3⟩ := QuotientForcing.exists_in H (hσ.mem_gen.1 hp)
        obtain ⟨D', hD', h4, h5⟩ := H.dir hF hD
        exact ⟨D', (hT D').2 ⟨H.mem_P hD', F, hB.gen_mem' hF, p, ⟨(hσ.gen H).mem_P hp, h2⟩,
          (le_cbaR.1 h4).2.2, h3.mono h5⟩, hD'⟩
    refine ⟨g.chkEmb (lubOf B R T), g.chkEmb.mem_iff.2 (hB.lub_mem hTB), fun x hx => ?_,
      fun y hy h1 => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := g.chkEmb.mem_map.1 (hX x hx)
      rw [hS hF (hB.lub_mem hTB)]
      have hU : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
      obtain ⟨p, hp, h2⟩ := hU.exists_forced g ![chk F, X] hx
      exact ⟨p, hp, fun H h3 h4 => (hs H).2 ⟨F, h3, h2 _ (hσ.mem_gen.2 h4)⟩⟩
    · obtain ⟨F, hF, rfl⟩ := g.chkEmb.mem_map.1 hy
      rw [hS (hB.lub_mem hTB) hF]
      have hU : UP.{u} fun _ (c : Fin 5 → _) => ∀ x, x ∈ c 0 → x ∈ c 1 →
        ∃ p, p ∈ c 2 ∧ opair (opair x (c 3)) p ∈ c 4 := by prove_up
      obtain ⟨p, hp, h2⟩ := hU.exists_forced g ![X, chk B, genN ℙ.P, chk F, chk (quoS hB σ ℙ.P)]
        fun x hx _ => ((mem_sep).1 (h1 x hx)).2
      refine ⟨p, hp, fun H h3 h4 => ?_⟩
      obtain ⟨E, hE, h5⟩ := (hs H).1 h3
      have hEB := hB.gen_mem' hE
      exact QLe.mem hσ ((quoS_iff hEB hF).1
        (h2 _ (hσ.mem_gen.2 h4) _ h5 (EndEmb.mem_iff _ |>.2 hEB))) hE
  · refine g.chkEmb.forall_mem.2 fun E hE => ⟨g.chkEmb (bcompl B R E),
      g.chkEmb.mem_iff.2 hB.bcompl_mem, g.chkEmb.forall_mem.2 fun X hX => ?_⟩
    -- `X ∧ E` is `0` in the quotient if and only if `X ≤ E'`
    have key : ∀ {E E'}, E ∈ B → E' ∈ B → (∀ H : Generic (cbaF B R hB), E' ∈ H ↔ E ∉ H) →
        (opair (g.chkEmb X) (g.chkEmb E') ∈ S ↔ ∀ Y, Y ∈ g.chkEmb B → opair Y (g.chkEmb X) ∈ S →
          opair Y (g.chkEmb E) ∈ S → ∀ Z, Z ∈ g.chkEmb B → opair Y Z ∈ S) := by
      intro E E' hE hE' h1
      rw [hS hX hE']
      constructor
      · intro h2 y hy h3 h4 z hz
        obtain ⟨Y, hY, rfl⟩ := g.chkEmb.mem_map.1 hy
        obtain ⟨Z, hZ, rfl⟩ := g.chkEmb.mem_map.1 hz
        rw [hS hY hZ]
        obtain ⟨p, hp, h5⟩ := ((hS hY hX).1 h3).trans hσ h2
        obtain ⟨q, hq, h6⟩ := (hS hY hE).1 h4
        obtain ⟨r, hr, h7, h8⟩ := g.dir hp hq
        exact ⟨r, hr, fun H h9 h10 =>
          ((h1 H).1 (h5.mono hσ h7 H h9 h10) (h6.mono hσ h8 H h9 h10)).elim⟩
      · intro h2
        have hY : bmeet B R X E ∈ B := hB.bmeet_mem
        obtain ⟨p, hp, h3⟩ := (hS hY hB.bcompl_mem).1 (h2 _ (g.chkEmb.mem_iff.2 hY)
          ((hS hY hX).2 (hle fun H h => (hB.gen_bmeet.1 h).1))
          ((hS hY hE).2 (hle fun H h => (hB.gen_bmeet.1 h).2)) _
            (g.chkEmb.mem_iff.2 (hB.bcompl_mem (b := bmeet B R X E))))
        refine ⟨p, hp, fun H h4 h5 => (h1 H).2 fun h6 => ?_⟩
        have h7 := hB.gen_bmeet.2 ⟨h4, h6⟩
        exact hB.gen_bcompl.1 (h3 H h7 h5) h7
    exact ⟨key hE hB.bcompl_mem fun H => hB.gen_bcompl, key hB.bcompl_mem hE fun H => by
      rw [hB.gen_bcompl, not_not]⟩
  · obtain ⟨b, hb⟩ := hB.poset.1
    have h1 : ∀ H : Generic (cbaF B R hB), bcompl B R (bmeet B R b (bcompl B R b)) ∈ H := fun H =>
      hB.gen_bcompl.2 fun h => let ⟨h2, h3⟩ := hB.gen_bmeet.1 h; hB.gen_bcompl.1 h3 h2
    refine ⟨_, _, g.chkEmb.mem_iff.2 (hB.bcompl_mem (b := bmeet B R b (bcompl B R b))),
      g.chkEmb.mem_iff.2 (hB.bmeet_mem (a := b) (b := bcompl B R b)), fun h2 => ?_⟩
    obtain ⟨p, hp, h3⟩ := (hS hB.bcompl_mem hB.bmeet_mem).1 h2
    obtain ⟨H, hH⟩ := hπ p (g.mem_P hp)
    exact hB.gen_bcompl.1 (h1 H) (h3 H (h1 H) hH)

omit hσ in
theorem UP.isQuo : UP.{u} fun _ (c : Fin 6 → _) => IsQuo (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold IsQuo CBAx IsPoset; prove_up

omit hσ in
/-- A name for the class map of a name of the quotient algebra. -/
theorem exists_classMap_name {A Q : V}
    (h : ∀ g : Generic ℙ, ∃ k, IsQuoAt hB σ g (g.val A) (g.val Q) k) :
    ∃ K, ∀ g : Generic ℙ, IsQuoAt hB σ g (g.val A) (g.val Q) (g.val K) := by
  have hU : UP.{u} fun _ (c : Fin 6 → _) => IsQuo (c 1) (c 2) (c 3) (c 4) (c 5) (c 0) := by
    unfold IsQuo CBAx IsPoset; prove_up
  obtain ⟨K, hK⟩ := exists_name_forall ℙ hU ![chk B, chk (quoS hB σ ℙ.P), genN ℙ.P, A, Q]
    fun g => by
      obtain ⟨k, hk⟩ := h g
      have h1 := isQuo_iff.2 hk
      exact ⟨k, h1⟩
  exact ⟨K, fun g => isQuo_iff.1 (hK g)⟩

/-- **Names for the quotient algebra** and for the partial order of its nonzero elements. -/
theorem exists_quo_names (hπ : ∀ p, p ∈ ℙ.P → ∃ H : Generic (cbaF B R hB), H.chkEmb p ∈ H.val σ) :
    ∃ A Q A' Q', ∀ g : Generic ℙ, (∃ k, IsQuoAt hB σ g (g.val A) (g.val Q) k) ∧
      g.val A' = cbaP (g.val A) (g.val Q) ∧ g.val Q' = cbaR (g.val A) (g.val Q) := by
  have h1 : UP.{u} fun _ (c : Fin 4 → _) => ∃ Q k, IsQuo (c 1) (c 2) (c 3) (c 0) Q k := by
    unfold IsQuo CBAx IsPoset; prove_up
  have h2 : UP.{u} fun _ (c : Fin 5 → _) => ∃ k, IsQuo (c 1) (c 2) (c 3) (c 4) (c 0) k := by
    unfold IsQuo CBAx IsPoset; prove_up
  have h3 : UP.{u} fun _ (c : Fin 3 → _) =>
    ∀ u, u ∈ c 0 ↔ u ∈ c 1 ∧ ∃ y, y ∈ c 1 ∧ ¬ Le (c 1) (c 2) u y := by prove_up
  have h4 : UP.{u} fun _ (c : Fin 3 → _) =>
    ∀ u, u ∈ c 0 ↔ u ∈ c 1 ∧ pfst u ∈ c 2 ∧ psnd u ∈ c 2 := by prove_up
  obtain ⟨A, hA⟩ := exists_name_forall ℙ h1 ![chk B, chk (quoS hB σ ℙ.P), genN ℙ.P] fun g => by
    obtain ⟨A, Q, k, h⟩ := exists_quo hσ hπ g
    have h1 := isQuo_iff.2 h
    exact ⟨A, Q, k, h1⟩
  replace hA : ∀ g : Generic ℙ, ∃ Q k, IsQuoAt hB σ g (g.val A) Q k := fun g =>
    let ⟨Q, k, h⟩ := hA g; ⟨Q, k, isQuo_iff.1 h⟩
  obtain ⟨Q, hQ⟩ := exists_name_forall ℙ h2 ![chk B, chk (quoS hB σ ℙ.P), genN ℙ.P, A] fun g => by
    obtain ⟨Q, k, h⟩ := hA g
    have h1 := isQuo_iff.2 h
    exact ⟨Q, k, h1⟩
  obtain ⟨A', hA'⟩ := exists_name_forall ℙ h3 ![A, Q] fun g =>
    ⟨cbaP (g.val A) (g.val Q), fun _ => mem_cbaP⟩
  obtain ⟨Q', hQ'⟩ := exists_name_forall ℙ h4 ![Q, A'] fun g =>
    ⟨sep (g.val Q) fun u => pfst u ∈ g.val A' ∧ psnd u ∈ g.val A', fun u =>
      mem_sep (P := fun u => pfst u ∈ g.val A' ∧ psnd u ∈ g.val A') (by prove_def)⟩
  refine ⟨A, Q, A', Q', fun g => ?_⟩
  have h5 : g.val A' = cbaP (g.val A) (g.val Q) := SetModel.ext fun u =>
    (hA' g u).trans mem_cbaP.symm
  exact ⟨let ⟨k, hk⟩ := hQ g; ⟨k, isQuo_iff.1 hk⟩, h5, SetModel.ext fun u => (hQ' g u).trans (by
    rw [cbaR, mem_sep, ← h5]; rfl)⟩

/-! ### The dense embedding of the iteration -/

/-- The condition `q` forces that `s` is the class of `E`, for a name `K` of the class map. -/
def FCls (ℙ : ForcingNotion V) (K q s E : V) : Prop :=
  q ∈ ℙ.P ∧ ∀ g : Generic ℙ, q ∈ g → g.val s = app (g.val K) (g.chkEmb E)

omit hσ in
@[defn] protected theorem DP.fCls {K : V} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => FCls ℙ K (f c) (g c) (h c) := by
  have hU : UP.{u} fun _ (c : Fin 3 → _) => c 0 = app (c 1) (c 2) := by prove_up
  exact (hU.forced ℙ).subst (t := ![f, g, fun _ => K, fun c => chk (h c)]) fun i => by
    fin_cases i
    exacts [hf, hg, .const _, DT.chk hh]

/-- The set of the nonzero elements of `B` below some `E ∧ π(q)`, for `q ≤ p` and `E ∈ B` such that
`q` forces that `s` is the class of `E`. -/
noncomputable def iterSet (hB : IsCBA B R) (ℙ : ForcingNotion V) (σ K p s : V) : V :=
  sep (cbaP B R) fun b => ∃ q, Le ℙ.P ℙ.R q p ∧ ∃ E, E ∈ B ∧ FCls ℙ K q s E ∧ Le B R b E ∧
    QuotientForcing.In (cbaF B R hB) σ b q

omit hσ in
@[defn] protected theorem DT.iterSet {K : V} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => iterSet hB ℙ σ K (f c) (g c) := by unfold Larson2012.iterSet; prove_def

/-- The value at `(p, s)` of the dense embedding of `ℙ ∗ τ` in `B`: the least upper bound of the
`E ∧ π(q)`, for `q ≤ p` and `E ∈ B` such that `q` forces that `s` is the class of `E`. -/
noncomputable def iterVal (hB : IsCBA B R) (ℙ : ForcingNotion V) (σ K p s : V) : V :=
  lubOf B R (iterSet hB ℙ σ K p s)

omit hσ in
theorem iterSet_subset {K : V} : iterSet hB ℙ σ K p s ⊆ B := fun _ hb =>
  (mem_cbaP.1 ((mem_sep).1 hb).1).1

/-- The generic filter `H` contains the value at `(p, s)` if and only if `p ∈ σ_H` and the value of
`s` is the class of an element of `H`. -/
theorem mem_iterVal {K : V} {H : Generic (cbaF B R hB)} : iterVal hB ℙ σ K p s ∈ H ↔
    p ∈ hσ.gen H ∧ ∃ E, E ∈ H ∧ (hσ.gen H).val s =
      app ((hσ.gen H).val K) ((hσ.gen H).chkEmb E) := by
  rw [iterVal, hB.gen_lub iterSet_subset]
  constructor
  · rintro ⟨b, hb, hbH⟩
    obtain ⟨-, q, hq, E, -, h1, h2, h3⟩ := (mem_sep).1 hb
    have hq' := hσ.mem_gen.2 (h3.2 H hbH)
    exact ⟨(hσ.gen H).up hq' hq, E, hB.gen_up hbH h2, h1.2 _ hq'⟩
  · rintro ⟨hp, E, hE, h1⟩
    have hU : UP.{u} fun _ (c : Fin 3 → _) => c 0 = app (c 1) (c 2) := by prove_up
    obtain ⟨q, hq, h2⟩ := hU.exists_forced (hσ.gen H) ![s, K, chk E] h1
    obtain ⟨r, hr, h3, h4⟩ := (hσ.gen H).dir hp hq
    obtain ⟨D, hD, h5⟩ := QuotientForcing.exists_in H (hσ.mem_gen.1 hr)
    obtain ⟨b, hb, h6, h7⟩ := H.dir hE hD
    exact ⟨b, (mem_sep).2 ⟨H.mem_P hb, r, h3, E, hB.gen_mem' hE,
      ⟨h3.1, fun g hg => h2 g (g.up hg h4)⟩, (le_cbaR.1 h6).2.2, h5.mono h7⟩, hb⟩

/-- **The iteration has a dense embedding in `B`.** The names `A'` and `Q'` are any names for the
partial order of the nonzero elements of the quotient algebra. -/
theorem isDenseEmb_iter {A Q K A' Q' : V}
    (hK : ∀ g : Generic ℙ, IsQuoAt hB σ g (g.val A) (g.val Q) (g.val K))
    (hA' : ∀ g : Generic ℙ, g.val A' = cbaP (g.val A) (g.val Q))
    (hQ' : ∀ g : Generic ℙ, g.val Q' = cbaR (g.val A) (g.val Q))
    (h : ∀ g : Generic ℙ, IsPoset (g.val A') (g.val Q')) :
    IsDenseEmb (iterF ℙ A' Q' h) (cbaF B R hB)
      (lam (iterP ℙ A') fun z => iterVal hB ℙ σ K (pfst z) (psnd z)) := by
  let μ := iterVal hB ℙ σ K
  have hval : ∀ {p s}, opair p s ∈ iterP ℙ A' →
      app (lam (iterP ℙ A') fun z => iterVal hB ℙ σ K (pfst z) (psnd z)) (opair p s) = μ p s :=
    fun {p s} hz => by rw [app_lam hz, pfst_opair, psnd_opair]
  have hμB : ∀ p s, μ p s ∈ B := fun p s => hB.lub_mem iterSet_subset
  -- the class of an element of `H` is not `0`
  have hne : ∀ (H : Generic (cbaF B R hB)) {E}, E ∈ H →
      app ((hσ.gen H).val K) ((hσ.gen H).chkEmb E) ∈ (hσ.gen H).val A' := fun H E hE => by
    obtain ⟨-, -, h1, h2⟩ := hK (hσ.gen H)
    rw [hA']
    refine mem_cbaP.2 ⟨(h1 _).2 ⟨E, hB.gen_mem' hE, rfl⟩, _,
      (h1 _).2 ⟨bcompl B R E, hB.bcompl_mem, rfl⟩, fun h3 => ?_⟩
    exact hB.gen_bcompl.1 (((h2 _ _ (hB.gen_mem' hE) hB.bcompl_mem).1 h3).mem hσ hE) hE
  have hcls : ∀ (g : Generic ℙ) {u}, u ∈ g.val A' → ∃ E, E ∈ B ∧ u = app (g.val K) (g.chkEmb E) :=
    fun g u hu => ((hK g).2.2.1 u).1 (mem_cbaP.1 (hA' g ▸ hu)).1
  have hz' : ∀ {p s}, opair p s ∈ iterP ℙ A' → μ p s ∈ cbaP B R := fun {p s} hz => by
    obtain ⟨-, hp, h1⟩ := mem_iterP.1 hz
    obtain ⟨g, hg⟩ := exists_generic ℙ hp
    obtain ⟨E, hE, h2⟩ := hcls g (h1 g hg)
    have hU : UP.{u} fun _ (c : Fin 3 → _) => c 0 = app (c 1) (c 2) := by prove_up
    obtain ⟨q, hq, h3⟩ := hU.exists_forced g ![s, K, chk E] h2
    obtain ⟨r, hr, h4, h5⟩ := g.dir hg hq
    obtain ⟨-, u, hu, h6⟩ := mem_cbaP.1 (hA' g ▸ h1 g hg)
    obtain ⟨F, hF, rfl⟩ := ((hK g).2.2.1 u).1 hu
    have h7 : ¬ QuoRel hB σ E F r := fun h7 => h6 (by
      change Le _ _ (g.val s) _
      rw [h2]; exact ((hK g).2.2.2 E F hE hF).2 ⟨r, hr, h7⟩)
    unfold QuoRel at h7
    push Not at h7
    obtain ⟨H, hEH, hrH, -⟩ := h7
    have h8 := hσ.mem_gen.2 hrH
    exact H.mem_P ((mem_iterVal hσ).2 ⟨(hσ.gen H).up h8 h4, E, hEH,
      h3 _ ((hσ.gen H).up h8 h5)⟩)
  refine ⟨(isFn_lam _).isFunc fun z hz => ?_, fun z w hzw => ?_, fun z w hz hw hzw => ?_,
    fun b hb => ?_⟩
  · obtain ⟨p, s, rfl⟩ := exists_of_mem_iterP hz
    rw [hval hz]
    exact hz' hz
  · obtain ⟨p, s, rfl⟩ := exists_of_mem_iterP hzw.1
    obtain ⟨q, t, rfl⟩ := exists_of_mem_iterP hzw.2.1
    obtain ⟨hz, hw, h1, h2⟩ := le_iterR.1 hzw
    rw [hval hz, hval hw]
    refine le_cbaR.2 ⟨hz' hz, hz' hw, (hB.le_iff (hμB p s) (hμB q t)).2 fun H hH => ?_⟩
    obtain ⟨hp, E, hE, h3⟩ := (mem_iterVal hσ).1 hH
    have h4 := h2.2 _ hp
    rw [hA', hQ', le_cbaR] at h4
    obtain ⟨F, hF, h5⟩ := ((hK (hσ.gen H)).2.2.1 _).1 (mem_cbaP.1 h4.2.1).1
    rw [h3, h5, (hK (hσ.gen H)).2.2.2 E F (hB.gen_mem' hE) hF] at h4
    exact (mem_iterVal hσ).2 ⟨(hσ.gen H).up hp h1, F, h4.2.2.mem hσ hE, h5⟩
  · obtain ⟨p, s, rfl⟩ := exists_of_mem_iterP hz
    obtain ⟨q, t, rfl⟩ := exists_of_mem_iterP hw
    rw [hval hz, hval hw] at hzw
    obtain ⟨b, h1, h2⟩ := hzw
    obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) h1.1
    obtain ⟨hp, E, hE, h3⟩ := (mem_iterVal hσ).1 (H.up hH h1)
    obtain ⟨hq, F, hF, h4⟩ := (mem_iterVal hσ).1 (H.up hH h2)
    obtain ⟨D, hD, h5, h6⟩ := hB.gen_dir hE hF
    obtain ⟨-, -, -, h7⟩ := hK (hσ.gen H)
    have hle : ∀ {E}, E ∈ H → Le B R D E → Le ((hσ.gen H).val A') ((hσ.gen H).val Q')
        (app ((hσ.gen H).val K) ((hσ.gen H).chkEmb D))
        (app ((hσ.gen H).val K) ((hσ.gen H).chkEmb E)) := fun {E} hE hDE => by
      have h8 := hne H hD
      have h9 := hne H hE
      rw [hA'] at h8 h9
      rw [hA', hQ']
      exact le_cbaR.2 ⟨h8, h9, (h7 _ _ hDE.1 hDE.2.1).2
        ⟨p, hp, fun H' h10 _ => hB.gen_up h10 hDE⟩⟩
    obtain ⟨r, hr, h8, h9⟩ := (hσ.gen H).dir hp hq
    obtain ⟨r', w, h10, h11, h12, h13⟩ := exists_mem_iterP (hσ.gen H) (hne H hD) hr
    have hU : UP.{u} fun _ (c : Fin 5 → _) =>
        Le (c 0) (c 1) (c 2) (c 3) ∧ Le (c 0) (c 1) (c 2) (c 4) := by prove_up
    obtain ⟨x, hx, h14⟩ := hU.exists_forced (hσ.gen H) ![A', Q', w, s, t] ⟨by
      have h15 := hle hE h5; rw [h13, ← h3] at h15; exact h15, by
      have h15 := hle hF h6; rw [h13, ← h4] at h15; exact h15⟩
    obtain ⟨y, hy, h15, h16⟩ := (hσ.gen H).dir h11 hx
    have h17 := ℙ.isPoset.trans h15 h12
    obtain ⟨h18, h19⟩ := mem_iterP.1 h10
    have h20 : opair y w ∈ iterP ℙ A' :=
      mem_iterP.2 ⟨h18, h15.1, fun g hg => h19.2 g (g.up hg h15)⟩
    exact ⟨_, le_iterR.2 ⟨h20, hz, ℙ.isPoset.trans h17 h8, h15.1, fun g hg =>
      (h14 g (g.up hg h16)).1⟩, le_iterR.2 ⟨h20, hw, ℙ.isPoset.trans h17 h9, h15.1, fun g hg =>
      (h14 g (g.up hg h16)).2⟩⟩
  · obtain ⟨H, hH⟩ := exists_generic (cbaF B R hB) hb
    obtain ⟨p, hp⟩ := (hσ.gen H).exists_mem
    obtain ⟨q, s, h1, hq, -, h2⟩ := exists_mem_iterP (hσ.gen H) (hne H hH) hp
    have hU : UP.{u} fun _ (c : Fin 3 → _) => app (c 1) (c 2) = c 0 := by prove_up
    obtain ⟨r, hr, h3⟩ := hU.exists_forced (hσ.gen H) ![s, K, chk b] h2
    obtain ⟨t, ht, h4, h5⟩ := (hσ.gen H).dir hq hr
    obtain ⟨h6, h7⟩ := mem_iterP.1 h1
    have h8 : opair t s ∈ iterP ℙ A' := mem_iterP.2 ⟨h6, h4.1, fun g hg => h7.2 g (g.up hg h4)⟩
    have hbB := hB.gen_mem' hH
    refine ⟨_, h8, ?_⟩
    rw [hval h8]
    refine le_cbaR.2 ⟨hz' h8, hb, (hB.le_iff (hμB t s) hbB).2 fun H' h9 => ?_⟩
    obtain ⟨h10, E, hE, h11⟩ := (mem_iterVal hσ).1 h9
    have hEB := hB.gen_mem' hE
    have h12 := h3 _ ((hσ.gen H').up h10 h5)
    change app _ ((hσ.gen H').chkEmb b) = (hσ.gen H').val s at h12
    obtain ⟨h13, -, h14, h15⟩ := hK (hσ.gen H')
    refine QLe.mem hσ ((h15 E b hEB hbB).1 ?_) hE
    rw [← h11, ← h12]
    exact h13.poset.refl ((h14 _).2 ⟨b, hbB, rfl⟩)

/-- **Remark 4.1** (`rem:4.1`), the general form, for a partial order `ℙ` in place of the complete
Boolean algebra `C`: if `σ` is a `B`-name for a `V`-generic filter on `ℙ`, and each condition of `ℙ`
belongs to some value of `σ`, then there are `ℙ`-names `A` and `Q` for the quotient of `B` by the
relation `∼`, where `E ∼ F` if and only if `E ∧ π(p) = F ∧ π(p)` for some `p` in the generic filter,
and the iteration of `ℙ` and the partial order `(A', Q')` of the nonzero elements of the quotient
has a dense embedding in `B`. -/
theorem exists_quo_iter
    (hπ : ∀ p, p ∈ ℙ.P → ∃ H : Generic (cbaF B R hB), H.chkEmb p ∈ H.val σ) :
    ∃ A Q A' Q', (∀ g : Generic ℙ, (∃ k, IsQuoAt hB σ g (g.val A) (g.val Q) k) ∧
      g.val A' = cbaP (g.val A) (g.val Q) ∧ g.val Q' = cbaR (g.val A) (g.val Q)) ∧
      ∃ h e, IsDenseEmb (iterF ℙ A' Q' h) (cbaF B R hB) e := by
  obtain ⟨A, Q, A', Q', h⟩ := exists_quo_names hσ hπ
  obtain ⟨K, hK⟩ := exists_classMap_name fun g => (h g).1
  exact ⟨A, Q, A', Q', h, fun g => by rw [(h g).2.1, (h g).2.2]; exact (hK g).1.isPoset_cba, _,
    isDenseEmb_iter hσ hK (fun g => (h g).2.1) (fun g => (h g).2.2) _⟩

end Quotient

end Larson2012
