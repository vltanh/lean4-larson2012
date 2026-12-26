module

public import Larson2012.ChangModel.DirectLimit
public import Larson2012.ChangModel.TowerChain

/-!
# The reals of the direct limit of the factors

Let `δ_0 < δ_1 < …` be Woodin cardinals with the supremum `λ`, and let `G` be a generic filter on
`ℚ_{<δ}`, `δ > λ`, such that the `G_i = G ∩ ℚ_{<δ_i}` are generic. The direct limit `N` of the
ultrapowers `Ult(V, G_i)` is the ultrapower by `G ∩ ℚ_{<λ}` (`exists_limitUF`). It is isomorphic to
a transitive class of `V[G]`, by a map `E`.

* `emb_eq_of_real`: for a real `u` of `Ult(V, G_i)`, the collapse of `Ult(V, G_i)` in `V[G_i]` maps
  `u` to the same real as `E` does.
* `mem_emb_Rl_iff`: the image of the reals of `N` consists of the reals of the extensions
  `V[G_i]`, `i < ω`, because the collapse of `Ult(V, G_i)` contains the reals of `V[G_i]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {d δ i x : V} {h : Suits (some omega) δ}
  {h' : Suits (some omega) (app d i)}
  {G : Generic (towF (some omega) δ h)}

variable (hd : IsWoodinSeq d)

include hd

/-- An element of `G ∩ ℚ_{<λ}` belongs to one of the filters `G_i`. -/
theorem exists_mem_factor {a : V} (ha' : a ∈ tow (some omega) (supSeq d)) :
    ∃ i, i ∈ (omega : V) ∧ a ∈ tow (some omega) (app d i) := by
  obtain ⟨h1, h2⟩ := mem_tow.1 ha'
  obtain ⟨i, hi, h3⟩ := hd.mem_Vs_supSeq.1 h1
  exact ⟨i, hi, mem_tow.2 ⟨h3, h2⟩⟩

theorem mem_limit_of_factor {k : Generic (towF (some omega) (app d i) h')} (hk : IsFactor G k)
    (hi : i ∈ (omega : V)) {a : V} (ha : a ∈ k) : a ∈ G ∧ a ∈ tow (some omega) (supSeq d) :=
  ⟨((hk a).1 ha).1, tow_subset_tow hd.isLim_supSeq.1.1 (hd.isLim_supSeq.2 i hi) a ((hk a).1 ha).2⟩

/-- **The direct limit.** The union `G ∩ ℚ_{<λ}` of the filters `G_i` is a tower ultrafilter. Its
ultrapower is the direct limit of the `Ult(V, G_i)`: the maps `liftUlt` of the `Ult(V, G_i)` in it
send the class of a function to the class of the same function (`liftUlt_cls`), so that they commute
with each other and with the embeddings of `V` (`liftUlt_j`). Each element is in the range of one of
them, because the domain of a function belongs to some `G_i` (`exists_mem_factor`). -/
theorem exists_limitUF (hk : ∀ i (hi : i ∈ (omega : V)),
    ∃ k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits), IsFactor G k) :
    ∃ J : TowerUF V, ∀ a, a ∈ J.J ↔ a ∈ G ∧ a ∈ tow (some omega) (supSeq d) := by
  refine ⟨⟨{a | a ∈ G ∧ a ∈ tow (some omega) (supSeq d)}, ?_, fun h => (uf G).empty_notMem h.1,
    fun a b ha hb => ?_, fun a ha D => ?_⟩, fun a => Iff.rfl⟩
  · obtain ⟨k, hk⟩ := hk ∅ empty_mem_omega
    obtain ⟨a, ha⟩ := k.exists_mem
    exact ⟨a, mem_limit_of_factor hd hk empty_mem_omega ha⟩
  · obtain ⟨i, hi, h1⟩ := exists_mem_factor hd ha.2
    obtain ⟨j, hj, h2⟩ := exists_mem_factor hd hb.2
    have hij := isOrd_omega.union_mem hi hj
    have key : ∀ m c, m ∈ (omega : V) → m ⊆ i ∪ j → c ∈ tow (some omega) (app d m) →
        c ∈ tow (some omega) (app d (i ∪ j)) := fun m c hm hmi hc =>
      let ⟨h3, h4⟩ := mem_tow.1 hc
      mem_tow.2 ⟨Vs_mono (hd.2.1 m hm).1.1.1.1 (hd.2.1 _ hij).1.1.1.1 (hd.mono hm hij hmi) _ h3, h4⟩
    obtain ⟨k, hk⟩ := hk _ hij
    obtain ⟨c, hc, h3⟩ := gen_dir
      ((hk a).2 ⟨ha.1, key i a hi (fun z hz => mem_union.2 (.inl hz)) h1⟩)
      ((hk b).2 ⟨hb.1, key j b hj (fun z hz => mem_union.2 (.inr hz)) h2⟩)
    exact ⟨c, mem_limit_of_factor hd hk hij hc, h3⟩
  · obtain ⟨i, hi, h1⟩ := exists_mem_factor hd ha.2
    obtain ⟨k, hk⟩ := hk i hi
    obtain ⟨b, hb, h2⟩ := (uf k).ultra a ((hk a).2 ⟨ha.1, h1⟩) D
    exact ⟨b, mem_limit_of_factor hd hk hi hb, h2⟩

omit hd in
/-- **The reals of a factor.** Let `E` be an isomorphism of `Ult(V, J)`, `G_i ⊆ J ⊆ G`, with a
transitive class of `V[G]` such that `E ∘ j` is the identity on `ω`, and let `π` be the collapse of
`Ult(V, G_i)` in `V[G_i]`. If `u` is a real of `Ult(V, G_i)`, then `π(u)` is the value of `E` at the
image of `u` in `Ult(V, J)`. -/
theorem emb_eq_of_real {β : V} {h' : Suits (some omega) β}
    {k : Generic (towF (some omega) β h')} {J : TowerUF V} {g : G.Ext} (hI : IsImg G.chkEmb k g)
    {π : (uf k).Ult → k.Ext} (hπ : IsCollOf k π) (hkJ : ∀ a, a ∈ (uf k).J → a ∈ J.J)
    {E : EndEmb J.Ult G.Ext} (hE : ∀ n, n ∈ (omega : V) → E (J.j n) = G.chkEmb n)
    {u : (uf k).Ult} (hu : u ∈ Rl (uf k).Ult) : hI.emb (π u) = E (liftUlt hkJ u) := by
  let A : EndEmb (uf k).Ult G.Ext := hI.emb.comp hπ.emb
  have hA : ∀ n, n ∈ (omega : V) → A ((uf k).j n) = G.chkEmb n := fun n hn => by
    have h1 : π ((uf k).j n) = k.chkEmb n := by
      rw [j_eq_wf_of_mem_Vs_omega (ord_mem_Vs isLim_omega hn),
        hπ.map_wf (ord_mem_Vs h'.lim (h'.lim.1.trans hn h'.omega_mem))]
    exact (congrArg hI.emb h1).trans (hI.emb_chk n)
  have hωβ : (omega : V) ∈ Vs β := ord_mem_Vs h'.lim h'.omega_mem
  have hω : (uf k).j omega = omega :=
    (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) (uf k) ![omega]).2 rfl
  have hlu : liftUlt hkJ u ∈ Rl J.Ult :=
    (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (liftUlt hkJ) ![u]).2 hu
  change A u = _
  refine IsFn.ext (x := omega) (mem_Rl.1 (A.mem_Rl_iff.2 hu)).isFn
    (mem_Rl.1 (E.mem_Rl_iff.2 hlu)).isFn fun n hn' => ?_
  obtain ⟨n, hn, rfl⟩ := G.chkEmb.exists_omega hn'
  obtain ⟨m, hm, h1⟩ : ∃ m, m ∈ (omega : V) ∧ app u ((uf k).j n) = (uf k).j m := by
    have h2 := (mem_Rl.1 hu).app_mem (by rw [← hω]; exact j_mem_j_iff.2 hn)
    rwa [← hω, ← im_omega, mem_im hωβ] at h2
  have h2 : liftUlt hkJ (app u ((uf k).j n)) = app (liftUlt hkJ u) (J.j n) := by
    rw [← liftUlt_j hkJ n]
    exact UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (liftUlt hkJ) ![u, (uf k).j n]
  calc app (A u) (G.chkEmb n) = A (app u ((uf k).j n)) := by rw [A.map_app, hA n hn]
    _ = E (liftUlt hkJ (app u ((uf k).j n))) := by rw [h1, hA m hm, liftUlt_j, hE m hm]
    _ = app (E (liftUlt hkJ u)) (G.chkEmb n) := by rw [h2, E.map_app, hE n hn]

/-- **The reals of the direct limit** are the reals of the extensions `V[G_i]`, `i < ω`, under the
isomorphism `E` of the direct limit with a transitive class of `V[G]`. -/
theorem mem_emb_Rl_iff (hk : ∀ i (hi : i ∈ (omega : V)),
      ∃ k : Generic (towF (some omega) (app d i) (hd.2.1 i hi).suits), IsFactor G k)
    {J : TowerUF V} (hJ : ∀ a, a ∈ J.J ↔ a ∈ G ∧ a ∈ tow (some omega) (supSeq d))
    {E : EndEmb J.Ult G.Ext} (hE : ∀ n, n ∈ (omega : V) → E (J.j n) = G.chkEmb n) {y : G.Ext} :
    y ∈ E (Rl J.Ult) ↔ y ∈ Rl G.Ext ∧
      ∃ i, i ∈ (omega : V) ∧ InExt G.chkEmb (app (factorSeq G d) (G.chkEmb i)) y := by
  rw [E.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨E.mem_Rl_iff.2 hx, ?_⟩
    obtain ⟨f, rfl⟩ := J.cls_surjective x
    have h1 := (hJ _).1 f.dm_mem
    obtain ⟨i, hi, h2⟩ := exists_mem_factor hd h1.2
    obtain ⟨k, hk⟩ := hk i hi
    have hkJ : ∀ a, a ∈ (uf k).J → a ∈ J.J := fun a ha =>
      (hJ a).2 (mem_limit_of_factor hd hk hi ha)
    obtain ⟨π, hπ, -⟩ := exists_sameSeq_tower (hd.2.1 i hi) k
    let f' : (uf k).Fnc := ⟨f.val, f.dm, (hk _).2 ⟨h1.1, h2⟩, f.isFn⟩
    have h3 : liftUlt hkJ ((uf k).cls f') = J.cls f := liftUlt_cls hkJ f'
    have h4 : (uf k).cls f' ∈ Rl (uf k).Ult :=
      (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (liftUlt hkJ)
        ![(uf k).cls f']).1 (h3.symm ▸ hx : liftUlt hkJ ((uf k).cls f') ∈ Rl J.Ult)
    have hI := isImg_factorSeq hd hi k hk
    exact ⟨i, hi, hI.inExt_iff.2 ⟨_, by rw [emb_eq_of_real hI hπ hkJ hE h4, h3]⟩⟩
  · rintro ⟨hy, i, hi, h1⟩
    obtain ⟨k, hk⟩ := hk i hi
    have hI := isImg_factorSeq hd hi k hk
    obtain ⟨y, rfl⟩ := hI.inExt_iff.1 h1
    have hkJ : ∀ a, a ∈ (uf k).J → a ∈ J.J := fun a ha =>
      (hJ a).2 (mem_limit_of_factor hd hk hi ha)
    obtain ⟨π, hπ, -, hS⟩ := exists_sameSeq_tower (hd.2.1 i hi) k
    have hy' := mem_Rl.1 (hI.emb.mem_Rl_iff.1 hy)
    obtain ⟨u, rfl⟩ := hS.right omega y isOrd_omega hy'
    have hu : u ∈ Rl (uf k).Ult := hπ.emb.mem_Rl_iff.1 (mem_Rl.2 hy')
    refine ⟨_, ?_, emb_eq_of_real hI hπ hkJ hE hu⟩
    exact (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (liftUlt hkJ) ![u]).2 hu

end Larson2012
