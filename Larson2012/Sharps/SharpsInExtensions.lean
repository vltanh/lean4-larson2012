module

public import Larson2012.Sharps.ChainExtensions
public import Larson2012.Sharps.MappedSharps

/-!
# Theories of remarkable indiscernibles in generic extensions (Section 7)

Let `κ` be an inaccessible cardinal, and let `S` be the theory of remarkable indiscernibles for the
set `V_{η+1} ∖ ω` of constants, for an ordinal `η < κ`. If `G` is a generic filter on a partial order
in `V_{η+1}`, then every set of constants of `V[G]` whose elements have names in `V_{η+1}` has such a
theory in `V[G]` (`Generic.data_chk`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Larson2012

universe u

variable {V : Type u} [L.Structure V]

theorem opair_notMem_omega [IsZF V] {a b : V} : opair a b ∉ (omega : V) := fun h => by
  rcases omega_cases h with h1 | ⟨k, hk, h1⟩
  · exact notMem_empty _ (h1 ▸ (by simp [opair] : upair a a ∈ opair a b))
  · have h2 : (∅ : V) ∈ opair a b := by
      rw [h1]
      exact empty_mem_succ hk
    have h3 : (∅ : V) = upair a a ∨ (∅ : V) = upair a b := by simpa [opair] using h2
    rcases h3 with h3 | h3
    · exact notMem_empty a (h3 ▸ by simp)
    · exact notMem_empty a (h3 ▸ by simp)

/-- The condition on `V_{η+1} ∖ ω` is preserved by extensions with the same ordinals. -/
theorem IsPowBase.map {U N : Type u} [L.Structure U] [L.Structure N] [IsZF U] [IsZF N]
    (E : EndEmb U N) (hE : ∀ β : N, IsOrd β → ∃ γ, E γ = β) {A v : U} (h : IsPowBase A v) :
    IsPowBase (E A) (E v) where
  trans := E.isTrans_iff.2 h.trans
  omega_subset := E.map_omega ▸ E.subset_iff.2 h.omega_subset
  self_mem := E.mem_iff.2 h.self_mem
  mem_iff β x hβ hx := by
    obtain ⟨β, rfl⟩ := hE β hβ
    rw [← E.map_Lv] at hx
    obtain ⟨x, hx', rfl⟩ := E.mem_map.1 hx
    rw [E.mem_iff, E.subset_iff, ← E.map_omega, E.mem_iff]
    exact h.mem_iff β x (E.isOrd_iff.1 hβ) hx'

variable [IsZFC V]

/-- **The data for the extension by a set forcing.** -/
theorem data_chk {ℙ : ForcingNotion V} (G : Generic ℙ) {r : ∀ B : ZModel.{u}, B → B → B}
    (hr : UnifFn r) {η κ S I w α : V} {A' : G.Ext} (hη : IsOrd η) (hω : omega ⊆ η)
    (hP : ℙ.P ∈ Vs (succ η)) (hR : ℙ.R ∈ Vs (succ η)) (hw : w ∈ Vs (succ η)) (hκ : IsInacc κ)
    (hηκ : η ∈ κ) (hM : IsEM (Vs (succ η) \ omega) S κ I) (hI : ot I = κ) (hα : α ∈ κ)
    (hN : nmL ℙ.P α ⊆ Vs (succ η)) (hA' : A' ⊆ Vs (G.chkEmb α))
    (he : r ⟨G.Ext⟩ G.gen (G.chkEmb w) = A') (hB : IsBase A') :
    IsGenOver.Data r (G.chkEmb (Vs (succ η) \ omega)) A' (G.chkEmb (Vs η)) (G.chkEmb ℙ.P)
      (G.chkEmb ℙ.R) G.gen (G.chkEmb w) (G.chkEmb S) (G.chkEmb κ) (G.chkEmb I) := by
  let i := G.chkEmb
  have hl := hκ.1.1
  have hu : ∀ {x : V}, x ∈ Vs (succ η) → i x ∈ i (Vs (succ η) \ omega) ∪ omega := fun {x} hx => by
    rw [← i.map_omega, ← i.map_union, i.mem_iff, mem_union, mem_sdiff]
    by_cases h : x ∈ (omega : V)
    exacts [.inr h, .inl ⟨hx, h⟩]
  have hκP : ℙ.P ∈ Vs κ := Vs_mono hη.succ hl.1 (hl.1.1 _ (hl.2.2 _ hηκ)) _ hP
  refine ⟨⟨(isPowBase_Vs hη hω).map i fun β hβ => G.exists_eq_chk_of_isOrd hβ, hu hP, hu hR,
    i.isPoset_iff.2 ℙ.isPoset, fun q hq => ?_, fun p q hp hpq => ?_, fun p q hp hq => ?_,
      fun D hD _ hd => ?_⟩, hr, hu hw, he, fun y hy => ?_, hB, G.isInacc_chk hκ hκP, ?_, ?_,
        i.isEM_iff.2 hM, by rw [← i.map_ot, hI]⟩
  · obtain ⟨q, hq', rfl⟩ := G.mem_gen.1 hq
    exact i.mem_iff.2 (G.mem_P hq')
  · obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
    obtain ⟨q, hq, rfl⟩ := i.mem_map.1 hpq.2.1
    exact G.chk_mem_gen.2 (G.up hp' (i.le_iff.1 hpq))
  · obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
    obtain ⟨q, hq', rfl⟩ := G.mem_gen.1 hq
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp' hq'
    exact ⟨i r, G.chk_mem_gen.2 hr, i.le_iff.2 h1, i.le_iff.2 h2⟩
  · rw [← i.map_omega, ← i.map_union] at hD
    obtain ⟨D, -, rfl⟩ := i.mem_map.1 hD
    obtain ⟨d, hd, hdG⟩ := G.meets D fun p hp => by
      obtain ⟨d, hd, h1⟩ := hd (i p) (i.mem_iff.2 hp)
      obtain ⟨d, hd', rfl⟩ := i.mem_map.1 hd
      exact ⟨d, hd', i.le_iff.1 h1⟩
    exact ⟨i d, i.mem_iff.2 hd, G.chk_mem_gen.2 hdG⟩
  · obtain ⟨c, hc, rfl⟩ := G.exists_mem_nmL (hl.1.mem hα) (hA' y hy)
    refine ⟨i c, i.mem_iff.2 (mem_sdiff.2 ⟨hN c hc, ?_⟩), (G.ev_gen c).symm⟩
    obtain ⟨τ, -, rfl⟩ := mem_nmL.1 hc
    exact opair_notMem_omega
  · rw [chk_mem_Vs G hl.1]
    exact mem_Vs'.2 ⟨_, hl.2.2 _ hηκ, fun z hz => (mem_sdiff.1 hz).1⟩
  · exact mem_Vs'.2 ⟨_, i.mem_iff.2 hα, hA'⟩

end Larson2012
