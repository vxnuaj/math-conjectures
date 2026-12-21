/- A finite family of stable nonempty targets handles lists of arbitrary length. -/
import Msverify.K3.Independent.EightSpec

namespace Msverify.K3.Eight

open Forward

variable {L : List (Finset Slot)} {E : Finset Slot} {i j k : Slot}

/-- The two tokens of weight three have interchangeable histories. -/
theorem Run.swap (h : Run L i j k) : Run L j i k := by
  induction h with
  | free => exact Run.free ..
  | step _ fit left right light ih =>
    refine Run.step ih ?_ right left light
    simpa only [weight,add_comm (if _ then (3:ℤ) else 0) (if _ then 3 else 0)] using fit

/-- Relabeling a test by a bijection preserves its cardinality. An
exchange preserves event membership, including when its index stays fixed. -/
theorem relabel (E : Finset Slot) (q : Slot ≃ Slot)
    {i j k a b c : Slot}
    (fit : |weight (E.map q.symm.toEmbedding) a b c -
      ((E.map q.symm.toEmbedding).card : ℤ)| < 3)
    (hi : Exchange (E.map q.symm.toEmbedding) i a)
    (hj : Exchange (E.map q.symm.toEmbedding) j b)
    (hk : Exchange (E.map q.symm.toEmbedding) k c) :
    |weight E (q i) (q j) (q k) - (E.card : ℤ)| < 3 ∧
      Exchange E (q i) (q a) ∧ Exchange E (q j) (q b) ∧ Exchange E (q k) (q c) := by
  let J := E.map q.symm.toEmbedding
  have hm (x) : q x ∈ E ↔ x ∈ J := by
    constructor
    · intro h
      exact Finset.mem_map.mpr ⟨q x,h,q.symm_apply_apply x⟩
    intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
    simpa using hy
  have hx {x y} (he : Exchange J x y) :
      Exchange E (q x) (q y) ∧ (q x ∈ E ↔ y ∈ J) := by
    rcases he with rfl|⟨h₁,h₂⟩
    · exact ⟨Or.inl rfl,hm _⟩
    exact ⟨Or.inr ⟨(hm _).mpr h₁,(hm _).mpr h₂⟩,iff_of_true ((hm _).mpr h₁) h₂⟩
  refine ⟨?_,(hx hi).1,(hx hj).1,(hx hk).1⟩
  simp only [weight,(hx hi).2,(hx hj).2,(hx hk).2]
  simpa only [weight,Finset.card_map,J] using fit

/-- The permutation in this induction is arbitrary. Each step composes
it with the relabeling supplied for the smaller target. -/
theorem stable_run {rs : List ℕ} (hs : Stable rs) (L : List (Finset Slot))
    {r : ℕ} (hr : r ∈ rs) (q : Slot ≃ Slot) :
    ∃ i j k, bit r i j k ∧ Run L (q i) (q j) (q k) := by
  induction L generalizing r q with
  | nil =>
    obtain ⟨i,j,k,hb⟩ := hs.1 r hr
    exact ⟨i,j,k,hb,Run.free ..⟩
  | cons E L ih =>
    obtain ⟨s,hs',p,hp⟩ := hs.2 r hr (E.map q.symm.toEmbedding)
    obtain ⟨i,j,k,hb,run⟩ := ih hs' (p.trans q)
    obtain ⟨a,b,c,ha,fit,hi,hj,hk⟩ := hp i j k hb
    obtain ⟨fit',hi',hj',hk'⟩ := relabel E q fit hi hj hk
    exact ⟨a,b,c,ha,Run.step run fit' hi' hj' hk'⟩

theorem wins_of_stable {rs : List ℕ} {r : ℕ} (hs : Stable rs) (hr : r ∈ rs)
    (hg : Goal r) : Wins := by
  intro L
  obtain ⟨i,j,k,hb,h⟩ := stable_run hs L hr (Equiv.refl _)
  obtain ⟨hij,hk⟩ := hg i j k hb
  rcases hij with ⟨hi,hj,hj'⟩ | ⟨hj,hi,hi'⟩
  · exact ⟨i,j,k,hi,hj,hj',hk,h⟩
  exact ⟨j,i,k,hj,hi,hi',hk,h.swap⟩

end Msverify.K3.Eight
