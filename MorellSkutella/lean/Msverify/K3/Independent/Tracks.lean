/- Additive accounting for one-sided bounds. -/
import Msverify.K3.Independent.Slope

namespace Msverify.K3.Compress

open Finset

/-- The replacement z may lose at most k*s from a comparison with an
    integer form. If tight on the old side, it loses nothing. -/
def Track (D b : ℝ) (s q p k : ℤ) (x : ℝ) (z : ℤ) : Prop :=
  ∃ i j : ℤ, -k ≤ j ∧ j ≤ k ∧ x ≤ i*D+j*b ∧
    i*q+j*p ≤ z+k*s ∧ (x = i*D+j*b → i*q+j*p ≤ z)

variable {D b x y : ℝ} {s q p z w k n M : ℤ}

theorem Track.add (h : Track D b s q p k x z) (g : Track D b s q p n y w) :
    Track D b s q p (k+n) (x+y) (z+w) := by
  obtain ⟨i,j,a,c,l,d,e⟩ := h
  obtain ⟨i',j',a',c',l',d',e'⟩ := g
  refine ⟨i+i',j+j',by omega,by omega,?_,?_,?_⟩
  · push_cast; linarith
  · linarith
  intro eq
  push_cast at eq
  linarith [e (by linarith),e' (by linarith)]

theorem Track.sum {A : Type} (S : Finset A) {x : A → ℝ} {z : A → ℤ}
    (h : ∀ a, Track D b s q p 1 (x a) (z a)) :
    Track D b s q p S.card (∑ a ∈ S, x a) (∑ a ∈ S, z a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty, Nat.cast_zero, sum_empty]
    exact ⟨0,0,by simp⟩
  | @insert a S ha ih =>
    simpa [sum_insert ha,card_insert_of_notMem ha,add_comm] using (h a).add ih

theorem Track.sign (r : Track D b s q p k x z) (g : Gauge D b M s q p)
    (hs : 0 ≤ s) (hk : k ≤ M) (hx : 0 ≤ x) : 0 ≤ z := by
  obtain ⟨i,j,a,c,l,d,e⟩ := r
  rcases l.eq_or_lt with he|hl
  · exact (g.weak i j (by omega) (by omega) (hx.trans he.le)).trans (e he)
  have hh := g.gap i j (by omega) (by omega) (hx.trans_lt hl)
  linarith [mul_le_mul_of_nonneg_right hk hs]

/-- Upper comparison with every relevant threshold. -/
def Cap (D b : ℝ) (s q p : ℤ) (x : ℝ) (z : ℤ) : Prop :=
  ∀ i j : ℤ, -1 ≤ j → j ≤ 1 →
    (x ≤ i*D+j*b → z ≤ i*q+j*p) ∧ (x < i*D+j*b → z+s ≤ i*q+j*p)

theorem best (hD : 0 < D) (hs : 0 ≤ s) (hs' : s ≤ 1) (hq : 0 < q)
    (b x : ℝ) (p : ℤ) : ∃ z, Track D b s q p 1 x z ∧ Cap D b s q p x z := by
  let a (j : ℤ) := ⌈(x-j*b)/D⌉
  let f (j : ℤ) := a j*q+j*p - (if x < a j*D+j*b then s else 0)
  obtain ⟨j,hj,low⟩ := exists_min_image (Icc (-1) 1) f ⟨0,by simp⟩
  obtain ⟨l,u⟩ := mem_Icc.mp hj
  refine ⟨f j,⟨a j,j,l,u,?_,?_,?_⟩,?_⟩
  · linarith [(div_le_iff₀ hD).mp (Int.le_ceil ((x-j*b)/D))]
  · unfold f; split <;> omega
  · intro eq
    simp [f,eq]
  intro i r hr hr'
  have test (hi : x ≤ i*D+r*b) : a r ≤ i := by
    apply Int.ceil_le.mpr
    rw [div_le_iff₀ hD]
    linarith
  have le := low r (mem_Icc.mpr ⟨hr,hr'⟩)
  apply And.intro
  · intro hi
    apply le.trans
    have he := mul_le_mul_of_nonneg_right (test hi) hq.le
    unfold f; split <;> omega
  intro hi
  apply (add_le_add_left le s).trans
  rcases (test hi.le).eq_or_lt with eq|lt
  · subst i
    simp [f,hi]
  have he := mul_lt_mul_of_pos_right lt hq
  unfold f
  split <;> omega

def Box (D b : ℝ) (s q p : ℤ) (x : ℝ) (z : ℤ) :=
  Cap D b s q p x z ∧ Cap D b s q p (-x) (-z)

theorem Box.nonneg (box : Box D b s q p x z) (hx : 0 ≤ x) : 0 ≤ z := by
  have he := (box.2 0 0 (by decide) (by decide)).1 (by simpa using hx)
  simpa using he

end Msverify.K3.Compress
