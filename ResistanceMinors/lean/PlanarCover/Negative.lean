module
public import PlanarCover.Plane
@[expose] public section
namespace Cover
open Finset
open Heap

def SimpleConnected {W : Type} (G : W → Finset W) :=
  (∀ x, x ∉ G x) ∧ (∀ x y, y ∈ G x ↔ x ∈ G y) ∧ Joined G (fun _ => True)

/-- Arbitrarily small normalised cover time, even with the degree
bound chosen before the lower threshold for the graph order.
Both logarithms are certified by powers of two. -/
theorem counterexamples (A : ℕ) (hA : 0 < A) :
    ∃ D l : ℕ, 3 ≤ D ∧ 0 < l ∧ D + 2 ≤ 2^l ∧
    ∀ threshold : ℕ, ∃ b k h : ℕ,
      let n := Fintype.card (V b k)
      threshold ≤ n ∧ 1 ≤ h ∧ 2^h ≤ n ∧
      SimpleConnected (N b k) ∧
      (∀ x, (N b k x).card ≤ D) ∧
      ∀ (x : V b k) (t : ℕ),
        (A:ℚ)*l*cost (N b k) t univ x ≤ (n:ℚ)*h^2 := by
  let s := 4000*A
  let k := 2^(s+s)
  let l := s+s+2
  have hs : 1 ≤ s := by unfold s; omega
  have hk : 0 < k := Nat.pow_pos (by decide)
  have hk' : 960*A*l ≤ k := by
    have he : 960*A*l ≤ s*s := by
      have hl : l ≤ 4*s := by unfold l; omega
      calc
        _ ≤ 960*A*(4*s) := Nat.mul_le_mul_left _ hl
        _ = (3840*A)*s := by ring
        _ ≤ s*s := Nat.mul_le_mul_right s (by unfold s; omega)
    unfold k
    rw [pow_add]
    exact he.trans (Nat.mul_le_mul (pow_bound s).le (pow_bound s).le)
  refine ⟨3*k,l,by omega,by unfold l; omega,?_,?_⟩
  · unfold l
    rw [pow_add]
    change 3*k+2 ≤ k*4
    have hk2 : 2 ≤ k := by
      have := pow_bound (s+s)
      unfold k; omega
    omega
  intro threshold
  let h := threshold+k+2
  let b := 2^h
  have hh : k+2 ≤ h := by unfold h; omega
  have hb : h < b := pow_bound h
  have hN : Fintype.card (V b k) ≤ 2^(h+h) := by
    rw [size,pow_add]
    change b+1+b*k ≤ b*b
    have he := Nat.mul_le_mul_left b (show k+2 ≤ b by omega)
    rw [Nat.mul_add] at he
    omega
  have hsize : b ≤ Fintype.card (V b k) := by rw [size]; omega
  refine ⟨b,k,h,?_⟩
  dsimp only
  refine ⟨le_trans (by unfold h at hb; omega : threshold ≤ b) hsize,by omega,
    hsize,⟨Links.loopless _ _,Links.symm _ _,connected hk⟩,maxDegree hk,?_⟩
  intro x t
  have hp : b < 2^(h+1) := by rw [pow_succ]; change b < b*2; omega
  have fin := finite_bound (by omega : 0 < b) hk (h+1) (h+h) hp
    (by rw [← size]; exact hN) t x
  have ht : 2*((h:ℚ)+1)+k ≤ 5*h := by exact_mod_cast (by omega : 2*(h+1)+k ≤ 5*h)
  have hu : (h:ℚ)+h+1 ≤ 3*h := by exact_mod_cast (by omega : h+h+1 ≤ 3*h)
  have hw : (960:ℚ)*A*l ≤ k := by exact_mod_cast hk'
  have hn : (b:ℚ)*k ≤ Fintype.card (V b k) := by
    exact_mod_cast (by rw [size]; omega : b*k ≤ Fintype.card (V b k))
  have hnA : 0 ≤ (A:ℚ)*l := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnb := Nat.cast_nonneg (α := ℚ) b
  have hnh := Nat.cast_nonneg (α := ℚ) h
  push_cast at fin
  calc
    _ ≤ (A:ℚ)*l*(64*(2*(h+1)+k)*b*(h+h+1)) := mul_le_mul_of_nonneg_left fin hnA
    _ ≤ (A:ℚ)*l*(64*(5*h)*b*(3*h)) := by
      apply mul_le_mul_of_nonneg_left _ hnA
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num)) hnb) hu
        (by linarith) (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (by norm_num) hnh)) hnb)
    _ = (b*(960*(A:ℚ)*l))*h^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw hnb).trans hn)
      (sq_nonneg _)
end Cover
