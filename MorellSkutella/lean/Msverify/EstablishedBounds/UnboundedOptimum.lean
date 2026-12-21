/- One middle block suffices for the sharper unpriced lower bound. -/
import Msverify.EstablishedBounds.UnboundedBound

namespace Msverify.Unbounded

variable {d : ℤ} {n : ℕ}

theorem single {α : Type} {x y : α → ℤ}
    (chunks : ∀ e, Chunk d (y e))
    (box : ∀ e, x e - (d-6) ≤ y e ∧ y e ≤ x e + (d-6))
    (i : α) (close : d-5 ≤ x i ∧ x i ≤ d+1) : d-4 ≤ y i ∧ y i ≤ d := by
  have := (chunks i).min
  have := (chunks i).jump
  have := box i
  omega

theorem totalM {z : Fin 4 → ℤ} {w : Fin 38 → ℤ} (r : RM w z) :
    z 0 + z 1 + z 2 + z 3 = w 32 + w 35 + w 36 + w 37 + w 23 := by
  cases r
  omega

theorem totalP {w : Fin 23 → ℤ} (r : RP w (qty d)) (full : w 22 = d) :
    w 12 + w 17 + w 19 + w 21 = 3*d - 4 := by
  have h0 : d = w 0 + w 22 := r.H
  have h1 : d = w 1 := r.A
  have h2 : d = w 2 := r.B
  have h3 : d - 4 = w 3 := r.C
  cases r
  omega

theorem no_tight {w : Fin 38 → ℤ} {z : Fin 4 → ℤ} (hd : 21 ≤ d)
    (r : RM w z) (chunks : ∀ e, Chunk d (w e))
    (box : ∀ e, mx d (d-19) e - (d-6) ≤ w e ∧ w e ≤ mx d (d-19) e + (d-6))
    (sum : z 0 + z 1 + z 2 + z 3 = 3*d - 4)
    (z1 : d-4 ≤ z 1) (z2 : d-4 ≤ z 2) (z3 : d-4 ≤ z 3) : False := by
  have small := single chunks box
  have b4 := small 4 (by simp [mx]; omega)
  have b10 := small 10 (by simp [mx]; omega)
  have b16 := small 16 (by simp [mx]; omega)
  have b17 := small 17 (by simp [mx]; omega)
  have b20 := small 20 (by simp [mx]; omega)
  have b22 := small 22 (by simp [mx]; omega)
  have b31 := small 31 (by simp [mx]; omega)
  have b32 := small 32 (by simp [mx]; omega)
  have b35 := small 35 (by simp [mx]; omega)
  have b36 := small 36 (by simp [mx]; omega)
  have b25 : 2*d-4 ≤ w 25 := by
    have t := (chunks 25).jump
    have l := (box 25).1
    simp [mx] at l
    omega
  have b28 : w 28 ≤ 2*d := by
    have t := (chunks 28).triple
    have l := (box 28).2
    simp [mx] at l
    omega
  have b29 : d < w 29 := by have l := (box 29).1; simp [mx] at l; omega
  have e37 : w 37 = 0 := by
    have m := totalM r
    have pos := (chunks 37).min
    have nn := (chunks 23).nn
    clear * - m pos nn hd b32 b35 b36 sum
    omega
  have e26 : w 26 = 0 := by
    have m := r.m24
    have pos := (chunks 26).min
    clear * - m pos hd b31 b32
    omega
  have e27 : w 27 = 0 := by
    have m := r.m22
    have pos := (chunks 27).min
    clear * - m pos hd b25 b28
    omega
  have e2 : w 2 = 0 := by
    have q := r.a22
    have m := r.a18
    have t := r.m18
    have pos := (chunks 2).min
    clear * - q m t pos hd z2 e26 e27 b16
    omega
  have e0 : w 0 = 0 := by
    have q := r.a13
    have t := r.m13
    have pos := (chunks 0).min
    clear * - q t pos hd z1 e2 b4
    omega
  have e21 : w 21 = 0 := by
    have t := r.m20
    have pos := (chunks 21).min
    clear * - t pos hd b17 b22
    omega
  have e34 : w 34 = 0 := by
    have a := r.a12
    have m := r.m16
    have s := r.a17
    have q := r.a20
    have t := r.m26
    have pos := (chunks 34).min
    have dense := (chunks 13).min
    clear * - a m s q t pos dense hd z3 b10 b20 b35 e0 e21
    omega
  have q := r.a26
  have t := r.a29
  clear * - q t e34 e37 b36 b29
  omega

theorem error_floor {p : Routes n} (hn : 1 ≤ n)
    (h : ∀ a, |whole p a - ref n a| ≤ D n - 6) : False := by
  have box (e : Arc n) :
      ref n e - (D n - 6) ≤ whole p e ∧ whole p e ≤ ref n e + (D n - 6) := by
    have := abs_le.mp (h e)
    omega
  have full := forced_price (whole_balance p) (chunk_of_path p) (by
    intro e
    have := box e
    omega)
  obtain ⟨r,m,_⟩ := (balance _ _).mpr (whole_balance p)
  let i : Fin n := ⟨0, hn⟩
  have m0 := m i
  have first : i.castSucc = 0 := rfl
  have eq : gap i.castSucc = D n - 19 := by rw [first]; simp [gap,D]; omega
  rw [first,prev_zero,edgeP] at m0
  have small := single (chunk_of_path p) box
  apply no_tight (minD n) m0 (fun e => chunk_of_path p (.inr (.inl (i,e)))) _
    (totalP r full)
  · exact (small (.inl 17) (by change _ ≤ D n - 1 ∧ D n - 1 ≤ _; omega)).1
  · exact (small (.inl 19) (by change _ ≤ D n - 1 ∧ D n - 1 ≤ _; omega)).1
  · exact (small (.inl 21) (by change _ ≤ D n - 1 ∧ D n - 1 ≤ _; omega)).1
  rw [← eq]
  exact fun e => box (.inr (.inl (i,e)))


theorem integral_error (p : Routes n) (a : Arc n) :
    |load p a - x n a| = (|whole p a - ref n a| : ℤ) := by
  rw [← cast_whole,x]
  push_cast
  rfl

theorem unpriced_floor (hn : 1 ≤ n) (p : Routes n) :
    ∃ a, (n:ℝ) + 16 ≤ |load p a - x n a| := by
  by_contra! h
  apply error_floor (p:=p) hn
  intro a
  have he := h a
  rw [integral_error] at he
  have hi : |whole p a - ref n a| < (n:ℤ) + 16 := by exact_mod_cast he
  unfold D
  omega

open EstablishedBounds

theorem cheaper_floor (p : Routes n) (cheap : cost price (load p) < (n:ℝ) + 21) :
    ∃ a, (n:ℝ) + 22 ≤ |load p a - x n a| := by
  by_contra! h
  apply cheap.ne
  apply full_price p
  intro a
  have he := h a
  rw [integral_error] at he
  have hi : |whole p a - ref n a| < (n:ℤ) + 22 := by exact_mod_cast he
  rw [integral_error,largest]
  exact Int.cast_le.mpr (by unfold D; omega)

end Msverify.Unbounded
