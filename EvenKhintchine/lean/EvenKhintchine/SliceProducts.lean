import EvenKhintchine.SliceDistinct

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Finset
variable {n : ℕ}

theorem z1_add (f g : Fin n → ℝ) :
    z1 (fun i => f i+g i) = z1 f + z1 g := by
  simp only [z1,sum_add_distrib]

theorem z1_sub (f g : Fin n → ℝ) :
    z1 (fun i => f i-g i) = z1 f - z1 g := by
  simp only [z1,sum_sub_distrib]

theorem z1_mul (C : ℝ) (f : Fin n → ℝ) :
    z1 (fun i => C*f i) = C*z1 f := by
  simp only [z1,← mul_sum]

theorem z1_mulR (C : ℝ) (f : Fin n → ℝ) :
    z1 (fun i => f i*C) = z1 f*C := by
  simp only [z1,← sum_mul]

def d1 (u : ℕ → ℝ) (a : ℕ) := u a

theorem z1_mon (w : Fin n → ℝ) (a : ℕ) :
    z1 (fun i => w i^a) = d1 (sums w) a := rfl

theorem z2_add (f g : Fin n → Fin n → ℝ) :
    z2 (fun i j => f i j+g i j) = z2 f + z2 g := by
  have hh (i : Fin n) : z1 (fun j => f i j+g i j)-(f i i+g i i) =
      (z1 (f i)-f i i)+(z1 (g i)-g i i) := by
    rw [z1_add]
    ring
  unfold z2
  simp only [hh]
  rw [z1_add]

theorem z2_sub (f g : Fin n → Fin n → ℝ) :
    z2 (fun i j => f i j-g i j) = z2 f - z2 g := by
  have hh (i : Fin n) : z1 (fun j => f i j-g i j)-(f i i-g i i) =
      (z1 (f i)-f i i)-(z1 (g i)-g i i) := by
    rw [z1_sub]
    ring
  unfold z2
  simp only [hh]
  rw [z1_sub]

theorem z2_mul (C : ℝ) (f : Fin n → Fin n → ℝ) :
    z2 (fun i j => C*f i j) = C*z2 f := by
  have hh (i : Fin n) : z1 (fun j => C*f i j)-(C*f i i) =
      C*(z1 (f i)-f i i) := by
    rw [z1_mul]
    ring
  unfold z2
  simp only [hh]
  rw [z1_mul]

theorem z2_mulR (C : ℝ) (f : Fin n → Fin n → ℝ) :
    z2 (fun i j => f i j*C) = z2 f*C := by
  have hh (i : Fin n) : z1 (fun j => f i j*C)-(f i i*C) =
      (z1 (f i)-f i i)*C := by
    rw [z1_mulR]
    ring
  unfold z2
  simp only [hh]
  rw [z1_mulR]

def d2 (u : ℕ → ℝ) (a b : ℕ) :=
  d1 u a*u b -
  d1 u (a+b)

theorem z2_mon (w : Fin n → ℝ) (a b : ℕ) :
    z2 (fun i j => w i^a*w j^b) = d2 (sums w) a b := by
  have hh (i : Fin n) : z1 (fun j => w i^a*w j^b) -
      w i^a*w i^b =
      w i^a*sums w b -
      w i^(a+b) := by
    rw [z1_mul,z1_mon,d1]
    simp only [pow_add]
  unfold z2
  simp only [hh,z1_sub,z1_mulR,z1_mon,d2]

theorem z3_add (f g : Fin n → Fin n → Fin n → ℝ) :
    z3 (fun i j k => f i j k+g i j k) = z3 f + z3 g := by
  have hh (i j : Fin n) : z1 (fun k => f i j k+g i j k)-(f i j i+g i j i)-(f i j j+g i j j) =
      (z1 (f i j)-f i j i-f i j j)+(z1 (g i j)-g i j i-g i j j) := by
    rw [z1_add]
    ring
  unfold z3
  simp only [hh,z2_add]

theorem z3_sub (f g : Fin n → Fin n → Fin n → ℝ) :
    z3 (fun i j k => f i j k-g i j k) = z3 f - z3 g := by
  have hh (i j : Fin n) : z1 (fun k => f i j k-g i j k)-(f i j i-g i j i)-(f i j j-g i j j) =
      (z1 (f i j)-f i j i-f i j j)-(z1 (g i j)-g i j i-g i j j) := by
    rw [z1_sub]
    ring
  unfold z3
  simp only [hh,z2_sub]

theorem z3_mul (C : ℝ) (f : Fin n → Fin n → Fin n → ℝ) :
    z3 (fun i j k => C*f i j k) = C*z3 f := by
  have hh (i j : Fin n) : z1 (fun k => C*f i j k)-(C*f i j i)-(C*f i j j) =
      C*(z1 (f i j)-f i j i-f i j j) := by
    rw [z1_mul]
    ring
  unfold z3
  simp only [hh,z2_mul]

theorem z3_mulR (C : ℝ) (f : Fin n → Fin n → Fin n → ℝ) :
    z3 (fun i j k => f i j k*C) = z3 f*C := by
  have hh (i j : Fin n) : z1 (fun k => f i j k*C)-(f i j i*C)-(f i j j*C) =
      (z1 (f i j)-f i j i-f i j j)*C := by
    rw [z1_mulR]
    ring
  unfold z3
  simp only [hh,z2_mulR]

def d3 (u : ℕ → ℝ) (a b c : ℕ) :=
  d2 u a b*u c -
  d2 u (a+c) b -
  d2 u a (b+c)

theorem z3_mon (w : Fin n → ℝ) (a b c : ℕ) :
    z3 (fun i j k => w i^a*w j^b*w k^c) = d3 (sums w) a b c := by
  have hh (i j : Fin n) : z1 (fun k => w i^a*w j^b*w k^c) -
      w i^a*w j^b*w i^c -
      w i^a*w j^b*w j^c =
      w i^a*w j^b*sums w c -
      w i^(a+c)*w j^b -
      w i^a*w j^(b+c) := by
    rw [z1_mul,z1_mon,d1]
    simp only [pow_add]
    ring
  unfold z3
  simp only [hh,z2_sub,z2_mulR,z2_mon,d3]

theorem z4_add (f g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    z4 (fun i j k l => f i j k l+g i j k l) = z4 f + z4 g := by
  have hh (i j k : Fin n) : z1 (fun l => f i j k l+g i j k l)-(f i j k i+g i j k i)-(f i j k j+g i j k j)-(f i j k k+g i j k k) =
      (z1 (f i j k)-f i j k i-f i j k j-f i j k k)+(z1 (g i j k)-g i j k i-g i j k j-g i j k k) := by
    rw [z1_add]
    ring
  unfold z4
  simp only [hh,z3_add]

theorem z4_sub (f g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    z4 (fun i j k l => f i j k l-g i j k l) = z4 f - z4 g := by
  have hh (i j k : Fin n) : z1 (fun l => f i j k l-g i j k l)-(f i j k i-g i j k i)-(f i j k j-g i j k j)-(f i j k k-g i j k k) =
      (z1 (f i j k)-f i j k i-f i j k j-f i j k k)-(z1 (g i j k)-g i j k i-g i j k j-g i j k k) := by
    rw [z1_sub]
    ring
  unfold z4
  simp only [hh,z3_sub]

theorem z4_mul (C : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    z4 (fun i j k l => C*f i j k l) = C*z4 f := by
  have hh (i j k : Fin n) : z1 (fun l => C*f i j k l)-(C*f i j k i)-(C*f i j k j)-(C*f i j k k) =
      C*(z1 (f i j k)-f i j k i-f i j k j-f i j k k) := by
    rw [z1_mul]
    ring
  unfold z4
  simp only [hh,z3_mul]

theorem z4_mulR (C : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    z4 (fun i j k l => f i j k l*C) = z4 f*C := by
  have hh (i j k : Fin n) : z1 (fun l => f i j k l*C)-(f i j k i*C)-(f i j k j*C)-(f i j k k*C) =
      (z1 (f i j k)-f i j k i-f i j k j-f i j k k)*C := by
    rw [z1_mulR]
    ring
  unfold z4
  simp only [hh,z3_mulR]

def d4 (u : ℕ → ℝ) (a b c d : ℕ) :=
  d3 u a b c*u d -
  d3 u (a+d) b c -
  d3 u a (b+d) c -
  d3 u a b (c+d)

theorem z4_mon (w : Fin n → ℝ) (a b c d : ℕ) :
    z4 (fun i j k l => w i^a*w j^b*w k^c*w l^d) = d4 (sums w) a b c d := by
  have hh (i j k : Fin n) : z1 (fun l => w i^a*w j^b*w k^c*w l^d) -
      w i^a*w j^b*w k^c*w i^d -
      w i^a*w j^b*w k^c*w j^d -
      w i^a*w j^b*w k^c*w k^d =
      w i^a*w j^b*w k^c*sums w d -
      w i^(a+d)*w j^b*w k^c -
      w i^a*w j^(b+d)*w k^c -
      w i^a*w j^b*w k^(c+d) := by
    rw [z1_mul,z1_mon,d1]
    simp only [pow_add]
    ring
  unfold z4
  simp only [hh,z3_sub,z3_mulR,z3_mon,d4]


end EK.Slice
