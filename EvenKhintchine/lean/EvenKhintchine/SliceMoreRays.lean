import EvenKhintchine.SliceRays

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def ray23 (u : ℕ → ℝ) :=
  -u 10 + 9*u 3^2 - 18*u 3*u 4 + 6*u 3*u 5 - 6*u 3 + 9*u 4^2 - 6*u 4*u 5 + 5*u 4 + u 5^2 +
    4*u 5 - 15*u 6 + 20*u 7 - 15*u 8 + 6*u 9 + 1

theorem ray23_nn (hw : Normal w) : 0 ≤ ray23 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^5*w j^5) +
      ((-3))*(w i^5*w j^4) +
      (3)*(w i^5*w j^3) +
      ((-1))*(w i^5*w j^2) +
      ((-3))*(w i^4*w j^5) +
      (9)*(w i^4*w j^4) +
      ((-9))*(w i^4*w j^3) +
      (3)*(w i^4*w j^2) +
      (3)*(w i^3*w j^5) +
      ((-9))*(w i^3*w j^4) +
      (9)*(w i^3*w j^3) +
      ((-3))*(w i^3*w j^2) +
      ((-1))*(w i^2*w j^5) +
      (3)*(w i^2*w j^4) +
      ((-3))*(w i^2*w j^3) +
      (1)*(w i^2*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^2*(1-w i)^3*w j^2*(1-w j)^3 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray23
  convert! h using 1
  ring

def ray24 (u : ℕ → ℝ) :=
  -u 10 + 5*u 3^2 - 10*u 3*u 4 + 10*u 3*u 5 - 5*u 3*u 6 + u 3*u 7 - 6*u 3 + 9*u 4 - 4*u 5 -
    10*u 6 + 19*u 7 - 15*u 8 + 6*u 9 + 1

theorem ray24_nn (hw : Normal w) : 0 ≤ ray24 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^7*w j^3) +
      ((-1))*(w i^7*w j^2) +
      ((-5))*(w i^6*w j^3) +
      (5)*(w i^6*w j^2) +
      (10)*(w i^5*w j^3) +
      ((-10))*(w i^5*w j^2) +
      ((-10))*(w i^4*w j^3) +
      (10)*(w i^4*w j^2) +
      (5)*(w i^3*w j^3) +
      ((-5))*(w i^3*w j^2) +
      ((-1))*(w i^2*w j^3) +
      (1)*(w i^2*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^2*(1-w i)^5*w j^2*(1-w j)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray24
  convert! h using 1
  ring

def ray25 (u : ℕ → ℝ) :=
  3*u 3*u 4 - 3*u 3 - 3*u 4^2 + u 4*u 5 + 5*u 5 - 4*u 6 - 4*u 7 + 6*u 8 - 2*u 9 + 1

theorem ray25_nn (hw : Normal w) : 0 ≤ ray25 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => ((-1))*(w i^5*w j^2*w k^2) +
      (3)*(w i^4*w j^2*w k^2) +
      ((-3))*(w i^3*w j^2*w k^2) +
      (1)*(w i^2*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*(1-w i)^3*w j^2*w k^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray25
  convert! h using 1
  ring

def ray26 (u : ℕ → ℝ) :=
  2*u 10 + 3*u 3^2 + u 3*u 4 - 5*u 3*u 5 + 3*u 3*u 6 - u 3*u 7 - 4*u 3 - 3*u 4^2 + 4*u 4*u 5
    - u 5^2 + 7*u 5 - 7*u 6 - 3*u 7 + 11*u 8 - 8*u 9 + 1

theorem ray26_nn (hw : Normal w) : 0 ≤ ray26 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^5*w j^3*w k^2) +
      ((-1))*(w i^5*w j^2*w k^2) +
      ((-3))*(w i^4*w j^3*w k^2) +
      (3)*(w i^4*w j^2*w k^2) +
      (3)*(w i^3*w j^3*w k^2) +
      ((-3))*(w i^3*w j^2*w k^2) +
      ((-1))*(w i^2*w j^3*w k^2) +
      (1)*(w i^2*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*(1-w i)^3*w j^2*(1-w j)^1*w k^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray26
  convert! h using 1
  ring

def ray27 (u : ℕ → ℝ) :=
  -4*u 10 + 2*u 5^2 + 2*u 8

theorem ray27_nn (hw : Normal w) : 0 ≤ ray27 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^8*w j^2) +
      (2)*(w i^5*w j^5) +
      (1)*(w i^2*w j^8)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^2*w j^2*(w j^3+w i^3)^2 by convert! this using 1;ring
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray27
  convert! h using 1
  ring

def ray28 (u : ℕ → ℝ) :=
  8*u 10 + 2*u 4^2 - 6*u 4*u 6 + 2*u 6 - 6*u 8

theorem ray28_nn (hw : Normal w) : 0 ≤ ray28 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^2*w j^6*w k^2) +
      (2)*(w i^2*w j^4*w k^4) +
      (1)*(w i^2*w j^2*w k^6)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*w j^2*w k^2*(w k^2+w j^2)^2 by convert! this using 1;ring
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray28
  convert! h using 1
  ring

def ray29 (u : ℕ → ℝ) :=
  2*u 10 - 2*u 3*u 4 + 2*u 3*u 6 + 2*u 4*u 5 - 2*u 4*u 6 + u 4 - 2*u 6 + 2*u 7 + u 8 - 4*u 9

theorem ray29_nn (hw : Normal w) : 0 ≤ ray29 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^4*w j^4*w k^2) +
      ((-2))*(w i^4*w j^3*w k^2) +
      (1)*(w i^4*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^4*w j^2*(1-w j)^2*w k^2 by convert! this using 1;ring
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray29
  convert! h using 1
  ring

def ray30 (u : ℕ → ℝ) :=
  2*u 10 + u 3*u 4 + u 3*u 5 - u 3*u 6 - u 3*u 7 - u 4^2 - 2*u 4*u 5 + u 4 - u 5^2 + u 5 -
    2*u 6 - 3*u 7 + u 8 + 4*u 9

theorem ray30_nn (hw : Normal w) : 0 ≤ ray30 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^5*w j^3*w k^2) +
      (1)*(w i^5*w j^2*w k^2) +
      (1)*(w i^4*w j^3*w k^2) +
      (1)*(w i^4*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^4*(1+w i)^1*w j^2*(1+w j)^1*w k^2 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray30
  convert! h using 1
  ring


end EK.Slice
