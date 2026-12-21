import EvenKhintchine.SliceProducts

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def ray0 (u : ℕ → ℝ) :=
  -u 10 + u 4 + 4*u 5 + 5*u 6 - 5*u 8 - 4*u 9

theorem ray0_nn (hw : Normal w) : 0 ≤ ray0 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^8*w j^2) +
      (4)*(w i^7*w j^2) +
      (6)*(w i^6*w j^2) +
      (4)*(w i^5*w j^2) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1+w i)^4*w j^2 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray0
  convert! h using 1
  ring

def ray1 (u : ℕ → ℝ) :=
  u 10 + u 6 - 4*u 7 + 6*u 8 - 4*u 9

theorem ray1_nn (hw : Normal w) : 0 ≤ ray1 (sums w) := by
  have h : 0 ≤ z1 (fun i => (1)*(w i^10) +
      ((-4))*(w i^9) +
      (6)*(w i^8) +
      ((-4))*(w i^7) +
      (1)*(w i^6)) := by
    apply z1_nn
    intro i
    suffices 0 ≤ w i^6*(1-w i)^4 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z1_add,z1_mul,z1_mon,d1] at h
  unfold ray1
  convert! h using 1
  ring

def ray2 (u : ℕ → ℝ) :=
  -u 10 + u 4 - 4*u 5 + 5*u 6 - 5*u 8 + 4*u 9

theorem ray2_nn (hw : Normal w) : 0 ≤ ray2 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^8*w j^2) +
      ((-4))*(w i^7*w j^2) +
      (6)*(w i^6*w j^2) +
      ((-4))*(w i^5*w j^2) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1-w i)^4*w j^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray2
  convert! h using 1
  ring

def ray3 (u : ℕ → ℝ) :=
  -u 10 - 6*u 3 + 14*u 4 - 14*u 5 + 14*u 7 - 14*u 8 + 6*u 9 + 1

theorem ray3_nn (hw : Normal w) : 0 ≤ ray3 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^8*w j^2) +
      ((-6))*(w i^7*w j^2) +
      (15)*(w i^6*w j^2) +
      ((-20))*(w i^5*w j^2) +
      (15)*(w i^4*w j^2) +
      ((-6))*(w i^3*w j^2) +
      (1)*(w i^2*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^2*(1-w i)^6*w j^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray3
  convert! h using 1
  ring

def ray4 (u : ℕ → ℝ) :=
  2*u 10 + 2*u 3^3 + u 3^2*u 4 + 5*u 3^2 - 2*u 3*u 4 - 10*u 3*u 5 - 8*u 3*u 6 - 2*u 3*u 7 +
    4*u 3 - u 4^2 - 2*u 4*u 5 - u 4*u 6 - 2*u 4 - 8*u 5 - 5*u 6 + 6*u 7 + 12*u 8 + 8*u 9 + 1

theorem ray4_nn (hw : Normal w) : 0 ≤ ray4 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^4*w j^3*w k^3) +
      (1)*(w i^4*w j^3*w k^2) +
      (1)*(w i^4*w j^2*w k^3) +
      (1)*(w i^4*w j^2*w k^2) +
      (2)*(w i^3*w j^3*w k^3) +
      (2)*(w i^3*w j^3*w k^2) +
      (2)*(w i^3*w j^2*w k^3) +
      (2)*(w i^3*w j^2*w k^2) +
      (1)*(w i^2*w j^3*w k^3) +
      (1)*(w i^2*w j^3*w k^2) +
      (1)*(w i^2*w j^2*w k^3) +
      (1)*(w i^2*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*(1+w i)^2*w j^2*(1+w j)^1*w k^2*(1+w k)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    have hk : 0 ≤ 1+w k := by linarith [(hw.radius k).1,(hw.radius k).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray4
  convert! h using 1
  ring

def ray5 (u : ℕ → ℝ) :=
  -2*u 10 + 2*u 3^3 - u 3^2*u 4 - u 3^2 + 2*u 3*u 4 + 2*u 3*u 5 - 6*u 3*u 6 + 2*u 3*u 7 -
    2*u 3 - u 4^2 + u 4*u 6 - 2*u 4 + 4*u 5 + u 6 - 4*u 7 + 4*u 9 + 1

theorem ray5_nn (hw : Normal w) : 0 ≤ ray5 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => ((-1))*(w i^4*w j^3*w k^3) +
      (1)*(w i^4*w j^3*w k^2) +
      ((-1))*(w i^4*w j^2*w k^3) +
      (1)*(w i^4*w j^2*w k^2) +
      (2)*(w i^3*w j^3*w k^3) +
      ((-2))*(w i^3*w j^3*w k^2) +
      (2)*(w i^3*w j^2*w k^3) +
      ((-2))*(w i^3*w j^2*w k^2) +
      ((-1))*(w i^2*w j^3*w k^3) +
      (1)*(w i^2*w j^3*w k^2) +
      ((-1))*(w i^2*w j^2*w k^3) +
      (1)*(w i^2*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*(1-w i)^2*w j^2*(1+w j)^1*w k^2*(1-w k)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    have hk : 0 ≤ 1-w k := by linarith [(hw.radius k).1,(hw.radius k).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray5
  convert! h using 1
  ring

def ray6 (u : ℕ → ℝ) :=
  -6*u 10 + 6*u 3*u 4 - 4*u 3*u 6 - 2*u 3 - 6*u 4*u 5 + 5*u 4*u 6 - 5*u 4 + 6*u 5 + 5*u 6 -
    12*u 7 + 12*u 9 + 1

theorem ray6_nn (hw : Normal w) : 0 ≤ ray6 (sums w) := by
  have h : 0 ≤ z4 (fun i j k l => (1)*(w i^4*w j^2*w k^2*w l^2) +
      ((-2))*(w i^3*w j^2*w k^2*w l^2) +
      (1)*(w i^2*w j^2*w k^2*w l^2)) := by
    apply z4_nn
    intro i j k l _ _ _ _ _ _
    suffices 0 ≤ w i^2*(1-w i)^2*w j^2*w k^2*w l^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z4_add,z4_mul,z4_mon,d4,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray6
  convert! h using 1
  ring

def ray7 (u : ℕ → ℝ) :=
  -6*u 10 - 6*u 3*u 4 + 4*u 3*u 6 + 2*u 3 + 6*u 4*u 5 + 5*u 4*u 6 - 5*u 4 - 6*u 5 + 5*u 6 +
    12*u 7 - 12*u 9 + 1

theorem ray7_nn (hw : Normal w) : 0 ≤ ray7 (sums w) := by
  have h : 0 ≤ z4 (fun i j k l => (1)*(w i^4*w j^2*w k^2*w l^2) +
      (2)*(w i^3*w j^2*w k^2*w l^2) +
      (1)*(w i^2*w j^2*w k^2*w l^2)) := by
    apply z4_nn
    intro i j k l _ _ _ _ _ _
    suffices 0 ≤ w i^2*(1+w i)^2*w j^2*w k^2*w l^2 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    positivity
  simp only [z4_add,z4_mul,z4_mon,d4,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray7
  convert! h using 1
  ring

def ray8 (u : ℕ → ℝ) :=
  -6*u 10 - u 3^2*u 4 + u 3^2 + 6*u 3*u 4 - 4*u 3*u 5 - 4*u 3*u 6 + 4*u 3*u 7 - 2*u 3 + 3*u
    4^2 - 6*u 4*u 5 + u 4*u 6 - 6*u 4 + 2*u 5^2 + 6*u 5 + 7*u 6 - 12*u 7 - 2*u 8 + 12*u 9 + 1

theorem ray8_nn (hw : Normal w) : 0 ≤ ray8 (sums w) := by
  have h : 0 ≤ z4 (fun i j k l => (1)*(w i^3*w j^3*w k^2*w l^2) +
      ((-1))*(w i^3*w j^2*w k^2*w l^2) +
      ((-1))*(w i^2*w j^3*w k^2*w l^2) +
      (1)*(w i^2*w j^2*w k^2*w l^2)) := by
    apply z4_nn
    intro i j k l _ _ _ _ _ _
    suffices 0 ≤ w i^2*(1-w i)^1*w j^2*(1-w j)^1*w k^2*w l^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z4_add,z4_mul,z4_mon,d4,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray8
  convert! h using 1
  ring

def ray9 (u : ℕ → ℝ) :=
  -u 10 + 4*u 3*u 4 + 6*u 4^2 + 4*u 4*u 5 + u 4*u 6 + u 4 - u 6 - 4*u 7 - 6*u 8 - 4*u 9

theorem ray9_nn (hw : Normal w) : 0 ≤ ray9 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^4*w j^6) +
      (4)*(w i^4*w j^5) +
      (6)*(w i^4*w j^4) +
      (4)*(w i^4*w j^3) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*w j^2*(1+w j)^4 by convert! this using 1;ring
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray9
  convert! h using 1
  ring

def ray10 (u : ℕ → ℝ) :=
  -u 10 - 4*u 3*u 4 + 6*u 4^2 - 4*u 4*u 5 + u 4*u 6 + u 4 - u 6 + 4*u 7 - 6*u 8 + 4*u 9

theorem ray10_nn (hw : Normal w) : 0 ≤ ray10 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^4*w j^6) +
      ((-4))*(w i^4*w j^5) +
      (6)*(w i^4*w j^4) +
      ((-4))*(w i^4*w j^3) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*w j^2*(1-w j)^4 by convert! this using 1;ring
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray10
  convert! h using 1
  ring

def ray11 (u : ℕ → ℝ) :=
  -u 10 - 2*u 3*u 4 - 4*u 3*u 5 - 2*u 3*u 6 + u 4^2 + 2*u 4*u 5 + u 4*u 6 + u 4 + 2*u 5 +
    2*u 8

theorem ray11_nn (hw : Normal w) : 0 ≤ ray11 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^6*w j^4) +
      ((-2))*(w i^6*w j^3) +
      (1)*(w i^6*w j^2) +
      (2)*(w i^5*w j^4) +
      ((-4))*(w i^5*w j^3) +
      (2)*(w i^5*w j^2) +
      (1)*(w i^4*w j^4) +
      ((-2))*(w i^4*w j^3) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1+w i)^2*w j^2*(1-w j)^2 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray11
  convert! h using 1
  ring

def ray12 (u : ℕ → ℝ) :=
  -u 10 + 2*u 3*u 4 - 4*u 3*u 5 + 2*u 3*u 6 + u 4^2 - 2*u 4*u 5 + u 4*u 6 + u 4 - 2*u 5 +
    2*u 8

theorem ray12_nn (hw : Normal w) : 0 ≤ ray12 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^6*w j^4) +
      (2)*(w i^6*w j^3) +
      (1)*(w i^6*w j^2) +
      ((-2))*(w i^5*w j^4) +
      ((-4))*(w i^5*w j^3) +
      ((-2))*(w i^5*w j^2) +
      (1)*(w i^4*w j^4) +
      (2)*(w i^4*w j^3) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1-w i)^2*w j^2*(1+w j)^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray12
  convert! h using 1
  ring

def ray13 (u : ℕ → ℝ) :=
  -u 10 + u 3*u 4 + 3*u 3*u 5 + 3*u 3*u 6 + u 3*u 7 + u 4 + 3*u 5 + 2*u 6 - 3*u 7 - 6*u 8 -
    4*u 9

theorem ray13_nn (hw : Normal w) : 0 ≤ ray13 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^7*w j^3) +
      (1)*(w i^7*w j^2) +
      (3)*(w i^6*w j^3) +
      (3)*(w i^6*w j^2) +
      (3)*(w i^5*w j^3) +
      (3)*(w i^5*w j^2) +
      (1)*(w i^4*w j^3) +
      (1)*(w i^4*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1+w i)^3*w j^2*(1+w j)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray13
  convert! h using 1
  ring

def ray14 (u : ℕ → ℝ) :=
  -4*u 10 + 3*u 4*u 6 + u 8

theorem ray14_nn (hw : Normal w) : 0 ≤ ray14 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^8*w j^2) +
      (2)*(w i^6*w j^4) +
      (1)*(w i^4*w j^6)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*w j^2*(w j^2+w i^2)^2 by convert! this using 1;ring
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray14
  convert! h using 1
  ring

def ray15 (u : ℕ → ℝ) :=
  -2*u 4^2 + 2*u 4*u 6 + 2*u 6 - 2*u 8

theorem ray15_nn (hw : Normal w) : 0 ≤ ray15 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => (1)*(w i^2*w j^6*w k^2) +
      ((-2))*(w i^2*w j^4*w k^4) +
      (1)*(w i^2*w j^2*w k^6)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^2*w j^2*w k^2*(w k^2-w j^2)^2 by convert! this using 1;ring
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray15
  convert! h using 1
  ring

def ray16 (u : ℕ → ℝ) :=
  -u 10 - u 3*u 6 + u 3*u 7 + u 6 - u 7 - u 8 + 2*u 9

theorem ray16_nn (hw : Normal w) : 0 ≤ ray16 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^7*w j^3) +
      ((-1))*(w i^7*w j^2) +
      ((-1))*(w i^6*w j^3) +
      (1)*(w i^6*w j^2)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^6*(1-w i)^1*w j^2*(1-w j)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray16
  convert! h using 1
  ring

def ray17 (u : ℕ → ℝ) :=
  -u 10 + u 4^2 + 2*u 4*u 5 + u 5^2 - u 8 - 2*u 9

theorem ray17_nn (hw : Normal w) : 0 ≤ ray17 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^5*w j^5) +
      (1)*(w i^5*w j^4) +
      (1)*(w i^4*w j^5) +
      (1)*(w i^4*w j^4)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1+w i)^1*w j^4*(1+w j)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd] at h
  unfold ray17
  convert! h using 1
  ring

def ray18 (u : ℕ → ℝ) :=
  -u 10 + u 4^2 - 2*u 4*u 5 + u 5^2 - u 8 + 2*u 9

theorem ray18_nn (hw : Normal w) : 0 ≤ ray18 (sums w) := by
  have h : 0 ≤ z2 (fun i j => (1)*(w i^5*w j^5) +
      ((-1))*(w i^5*w j^4) +
      ((-1))*(w i^4*w j^5) +
      (1)*(w i^4*w j^4)) := by
    apply z2_nn
    intro i j _
    suffices 0 ≤ w i^4*(1-w i)^1*w j^4*(1-w j)^1 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1-w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd] at h
  unfold ray18
  convert! h using 1
  ring

def ray19 (u : ℕ → ℝ) :=
  -2*u 10 - u 3^2*u 4 + 2*u 3*u 7 - u 4^2 + u 4*u 6 + u 4 - 2*u 6 + 2*u 8

theorem ray19_nn (hw : Normal w) : 0 ≤ ray19 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => ((-1))*(w i^4*w j^3*w k^3) +
      (1)*(w i^4*w j^3*w k^2) +
      ((-1))*(w i^4*w j^2*w k^3) +
      (1)*(w i^4*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^4*w j^2*(1+w j)^1*w k^2*(1-w k)^1 by convert! this using 1;ring
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    have hk : 0 ≤ 1-w k := by linarith [(hw.radius k).1,(hw.radius k).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray19
  convert! h using 1
  ring

def ray20 (u : ℕ → ℝ) :=
  -2*u 10 + u 3*u 4 - u 3*u 5 - u 3*u 6 + u 3*u 7 - u 4^2 + u 4 + u 5^2 - u 5 - 2*u 6 + u 7
    + 3*u 8

theorem ray20_nn (hw : Normal w) : 0 ≤ ray20 (sums w) := by
  have h : 0 ≤ z3 (fun i j k => ((-1))*(w i^5*w j^3*w k^2) +
      ((-1))*(w i^5*w j^2*w k^2) +
      (1)*(w i^4*w j^3*w k^2) +
      (1)*(w i^4*w j^2*w k^2)) := by
    apply z3_nn
    intro i j k _ _ _
    suffices 0 ≤ w i^4*(1-w i)^1*w j^2*(1+w j)^1*w k^2 by convert! this using 1;ring
    have hi : 0 ≤ 1-w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z3_add,z3_mul,z3_mon,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray20
  convert! h using 1
  ring

def ray21 (u : ℕ → ℝ) :=
  -6*u 10 - u 3^2*u 4 + u 3^2 - 6*u 3*u 4 - 4*u 3*u 5 + 4*u 3*u 6 + 4*u 3*u 7 + 2*u 3 + 3*u
    4^2 + 6*u 4*u 5 + u 4*u 6 - 6*u 4 + 2*u 5^2 - 6*u 5 + 7*u 6 + 12*u 7 - 2*u 8 - 12*u 9 + 1

theorem ray21_nn (hw : Normal w) : 0 ≤ ray21 (sums w) := by
  have h : 0 ≤ z4 (fun i j k l => (1)*(w i^3*w j^3*w k^2*w l^2) +
      (1)*(w i^3*w j^2*w k^2*w l^2) +
      (1)*(w i^2*w j^3*w k^2*w l^2) +
      (1)*(w i^2*w j^2*w k^2*w l^2)) := by
    apply z4_nn
    intro i j k l _ _ _ _ _ _
    suffices 0 ≤ w i^2*(1+w i)^1*w j^2*(1+w j)^1*w k^2*w l^2 by convert! this using 1;ring
    have hi : 0 ≤ 1+w i := by linarith [(hw.radius i).1,(hw.radius i).2]
    have hj : 0 ≤ 1+w j := by linarith [(hw.radius j).1,(hw.radius j).2]
    positivity
  simp only [z4_add,z4_mul,z4_mon,d4,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray21
  convert! h using 1
  ring

def ray22 (u : ℕ → ℝ) :=
  -6*u 10 - 3*u 4^2 + 5*u 4*u 6 + u 4 - 3*u 6 + 6*u 8

theorem ray22_nn (hw : Normal w) : 0 ≤ ray22 (sums w) := by
  have h : 0 ≤ z4 (fun i j k l => (1)*(w i^4*w j^2*w k^2*w l^2)) := by
    apply z4_nn
    intro i j k l _ _ _ _ _ _
    suffices 0 ≤ w i^4*w j^2*w k^2*w l^2 by convert! this using 1;ring
    positivity
  simp only [z4_mul,z4_mon,d4,d3,d2,d1,Nat.reduceAdd,hw.2] at h
  unfold ray22
  convert! h using 1
  ring


end EK.Slice
