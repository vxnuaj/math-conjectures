/- Entering the extra section forces three full loads into the next part. -/
import Msverify.Counterexample.CascadeLocal

namespace Msverify.Cascade

open Node Label Front Edge Nine.Link Nine.Joint
open Nine (Link Joint)

def assign : Link → Arc
  | e0 => tip p0
  | e1 => tip p1
  | e2 => tip p2
  | e3 => tip p3
  | e4 => tip p4
  | e5 => tip p5
  | e6 => tip p6
  | e7 => tip p7
  | e8 => tip p8
  | e9 => tip p9
  | e10 => tip p10
  | e11 => tip p11
  | e12 => tip p12
  | e13 => tip p13
  | e14 => tip p14
  | e15 => tip p15
  | e16 => tip p16
  | e17 => tip p17
  | e18 => tip p18
  | e19 => tip p19
  | e20 => tip p20
  | e21 => tip p21
  | e22 => tip p22
  | e23 => tip p23
  | _ => tip p0

def light : Bool → ℝ
  | true => 50
  | false => 49

variable (p : Routes)

theorem first_stage (h : Below p) (h0 : load p (tip p0) = 66) :
    Stage (fun e => load p (assign e)) 54 := by
  have hj (j) : incidence (load p) (front j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  refine ⟨h0,neg_injective (sink_load p A),neg_injective (sink_load p B),
    neg_injective (sink_load p C),
    sub_eq_zero.mp (hj pm6),
    sub_eq_zero.mp (hj pa5),
    sub_eq_zero.mp (hj pa7),
    sub_eq_zero.mp (hj pa4),
    sub_eq_zero.mp (hj pm8),
    sub_eq_zero.mp (hj pm5),
    sub_eq_zero.mp (hj pm9),
    sub_eq_zero.mp (hj pm10),
    sub_eq_zero.mp (hj pa8),
    sub_eq_zero.mp (hj pm12),
    sub_eq_zero.mp (hj pa9),
    sub_eq_zero.mp (hj pa12),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h' := (abs_lt.mp (h (tip p8))).1
    change 0 < load p (tip p8)
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p9))).2
    change load p (tip p9) < 2*66 + 54
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p14))).1
    change 0 < load p (tip p14)
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p16))).2
    change load p (tip p16) < 66 + 54
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p17))).2
    change load p (tip p17) < 2*66
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p18))).2
    change load p (tip p18) < 2*66 + 54
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p21))).2
    change load p (tip p21) < 2*66
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p22))).2
    change load p (tip p22) < 2*66
    simp only [x,first] at h'
    linarith only [h']
  · have h' := (abs_lt.mp (h (tip p23))).2
    change load p (tip p23) < 2*66
    simp only [x,first] at h'
    linarith only [h']

theorem next_law (i : Bool) (j : Joint) : incidence (load p) (back i j) = 0 := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

set_option maxHeartbeats 600000 in
theorem next_stage (h : Below p) (i : Bool)
    (h0 : load p (arm i e0) = 66)
    (ha : load p (arm i e1) = 66)
    (hb : load p (arm i e2) = 66) :
    Stage (fun e => load p (arm i e)) (light i) := by
  have hc : load p (arm i e3) = light i := by
    cases i
    · exact neg_injective (sink_load p G)
    · exact neg_injective (sink_load p D)
  have hj := next_law p i
  refine ⟨h0,ha,hb,hc,
    sub_eq_zero.mp (hj m6),
    sub_eq_zero.mp (hj a5),
    sub_eq_zero.mp (hj a7),
    sub_eq_zero.mp (hj a4),
    sub_eq_zero.mp (hj m8),
    sub_eq_zero.mp (hj m5),
    sub_eq_zero.mp (hj m9),
    sub_eq_zero.mp (hj m10),
    sub_eq_zero.mp (hj a8),
    sub_eq_zero.mp (hj m12),
    sub_eq_zero.mp (hj a9),
    sub_eq_zero.mp (hj a12),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h' := (abs_lt.mp (h (arm i e8))).1
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e9))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e14))).1
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e16))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e17))).2
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e18))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e21))).2
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e22))).2
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e23))).2
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']

set_option maxHeartbeats 600000 in
theorem final_stage (h : Below p) (i : Bool) :
    Finish (fun e => load p (arm i e)) (light i) := by
  have hj := next_law p i
  refine ⟨
    sub_eq_zero.mp (hj m17),
    sub_eq_zero.mp (hj a11),
    sub_eq_zero.mp (hj m13),
    sub_eq_zero.mp (hj m14),
    sub_eq_zero.mp (hj a14),
    sub_eq_zero.mp (hj a13),
    sub_eq_zero.mp (hj m18),
    sub_eq_zero.mp (hj m15),
    sub_eq_zero.mp (hj m16),
    sub_eq_zero.mp (hj a15),?_,?_,?_,?_,?_,?_⟩
  · have h' := (abs_lt.mp (h (arm i e26))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e29))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e32))).1
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e33))).1
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e34))).2
    cases i <;> simp [x,second] at h' ⊢ <;>
      linarith only [h']
  · have h' := (abs_lt.mp (h (arm i e35))).2
    cases i <;> simp [x,second,light] at h' ⊢ <;>
      linarith only [h']

theorem bound : ∃ a, 67 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  have ht : load p (tip p0) + load p (arm false e0) = 66 :=
    neg_injective (sink_load p H)
  rcases binary p ht le_rfl with hz|hh
  · have h0 : load p (arm false e0) = 66 := by simpa [hz] using ht
    exact impossible p (arm false) (by norm_num [light])
      (next_stage p h false h0 (neg_injective (sink_load p E))
        (neg_injective (sink_load p F))) (final_stage p h false)
  obtain ⟨h12,_,h21,h23⟩ := forced p assign (by norm_num) (first_stage p h hh)
  have hj (j) : incidence (load p) (front j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have ha : load p (arm true e0) = 66 := (sub_eq_zero.mp (hj pm17)).symm.trans h12
  have hb : load p (arm true e1) = 66 := (sub_eq_zero.mp (hj pa14)).symm.trans h21
  have hc : load p (arm true e2) = 66 := (sub_eq_zero.mp (hj pa13)).symm.trans h23
  exact impossible p (arm true) (by norm_num [light])
    (next_stage p h true ha hb hc) (final_stage p h true)

end Msverify.Cascade
