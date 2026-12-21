import SplitCondition

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Bisection
variable {n r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r} {a : Param n}

def totalMean (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (a : Param n) (g : Vec n → ℝ) :=
  (∑ t ∈ totals A l u b, g t * tilt h.doubled a t) /
    part A h.doubled (l+l) (u+u) (b+b) a

def loss (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (a : Param n) :=
  totalMean h A b a (fun t => -log (output h A t b))

def entropy (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (a : Param n) :=
  totalMean h A b a (fun t => Info.H (splitSet l u t) (half h t) A.mulVec)

variable (h : SupportBox p l u)
include h

theorem reweight (A : Mat r n) (b : Vec r) (d : Param n) :
    ∑ t ∈ totals A l u b, output h A t b * tilt h.doubled d t =
      part A p l u b d ^ 2 := by
  rw [byOutput]
  apply sum_congr rfl
  intro t ht
  rw [outEq,factor,← mul_assoc,div_mul_cancel₀ _ (h.doubleBox.jointPos (mem_filter.mp ht).1).ne']

theorem logRatio (tu : A.IsTotallyUnimodular) {t : Vec n} (ht : t ∈ totals A l u b)
    (a d : Param n) :
    log (tilt h.doubled a t) - log (output h A t b * tilt h.doubled d t) =
    -log (output h A t b) - diffTilt p a d t := by
  have y := h.doubleBox.jointPos (mem_filter.mp ht).1
  rw [factor,factor,factor2,factor2,log_mul (centralPos h tu ht).ne' (mul_pos y (exp_pos _)).ne',
    log_mul y.ne' (exp_pos _).ne',log_mul y.ne' (exp_pos _).ne']
  simp only [log_exp,diffTilt,sub_dotProduct]
  ring

theorem logCompare (tu : A.IsTotallyUnimodular) (a d : Param n)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t) :
    let z := part A h.doubled (l+l) (u+u) (b+b) a
    z * (log z - log (part A p l u b d ^ 2)) ≤
    ∑ t ∈ totals A l u b, -log (output h A t b) * tilt h.doubled a t := by
  have v (t) (ht : t ∈ totals A l u b) :
      0 < output h A t b * tilt h.doubled d t :=
    mul_pos (centralPos h tu ht) (mul_pos (h.doubleBox.jointPos (mem_filter.mp ht).1) (exp_pos _))
  have e := Info.logSum (totals A l u b) (tilt h.doubled a)
    (fun t => output h A t b * tilt h.doubled d t)
    (fun _ _ => mul_nonneg (nn _ _) (exp_pos _).le) (fun _ ht => (v _ ht).le)
    (fun _ ht _ => v _ ht)
  rw [reweight] at e
  refine e.trans_eq ?_
  have c := h.tiltCancel m d
  rw [h.pairMoment A b a (diffTilt p a d)] at c
  rw [← sub_zero (∑ t ∈ totals A l u b, -log (output h A t b) * tilt h.doubled a t),
    ← c,totals,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  rw [logRatio h tu ht]
  ring

theorem chain (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (d : Param n) :
    2 * -log (part A p l u b d) ≤
      -log (part A h.doubled (l+l) (u+u) (b+b) a) + loss h A b a ∧
    loss h A b a ≤ entropy h A b a := by
  have z := h.doubleBox.partPos tu (h.doubleCentral hb) a
  constructor
  · have e := logCompare h tu a d m
    dsimp only at e
    rw [log_pow,Nat.cast_ofNat,mul_comm] at e
    have s := (le_div_iff₀ z).mpr e
    unfold loss totalMean
    linarith
  exact div_le_div_of_nonneg_right (sum_le_sum (fun t ht =>
    mul_le_mul_of_nonneg_right (surprise h tu ht) (mul_nonneg (nn _ _) (exp_pos _).le))) z.le

end Mass.Bisection
