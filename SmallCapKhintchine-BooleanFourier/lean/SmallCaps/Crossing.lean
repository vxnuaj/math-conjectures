import SmallCaps.LowerCaps

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

theorem cube_exponential (d : Vec n) (t : ℝ) :
    E (fun x => exp (t*lin d x)) ≤ exp (t^2*normSq d/2) := by
  have h := QI.sharp_real (fun i => t*d i) d 0 0
  simpa [lin,normSq,mul_pow,mul_assoc,mul_sum,QI.diss] using h

theorem walk_exponential (n : ℕ) (t : ℝ) :
    E (fun x => exp (t*Y n x)) ≤ exp (t^2/2) := by
  by_cases hn : 0 < n
  · let w : Vec n := fun _ => (√(n:ℝ))⁻¹
    have hu : normSq w = 1 := by
      simp [w,normSq,inv_pow,sq_sqrt,Nat.ne_of_gt hn]
    have he (x : Cube n) : lin w x = Y n x := by simp [lin,w,← mul_sum,Y,walk]
    simpa only [he,hu,mul_one] using cube_exponential w t
  have hz : n = 0 := by omega
  subst n
  simp only [Y,Nat.cast_zero,sqrt_zero,inv_zero,zero_mul,mul_zero,exp_zero,E_const]
  exact one_le_exp (by positivity)

theorem block_far (ho : Odd s.card) (d : Vec n) (x : Cube n) :
    |block s d x| = 1 ∨ 3 ≤ |block s d x| := by
  obtain ⟨l,hl⟩ := block_parity s d x
  obtain ⟨j,hj⟩ := ho
  rw [hl,hj]
  push_cast
  rcases lt_trichotomy j l with h|h|h
  · by_cases hh : l=j+1
    · left; rw [hh]; push_cast; rw [show 2*((j:ℝ)+1)-(2*j+1) = 1 by ring,abs_one]
    have h' : (j:ℝ)+2 ≤ l := by exact_mod_cast (show j+2 ≤ l by omega)
    exact Or.inr ((by linarith : (3:ℝ) ≤ 2*l-(2*j+1)).trans (le_abs_self _))
  · left; rw [h,show 2*(l:ℝ)-(2*l+1) = -1 by ring,abs_neg,abs_one]
  have h' : (l:ℝ)+1 ≤ j := by exact_mod_cast h
  exact Or.inr ((by linarith : (3:ℝ) ≤ -(2*l-(2*j+1))).trans (neg_le_abs _))

theorem sg_cross (h : sg (t*a+b) ≠ sg a) : t*|a| ≤ |b| := by
  unfold sg at h
  split at h <;> split at h <;> try contradiction
  · next h₁ h₂ => rw [abs_of_neg (lt_of_not_ge h₂)]; linarith only [h₁,le_abs_self b]
  next h₁ h₂ => rw [abs_of_nonneg h₂]; linarith only [h₁,neg_le_abs b]

theorem cross_weight (ht : 0 < t) (ha : |a|=1 ∨ 3 ≤ |a|) (hk : |a| ≤ k) (b : ℝ) :
    |a| * |sg (t*a+b)-sg a| ≤ |sg (t*a+b)-sg a|+
      (2*k*exp (-(6*t^2)))*(exp (2*t*b)+exp (-(2*t)*b)) := by
  rcases ha with ha|ha
  · rw [ha,one_mul]; exact le_add_of_nonneg_right (by positivity)
  by_cases h : sg (t*a+b) = sg a
  · rw [h,sub_self,abs_zero,mul_zero]; positivity
  have h₁ : 3*t ≤ |b| := by
    linarith only [sg_cross h,mul_le_mul_of_nonneg_left ha ht.le]
  have h₂ : 1 ≤ exp (-(6*t^2))*(exp (2*t*b)+exp (-(2*t)*b)) := by
    rw [mul_add,← exp_add,← exp_add]
    rcases le_total 0 b with hb|hb
    · rw [abs_of_nonneg hb] at h₁
      exact (one_le_exp (by linarith only [mul_le_mul_of_nonneg_right h₁ ht.le] :
        0 ≤ -(6*t^2)+2*t*b)).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [abs_of_nonpos hb] at h₁
    exact (one_le_exp (by linarith only [mul_le_mul_of_nonneg_right h₁ ht.le] :
        0 ≤ -(6*t^2)+ -(2*t)*b)).trans (le_add_of_nonneg_left (exp_pos _).le)
  have h₃ : |sg (t*a+b)-sg a| ≤ 2 := (abs_sub _ _).trans (by
    linarith only [sg_bound (t*a+b),sg_bound a])
  linarith only [mul_le_mul hk h₃ (abs_nonneg _) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),abs_nonneg (sg (t*a+b)-sg a)]


def headSet (k n : ℕ) := univ.image (Fin.castAdd n : Fin k → Fin (k+n))
def headBlock (k n : ℕ) := block (headSet k n) (fun _ => 1)
def headVote (k n : ℕ) := fun x => sg (headBlock k n x)

theorem head_card (k n : ℕ) : (headSet k n).card = k := by
  simp [headSet,card_image_of_injective _ (Fin.castAdd_injective _ _)]

theorem head_eq (k n : ℕ) (x : Cube (k+n)) :
    headBlock k n x = lin (hybrid k n 1 0) x := by
  rw [headBlock,block,headSet,sum_image (Fin.castAdd_injective _ _).injOn,
    lin,Fin.sum_univ_add]
  simp [hybrid,sg]

theorem head_append (x : Cube k) (y : Cube n) :
    headBlock k n (Fin.append x y) = walk x := by rw [head_eq,hybrid_lin]; ring

theorem head_active (k n : ℕ) (t : ℝ) :
    E (fun x => threshold k n t x * headBlock k n x) = active k n t := by
  simp_rw [head_eq]
  rw [support_identity,Fin.sum_univ_add]
  simp [hybrid,active]

theorem head_mean (ho : Odd k) (n : ℕ) :
    E (fun x => |headBlock k n x|) = k*u k := by
  rw [split_cube]
  simp only [head_append,E_const,walk_mean ho]

theorem head_cost (ho : Odd k) (n : ℕ) (t : ℝ) :
    E (fun x => |headBlock k n x| * |threshold k n t x-headVote k n x|) =
      k*u k - active k n t := by
  simp_rw [headVote,voteCost_point (threshold_bool k n t _).le,sub_mul,sg_mul]
  rw [E_sub,head_mean ho,head_active]

theorem head_wrong (ho : Odd k) (n : ℕ) (ht : 0 < t) :
    k*u k - active k n t ≤
      E (fun x => |threshold k n t x-headVote k n x|)+4*k*exp (-4*t^2) := by
  rw [← head_cost ho,split_cube,split_cube (m:=k) (n:=n)
    (fun x => |threshold k n t x-headVote k n x|),← E_const k (4*k*exp (-4*t^2)),← E_add]
  apply E_le
  intro x
  have hx : |walk x| ≤ (k:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp [show ∀ i, |X x i|=1 by intro i; unfold X; split <;> simp]
  have he : |walk x|=1 ∨ 3 ≤ |walk x| := by
    rw [walk_eq]
    exact block_far (by simpa) _ _
  simp only [headVote,threshold,hybrid_lin,head_append,one_mul]
  apply (E_le fun y : Cube n => cross_weight ht he hx (Y n y)).trans
  rw [E_add,E_mul,E_add]
  apply add_le_add_right
  have h₁ := walk_exponential n (2*t)
  have h₂ := walk_exponential n (-(2*t))
  rw [neg_sq] at h₂
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity :
    0 ≤ 2*k*exp (-(6*t^2)))).trans
  rw [mul_add,mul_assoc,mul_assoc,← exp_add,show -(6*t^2)+(2*t)^2/2 = -4*t^2 by ring]
  linarith

end SmallCaps

