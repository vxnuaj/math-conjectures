import SmallCaps.NearSigned

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

def testFive (t : ℝ) (i : Fin 5) := if i=0 then t else 1/2

def rowFive (t : ℝ) (i : Fin 5) := testFive t i / den 1 t

set_option maxHeartbeats 2000000 in
theorem override_form (x : Cube 5) :
    lin (testFive (3/2)) x ≠ 0 ∧
    overrideSign x = sg (lin (testFive (3/2)) x) := by
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;> cases h₃ : x 3 <;> cases h₄ : x 4 <;>
    norm_num [overrideSign,overrideBit,sg,lin,testFive,Fin.sum_univ_succ,show (Fin.succ (2:Fin 4))=3 by decide,
      show (Fin.succ (3:Fin 4))=4 by decide,show (Fin.succ (2:Fin 3))=3 by decide,X,h₀,h₁,h₂,h₃,h₄]

theorem override_good : Good overrideSign := by
  rw [show overrideSign = (fun x => sg (lin (testFive (3/2)) x)) from
    funext (fun x => (override_form x).2)]
  refine good_threshold (fun i => ?_) (fun x => (override_form x).1)
  unfold testFive
  split <;> norm_num

theorem good_five (hθ : 7/8 ≤ θ) : 53/64 ∈ GoodSet θ := by
  refine ⟨_,overrideSign,override_good,?_,?_⟩
  · intro i; rw [override_coeff]
    split <;> norm_num <;> linarith
  · simp only [W,normSq,override_coeff]
    norm_num [Fin.sum_univ_succ]

theorem rowFive_feasible (ht : 1/2 ≤ t) : unitCap (rowFive t) (beta 1 t) := by
  have hp := den_pos 1 t
  constructor
  · simp only [normSq,rowFive,div_pow,← sum_div]
    rw [div_eq_iff (by positivity),den_sq]
    norm_num [testFive,Fin.sum_univ_succ]
    ring
  intro i
  rw [rowFive,abs_div,abs_of_pos hp,beta]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold testFive
  split
  · exact le_of_eq (abs_of_pos (by linarith))
  norm_num
  exact ht

theorem rowFive_score (t : ℝ) :
    (t*(7/8)+1/4)/den 1 t ≤ moment (rowFive t) := by
  have h := support_le (rowFive t) (f:=overrideSign) (fun x => (override_good.1 x).le)
  apply le_trans _ h
  norm_num [rowFive,testFive,override_coeff,Fin.sum_univ_succ]
  exact le_of_eq (by ring)

theorem rowFive_beats_walk (ht : 3/2 ≤ t) :
    M 3 < (t*(7/8)+1/4)/den 1 t := by
  have hp := den_pos 1 t
  have he : M 3^2=3/4 := threeV
  have ht' : 0 < t := by linarith
  rw [← sq_lt_sq₀ (M_pos (by decide : 0 < 3)).le (by positivity),he,
    div_pow,lt_div_iff₀ (by positivity),den_sq,Nat.cast_one,one_mul]
  nlinarith

theorem corr_one (t : ℝ) : corr 1 t = response t := by
  have hw (x : Cube 1) : |walk x| = 1 := by
    simp only [walk,Fin.sum_univ_one,X]
    split <;> norm_num
  simp only [corr,hw,one_mul,mul_one,E_const]

theorem R_one (t : ℝ) : R 1 t=2*φ t := by
  have hp (x : Cube 1) : φ (t*walk x) = φ t := by
    have hh : walk x ^ 2 = 1 := by
      simp only [walk,Fin.sum_univ_one,X]
      split <;> norm_num
    simp [φ,mul_pow,hh]
  simp only [R,hp,E_const]

theorem density_le (ht : 1 ≤ t) :
    φ t ≤ 1/((271828/100000)*(t^2/2)*(5/2)) := by
  have hx : 271828/100000*(t^2/2) ≤ exp (t^2/2) := by
    have hp := mul_le_mul_of_nonneg_right
      (show 271828/100000 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos (t^2/2-1)).le
    rw [← exp_add,show 1+(t^2/2-1)=t^2/2 by ring] at hp
    linarith only [hp,add_one_le_exp (t^2/2-1)]
  have hu : (5:ℝ)/2 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have hp : 0 < t := by linarith
  rw [φ,neg_div,exp_neg,← one_div,← div_mul_eq_div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hx hu (by norm_num) (exp_pos _).le)

theorem left_test : (3/2)*corr 1 (3/2)+R 1 (3/2) < (3/2)*(7/8)+1/4 := by
  rw [corr_one,R_one]
  have h := mills_lower (3/2) (by norm_num)
  norm_num [millsTest] at h
  linarith only [h,density_le (show (1:ℝ) ≤ 3/2 by norm_num)]

theorem right_test : (8/5)*corr 1 (8/5)+R 1 (8/5) < (8/5)*(7/8)+1/4 := by
  rw [corr_one,R_one]
  have h := mills_lower (8/5) (by norm_num)
  norm_num [millsTest] at h
  linarith only [h,density_le (show (1:ℝ) ≤ 8/5 by norm_num)]


theorem signed_obstruction (hl : 3/2 ≤ t) (hu : t ≤ 8/5) :
    Kinterval 1 (beta 1 t) ∧ unitCap (rowFive t) (beta 1 t) ∧
    max (M 3) (G 1 (beta 1 t)) < moment (rowFive t) := by
  have hp : 0 < t := by linarith
  have he : t*corr 1 t+R 1 t < t*(7/8)+1/4 := by
    have h (x : ℝ) : x*corr 1 t+R 1 t ≤ x*corr 1 x+R 1 x := by
      simpa using gaussian_support (by decide : Odd 1) zero_lt_one x t
    rcases le_total (corr 1 t) (7/8) with ht|ht
    · linarith only [left_test,h (3/2),mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)]
    linarith only [right_test,h (8/5),mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]
  refine ⟨⟨?_,beta_high (by decide) hp⟩,rowFive_feasible (by linarith),
    lt_of_lt_of_le (max_lt_iff.mpr ⟨rowFive_beats_walk hl,?_⟩) (rowFive_score t)⟩
  · apply le_of_sq_le_sq _ (beta_pos _ hp).le
    rw [beta,div_pow,sq_sqrt (by positivity),div_pow,
      le_div_iff₀ (sq_pos_of_pos (den_pos _ _)),den_sq]
    norm_num
    nlinarith
  rw [G_beta _ hp,Kval]
  exact div_lt_div_of_pos_right he (den_pos _ _)

theorem vote_obstruction :
    ∃ b, 7/8 < b ∧ b < 1 ∧ ∀ θ ∈ Set.Icc (7/8) b, Finterval 1 θ ∧
      53/64 ∈ GoodSet θ ∧ (∃! t, slope 1 θ t) ∧
      ∀ t, slope 1 θ t → max (V 3) (J 1 θ t) < 53/64 := by
  obtain ⟨ho,⟨t,ht,_⟩,_,hh⟩ := all_cap_obstruction
  have h₁ := (max_lt_iff.mp (hh _ ht)).2
  have he : score 1 t = J 1 (7/8) t := by simp [score,J,ht.2]
  rw [← he] at h₁
  have h₂ : Tendsto (score 1) (𝓝[>] t) (𝓝 (score 1 t)) := (score_continuous 1).continuousWithinAt
  obtain ⟨v,hv,hl⟩ := ((show ∀ᶠ v in 𝓝[>] t, t < v from self_mem_nhdsWithin).and
    (h₂.eventually_lt_const h₁)).exists
  have ho₁ : Odd 1 := by decide
  refine ⟨level 1 v,by rw [← slope_level ho₁ ht]; exact level_mono ho₁ hv,
    by simpa [oneU] using level_high ho₁ v,?_⟩
  intro θ hθ
  have hθ' := hθ.2.trans_lt (level_high ho₁ v)
  refine ⟨⟨ho.1.trans hθ.1,hθ'⟩,good_five hθ.1,solve_slope ho₁ (by linarith [hθ.1]) hθ',
    fun z hz => max_lt_iff.mpr ⟨(max_lt_iff.mp (hh _ ht)).1,?_⟩⟩
  have h₃ : z ≤ v := (level_mono ho₁).le_iff_le.mp (by rw [slope_level ho₁ hz];exact hθ.2)
  have h₄ := (Fval_mono ho₁).monotoneOn hz.1.le (ht.1.trans hv).le h₃
  rw [Fval,slope_level ho₁ hz] at h₄
  exact h₄.trans_lt (by simpa [Fval,level,J,score] using hl)

end SmallCaps.Large

