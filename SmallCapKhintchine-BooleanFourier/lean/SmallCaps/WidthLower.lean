import SmallCaps.WidthBand

/-! Lower constructions outside all the prescribed neighborhoods. -/
noncomputable section
namespace SmallCaps
open Real Finset Filter Topology
variable {m j n : ℕ} {ε b θ t : ℝ}

theorem support_tail {s : Finset (Fin (m+n))} (h : m < s.card) :
    ∃ i : Fin n, Fin.natAdd m i ∈ s := by
  let p := univ.image (Fin.castAdd n : Fin m → Fin (m+n))
  have hp : p.card ≤ m := card_image_le.trans (by simp)
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hp.trans_lt h)
  induction i using Fin.addCases with
  | left i => exact (hi' (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
  | right i => exact ⟨i,hi⟩

theorem coeff_distance (f g : Cube n → ℝ) (i : Fin n) :
    |coeff f i| ≤ |coeff g i| + E (fun x => |f x - g x|) := by
  have h : |coeff f i - coeff g i| ≤ E (fun x => |f x - g x|) := by
    unfold coeff E
    rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro x _
    rw [← sub_mul,abs_mul]
    cases h : x i <;> simp [X,h]
  linarith only [h,abs_sub_abs_le_abs_sub (coeff f i) (coeff g i)]

theorem abs_majority_coeff (s : Finset (Fin n)) (a : Vec n) (ho : Odd s.card)
    {i : Fin n} (hi : i ∈ s) :
    |coeff (fun x => sg (block s a x)) i| = u s.card := by
  rw [majority_coeff a rfl ho,if_pos hi,abs_mul,abs_of_pos (u_pos ho.pos)]
  unfold sg
  split <;> simp

theorem distant_coordinate {a : Vec n} {s : Finset (Fin n)} (ha : normSq a = 1)
    (hk : 0 < s.card) (i : Fin n)
    (hi : 1/(2*√(s.card:ℝ)) ≤ |remainder a s (1/√(s.card:ℝ)) i|) :
    1/(4*(s.card:ℝ)) ≤ flatDistanceSq a s := by
  rw [flatDistanceSq_eq ha hk]
  have h := pow_le_pow_left₀ (by positivity) hi 2
  rw [sq_abs,div_pow,one_pow,mul_pow,sq_sqrt (by positivity)] at h
  rw [show (2:ℝ)^2=4 by norm_num] at h
  exact h.trans (single_le_sum (f := fun l => (remainder a s (1/√(s.card:ℝ)) l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem outsideK_tail {a : Vec (m+n)} (ha : normSq a = 1)
    (ht : ∀ i : Fin n, |a (Fin.natAdd m i)| ≤ 1/(2*√(j:ℝ))) :
    outsideK m j a := by
  intro s hs
  obtain ⟨i,hi⟩ := support_tail (show m < s.card by have := hs.1; omega)
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.2.2.pos
  have he : 1/(2*√(j:ℝ)) ≤ 1/(2*√(s.card:ℝ)) := by gcongr; exact hs.2.1.le
  apply distant_coordinate ha hs.2.2.pos (Fin.natAdd m i)
  rw [remainder,if_pos hi]
  have ha' := (ht i).trans he
  rw [show (1:ℝ)/(2*√(s.card:ℝ)) = 1/√(s.card:ℝ)/2 by ring] at ha' ⊢
  exact le_trans (by linarith only [ha']) (neg_le_abs _)

theorem outsideF_tail {f : Cube (m+n) → ℝ} (hj : Odd j)
    (ht : ∀ i : Fin n, |coeff f (Fin.natAdd m i)| ≤ u j/2) :
    outsideF m j f := by
  intro s hs d
  obtain ⟨i,hi⟩ := support_tail (show m < s.card by have := hs.1; omega)
  have h := coeff_distance (fun x => sg (block s d x)) f (Fin.natAdd m i)
  rw [abs_majority_coeff s d hs.2.2 hi] at h
  simp_rw [abs_sub_comm _ (f _)] at h
  linarith only [h,ht i,u_antitone_odd hs.2.2 hj hs.2.1.le]

theorem outsideK_flat (w : Band m j ε) (hb : Kinterval m b) : M j ∈ outsideKset m j b := by
  obtain ⟨a,ha,⟨s,hs,he⟩,hc⟩ := canonical w.right
  have hcap : 1/√(j:ℝ) ≤ 1/√((m+2:ℕ):ℝ) := by
    have hp : (0:ℝ) < ((m+2:ℕ):ℝ) := by positivity
    gcongr; exact w.order
  refine ⟨j,a,⟨ha,fun i => (hc i).trans (hcap.trans hb.1)⟩,?_,
    flatValue w.right a ⟨s,hs,he⟩⟩
  intro q hq
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hq.2.1.trans_eq hs.symm)
  apply distant_coordinate ha hq.2.2.pos i
  rw [remainder,if_neg hi',sub_zero,abs_abs,he i,if_pos hi]
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr w.right.pos
  have hs' : (j:ℝ) ≤ 4*q.card := by
    have hm : (m:ℝ) ≤ q.card := Nat.cast_le.mpr (by have := hq.1; omega)
    linarith [w.span_two]
  apply one_div_le_one_div_of_le (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt hp.le,sq_sqrt (by positivity)]
  linarith only [hs']

theorem outsideF_major (w : Band m j ε) (hb : Finterval m θ) : V j ∈ outsideFset m j θ := by
  obtain ⟨a,_,⟨s,hs,he⟩,_⟩ := canonical w.right
  obtain ⟨_,hw,hc⟩ := flat_stats (f := fun x => sg (lin a x)) w.right hs he (fun _ => rfl)
  have hcap := (u_antitone_odd (odd_two w.left) w.right w.order).trans hb.1
  refine ⟨j,_,fun x => ?_,fun i => (hc i).trans hcap,?_,hw⟩
  · unfold sg; split <;> simp
  intro q hq d
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hq.2.1.trans_eq hs.symm)
  have hj : (0:ℝ) < j := Nat.cast_pos.mpr w.right.pos
  have hh := coeff_distance (fun x => sg (lin a x)) (fun x => sg (block q d x)) i
  rw [majority_coeff d rfl hq.2.2, if_neg hi', abs_zero,zero_add] at hh
  apply le_trans _ hh
  simp_rw [lin_flat hj he]
  rw [abs_majority_coeff s a (hs.symm ▸ w.right) hi,hs]
  have hmq : m ≤ q.card := by have := hq.1; omega
  have hu := u_antitone_odd w.left hq.2.2 hmq
  apply le_trans (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))
  apply (sq_le_sq₀ (by positivity [u_pos w.left.pos]) (u_pos w.right.pos).le).mp
  apply le_of_mul_le_mul_left _ hj
  have hl := w.lower
  rw [V_formula j] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right w.span_two (sq_nonneg (u m)),
    mul_le_mul_of_nonneg_right (show 2*ε ≤ (m:ℝ) by linarith only [w.one,w.small])
      (sq_nonneg (u m))]

theorem outsideK_gaussian (ho : Odd m) (hj : Odd j) {b v : ℝ} (hb : Kinterval m b) (hv : v < G m b) :
    ∃ w ∈ outsideKset m j b, v < w := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  have hb1 : (m:ℝ)*b^2 < 1 := by
    have hh := (lt_div_iff₀ (sqrt_pos_of_pos hm)).mp hb.2
    have hs := (sq_lt_sq₀ (by positivity : 0 ≤ b * √(m:ℝ)) zero_le_one).mpr hh
    rw [mul_pow,sq_sqrt hm.le,one_pow,mul_comm] at hs
    exact hs
  have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr hj.pos
  let r := √(1-m*b^2)
  have hlim := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop r
  have hsmall := hlim.eventually_lt_const (by positivity : (0:ℝ) < 1/(2*√(j:ℝ)))
  obtain ⟨n,hn,he,hs⟩ := ((hybrid_feasible hbp hb1).and
    (((hybrid_limit m b r).eventually_const_lt hv).and hsmall)).exists
  refine ⟨_,⟨_,_,hn,outsideK_tail hn.1 ?_,rfl⟩,he⟩
  intro i
  rw [hybrid,Fin.append_right,abs_of_nonneg (by positivity)]
  exact hs.le

theorem outsideF_gaussian (ho : Odd m) (hj : Odd j) (ht : slope m θ t) {v : ℝ} (hv : v < J m θ t) :
    ∃ w ∈ outsideFset m j θ, v < w := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have he : score m t = J m θ t := by
    unfold score J
    rw [ht.2,mul_comm (m:ℝ) θ,mul_div_cancel_right₀ _ hp.ne']
  have hs : Tendsto (score m) (𝓝[<] t) (𝓝 (J m θ t)) :=
    he ▸ (score_continuous m).continuousWithinAt
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] t, x < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] t, 0 < x := (lt_mem_nhds ht.1 : ∀ᶠ x in 𝓝 t, 0 < x).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hp',h⟩ := (h1.and (h2.and (hs.eventually_const_lt hv))).exists
  have hlim := ((residual_limit m hp').div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).abs
  rw [abs_zero] at hlim
  have hsmall := hlim.eventually_lt_const (half_pos (u_pos hj.pos))
  obtain ⟨n,hn,hv',hn',he'⟩ := ((threshold_cap ho hp' ((corr_increasing ho hx).trans_eq ht.2)).and
    (((threshold_limit ho.pos hp').eventually_const_lt h).and
      ((eventually_gt_atTop (0:ℕ)).and hsmall))).exists
  refine ⟨_,⟨_,_,threshold_bool m n x,hn,outsideF_tail hj ?_,rfl⟩,hv'⟩
  intro i
  rw [residual_eq hn']
  exact he'.le

end SmallCaps
