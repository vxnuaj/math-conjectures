import SmallCaps.EnvelopeProfiles

/-! Translate the support form of the distance tests into the
original metrics. Both tests use centers in the competitor's cube. -/

noncomputable section
namespace SmallCaps
open Real Finset
variable {m j n k : ℕ} {ε b : ℝ} {a : Vec n} {s : Finset (Fin n)}
    {f : Cube n → ℝ}

def alignedFlat (a : Vec n) (s : Finset (Fin n)) : Vec n := fun i =>
  sg (a i) * (if i ∈ s then 1/√(s.card:ℝ) else 0)

theorem aligned_flat (a : Vec n) (s : Finset (Fin n)) :
    flat s.card (alignedFlat a s) := by
  refine ⟨s,rfl,fun i => ?_⟩
  have h : |sg (a i)| = 1 := by unfold sg; split <;> simp
  rw [alignedFlat,abs_mul,h,one_mul,abs_of_nonneg]
  split <;> positivity

theorem aligned_metric (ha : normSq a = 1) (hs : 0 < s.card) :
    normSq (a - alignedFlat a s) = flatDistanceSq a s := by
  rw [flatDistanceSq_eq ha hs]
  apply sum_congr rfl
  intro i _
  rw [Pi.sub_apply,alignedFlat,remainder]
  rcases le_or_gt 0 (a i) with h|h
  · rw [sg,if_pos h,abs_of_nonneg h,one_mul]
  rw [sg,if_neg h.not_ge,abs_of_neg h]
  ring

theorem closest_metric {c : Vec n} (ha : normSq a = 1) (hs : 0 < s.card)
    (hc : ∀ i, |c i| = if i ∈ s then 1/√(s.card:ℝ) else 0) :
    flatDistanceSq a s ≤ normSq (a-c) := by
  rw [flatDistanceSq_eq ha hs]
  apply sum_le_sum
  intro i _
  rw [remainder,← hc,Pi.sub_apply,← sq_abs,← sq_abs (a i-c i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) _

theorem flat_metric_iff (ha : normSq a = 1) (hk : 0 < k) (D : ℝ) :
    (∃ s : Finset (Fin n), s.card = k ∧ flatDistanceSq a s ≤ D) ↔
    ∃ v, flat k v ∧ normSq (a-v) ≤ D := by
  constructor
  · rintro ⟨s,rfl,h⟩
    exact ⟨_,aligned_flat a s,(aligned_metric ha hk).le.trans h⟩
  rintro ⟨c,⟨s,rfl,he⟩,h⟩
  exact ⟨s,rfl,(closest_metric ha hk he).trans h⟩

theorem outsideK_iff (ha : normSq a = 1) :
    outsideK m j a ↔ ∀ k, omitted m j k → ∀ c, flat k c →
      1/(2*√(k:ℝ)) ≤ √(normSq (a-c)) := by
  have he (k : ℕ) : (1/(2*√(k:ℝ)))^2 = 1/(4*(k:ℝ)) := by
    rw [div_pow,one_pow,mul_pow,sq_sqrt (by positivity)]
    norm_num
  constructor
  · rintro h k hk c ⟨s,rfl,hc⟩
    exact Real.le_sqrt_of_sq_le (by rw [he]; exact (h s hk).trans (closest_metric ha hk.2.2.pos hc))
  intro h s hs
  have hd := pow_le_pow_left₀ (by positivity) (h _ hs _ (aligned_flat a s)) 2
  rw [sq_sqrt (by unfold normSq; positivity),he,aligned_metric ha hs.2.2.pos] at hd
  exact hd

theorem outsideF_iff :
    outsideF m j f ↔ ∀ k, omitted m j k → ∀ g, majority k g →
      u k/2 ≤ E fun x => |f x-g x| := by
  constructor
  · rintro h k hk g ⟨a,⟨s,rfl,he⟩,hg⟩
    simp_rw [hg,lin_flat (Nat.cast_pos.mpr hk.2.2.pos) he]
    exact h s hk a
  exact fun h s hs d => h _ hs _ (block_majority s d hs.2.2)

theorem flat_unit (hk : 0 < k) (h : flat k a) : normSq a = 1 := by
  obtain ⟨s,hs,he⟩ := h
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  unfold normSq
  simp only [← sq_abs (a _),he,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_mem,
    univ_inter,sum_const,nsmul_eq_mul,hs,div_pow,one_pow,sq_sqrt hp.le]
  field_simp

theorem Band.flat_admissible (w : Band m j ε) (hb : Kinterval m b) (h : flat j a) :
    unitCap a b ∧ outsideK m j a := by
  have ha := flat_unit w.right.pos h
  obtain ⟨s,hs,he⟩ := h
  have hcap : 1/√(j:ℝ) ≤ 1/√((m+2:ℕ):ℝ) := by
    have hp : (0:ℝ) < ((m+2:ℕ):ℝ) := by positivity
    gcongr; exact w.order
  refine ⟨⟨ha,fun i => ?_⟩,?_⟩
  · rw [he]
    split
    · exact hcap.trans hb.1
    exact (show 0 ≤ 1/√((m+2:ℕ):ℝ) by positivity).trans hb.1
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

theorem Band.majority_admissible (w : Band m j ε) (hb : Finterval m b) (h : majority j f) :
    boolean f ∧ cap (coeff f) b ∧ outsideF m j f := by
  obtain ⟨a,⟨s,hs,he⟩,hf⟩ := h
  obtain ⟨_,_,hc⟩ := flat_stats w.right hs he hf
  have hcap := (u_antitone_odd (odd_two w.left) w.right w.order).trans hb.1
  refine ⟨fun x => ?_,fun i => (hc i).trans hcap,?_⟩
  · rw [hf,sg]; split <;> simp
  intro q hq d
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hq.2.1.trans_eq hs.symm)
  have hj : (0:ℝ) < j := Nat.cast_pos.mpr w.right.pos
  have hh := coeff_distance f (fun x => sg (block q d x)) i
  rw [majority_coeff d rfl hq.2.2, if_neg hi', abs_zero,zero_add] at hh
  apply le_trans _ hh
  rw [funext hf]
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

end SmallCaps
