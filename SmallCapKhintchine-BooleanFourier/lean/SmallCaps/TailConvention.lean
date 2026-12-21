import SmallCaps.TailMaximum

/-! Conversion of the weak-tail theorem to the closed unit ball
convention used in Barisser (2026), Theorem 1 and §6.2. -/

noncomputable section
namespace SmallCaps.GV
open Finset Real Filter Topology SmallCaps.Tilt

def ballTailValues (t : ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ a : Vec n, normSq a ≤ 1 ∧ r = upperTail a t}

theorem ball_tail_eq {t : ℝ} (ht : 0 < t) :
    sSup (ballTailValues t) = maxTail false false t := by
  have hi : tailValues false false t ⊆ ballTailValues t := by
    rintro _ ⟨n,a,ha,_,rfl⟩
    have hn : 0 < n := by
      by_contra! h
      have hn : n = 0 := by omega
      subst n
      simp [normSq] at ha
    exact ⟨n,hn,a,ha.le,rfl⟩
  have hu : BddAbove (ballTailValues t) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,_,a,_,rfl⟩
    calc
      _ ≤ E (fun _ : Cube n => 1) := E_le (fun x => by split <;> norm_num)
      _ = 1 := E_const n 1
  have he : upperTail (equalRow 1) t ∈ tailValues false false t :=
    ⟨1,equalRow 1,equalRow_unit (by decide),by simp,rfl⟩
  have hn : (tailValues false false t).Nonempty := ⟨_,he⟩
  have hsm := hu.mono hi
  apply le_antisymm _ (csSup_le_csSup hu hn hi)
  apply csSup_le (hn.mono hi)
  rintro _ ⟨n,_,a,ha,rfl⟩
  have hp : 0 ≤ normSq a := sum_nonneg fun _ _ => sq_nonneg _
  rcases hp.eq_or_lt with hz|hp
  · have hzero : a = 0 := by
      ext i
      have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hz.symm i (mem_univ _)
      simpa using hi
    have h₀ : upperTail a t = 0 := by simp [upperTail,hzero,lin,ht.not_ge,E]
    rw [h₀]
    refine le_trans ?_ (le_csSup hsm he)
    rw [← E_const 1 0]
    exact E_le (fun x => by split <;> norm_num)
  let b : Vec n := fun i => a i / √(normSq a)
  have hb : normSq b = 1 := by
    change (∑ i, (a i / √(normSq a))^2) = 1
    simp_rw [div_pow,sq_sqrt hp.le,← Finset.sum_div]
    exact div_self hp.ne'
  have hm : upperTail b t ∈ tailValues false false t :=
    ⟨n,b,hb,by simp,rfl⟩
  refine le_trans ?_ (le_csSup hsm hm)
  apply E_le
  intro x
  have hh : t ≤ lin a x → t ≤ lin b x := by
    intro h
    have hv : lin b x = lin a x / √(normSq a) := by
      simp [lin,b,div_mul_eq_mul_div,Finset.sum_div]
    rw [hv,le_div_iff₀ (sqrt_pos.mpr hp)]
    exact (mul_le_of_le_one_right ht.le (sqrt_le_one.mpr ha)).trans h
  split_ifs with ha' hb' hb' <;> first | norm_num; done | exact (hb' (hh ha')).elim

theorem ball_tail_fourth :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t ≥ T,
      |sSup (ballTailValues t) / gaussTail t - (1+3/t^2+21/(2*t^4))| ≤ C/t^5 := by
  obtain ⟨C,T,hC,hT,h⟩ := maximum_tail
  refine ⟨C,T,hC,hT,fun t ht => ?_⟩
  rw [ball_tail_eq (hT.trans_le ht)]
  exact h t ht false false

theorem ball_tail_limit :
    Tendsto (fun t : ℝ => t^4 * (sSup (ballTailValues t) / gaussTail t - 1 - 3/t^2))
      atTop (𝓝 (21/2)) := by
  obtain ⟨C,T,hC,hT,h⟩ := ball_tail_fourth
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (C/ε)] with t ht hh
  have hp := hT.trans_le ht
  rw [Real.dist_eq,show t^4 * (sSup (ballTailValues t) / gaussTail t - 1 - 3/t^2) - 21/2 =
    t^4 * (sSup (ballTailValues t) / gaussTail t - (1+3/t^2+21/(2*t^4))) by field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < t^4)]
  calc
    _ ≤ t^4*(C/t^5) := mul_le_mul_of_nonneg_left (h t ht) (by positivity)
    _ = C/t := by field_simp
    _ < ε := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hh)

theorem ball_tail_cubic :
    Tendsto (fun t : ℝ => t^3 * (sSup (ballTailValues t) / gaussTail t - 1 - 3/t^2))
      atTop (𝓝 0) := by
  have h := ball_tail_limit.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp

end SmallCaps.GV
