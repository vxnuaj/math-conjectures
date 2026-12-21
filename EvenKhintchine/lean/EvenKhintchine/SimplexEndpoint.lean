import EvenKhintchine.LogPath

noncomputable section
namespace EK.Simplex
open Real Set Cube Finset
variable {n : ℕ} {a : Fin n → ℝ}

def pairLog := -log 2 / 2
def vertexLog (n : ℕ) := pairLog + scale n / (2*n)

theorem PairForm.log_value (hn : 3 ≤ n) (ha : PairForm a) : score a = pairLog := by
  obtain ⟨i,j,hij,h⟩ := ha
  have he : score a = score (curve i j 0) := by
    rw [curve_zero]
    rcases h with rfl|rfl
    · rfl
    · exact score_neg _
  rw [he,logPath_curve hn hij]
  simp [logPath,logTop,den,weight,pairLog,neg_div]

theorem VertexForm.log_value (hn : 3 ≤ n) (ha : VertexForm a) :
    score a = vertexLog n := by
  obtain ⟨i,h⟩ := ha
  have hn0 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < n := by linarith
  have hn2 : (0:ℝ) < n-1 := by linarith
  obtain ⟨j,hj,_⟩ := third_index hn i i
  let b := triple i j (-((n:ℝ)-1)) 1 1
  have hb : energy b = (n:ℝ)*(n-1) := by
    rw [energy,triple_sum hj.symm _ _ _ (fun x => x^2)]
    ring
  have he : score a = score (fun k => b k / √(energy b)) := by
    have he : (fun k => b k / √(energy b)) = vertex i := by
      rw [hb];funext k;simp [b,triple,vertex]
    rw [he]
    rcases h with rfl|rfl
    · rfl
    · exact score_neg _
  have hp : 0 < energy b := by rw [hb];positivity
  rw [he,score_scaled b hp,hb,score,triple_sum hj.symm,vertexLog,pairLog,scale,base,
    log_mul hn1.ne' hn2.ne',log_mul (by norm_num) (by positivity),log_div hn2.ne' hn1.ne']
  simp only [weight,log_one,mul_zero,add_zero,neg_sq,log_neg_eq_log]
  field_simp
  ring

theorem log_values (hn : 3 ≤ n) :
    (n ≤ 6 → vertexLog n < pairLog) ∧ (7 ≤ n → pairLog < vertexLog n) := by
  have hn0 : (0:ℝ) < n := by positivity
  constructor
  · intro h
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (scale_neg hn h) (by positivity))
  · intro h
    exact lt_add_of_pos_right _ (div_pos (scale_pos h) (by positivity))

theorem log_attained (hn : 3 ≤ n) :
    ∃ a : Fin n → ℝ, Feasible a ∧ score a = max pairLog (vertexLog n) := by
  obtain ⟨i,j,hij⟩ := two_indices (show 2 ≤ n by omega)
  rcases le_total (vertexLog n) pairLog with h|h
  · have hf : PairForm (curve i j 0) := ⟨i,j,hij,.inl (curve_zero i j)⟩
    exact ⟨_,curve_unit hn hij 0,(hf.log_value hn).trans (max_eq_left h).symm⟩
  · have hf : VertexForm (curve i j 1) := ⟨i,.inl (curve_one hn i j)⟩
    exact ⟨_,curve_unit hn hij 1,(hf.log_value hn).trans (max_eq_right h).symm⟩

theorem LogOpt.value (hn : 3 ≤ n) (ha : LogOpt a) :
    score a = max pairLog (vertexLog n) := by
  obtain ⟨b,hb,he⟩ := log_attained hn
  refine le_antisymm ?_ (he.symm.le.trans (ha.2 _ hb))
  rcases ha.form hn with h|h
  · exact (h.log_value hn).le.trans (le_max_left ..)
  · exact (h.log_value hn).le.trans (le_max_right ..)

/-- All equality cases for the right derivative at p = 2. -/
theorem log_classification (hn : 3 ≤ n) (a : Fin n → ℝ) (ha : Feasible a) :
    score a ≤ max pairLog (vertexLog n) ∧ (score a = max pairLog (vertexLog n) ↔
    (n ≤ 6 ∧ PairForm a) ∨ (7 ≤ n ∧ VertexForm a)) := by
  obtain ⟨b,hb⟩ := log_optimum (show 2 ≤ n by omega)
  refine ⟨(hb.2 a ha).trans_eq (hb.value hn),fun he => ?_,?_⟩
  · have ho : LogOpt a := ⟨ha,fun x hx => (hb.2 _ hx).trans_eq ((hb.value hn).trans he.symm)⟩
    rcases ho.form hn with h|h
    · have h1 := max_eq_left_iff.mp (he.symm.trans (h.log_value hn))
      exact .inl ⟨le_of_not_gt fun hx => ((log_values hn).2 hx).not_ge h1,h⟩
    · have h1 := max_eq_right_iff.mp (he.symm.trans (h.log_value hn))
      exact .inr ⟨le_of_not_gt fun hx => ((log_values hn).1 (by omega)).not_ge h1,h⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact (h2.log_value hn).trans (max_eq_left ((log_values hn).1 h1).le).symm
    · exact (h2.log_value hn).trans (max_eq_right ((log_values hn).2 h1).le).symm
end EK.Simplex
