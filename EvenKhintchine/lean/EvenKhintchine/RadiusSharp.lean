import EvenKhintchine.Mixture
import EvenKhintchine.Two

noncomputable section
namespace EK.Cube
open Finset Real
variable {n : ℕ}

theorem avg_sixth (a : Fin n → ℝ) :
    avg (fun s => value a s ^6) =
      15*energy a^3-30*energy a*(∑ i,a i^4)+16*∑ i,a i^6 := by
  induction n with
  | zero => simp [energy,avg,value]
  | succ n ih =>
    have h : avg (fun s => value a s ^6) =
      avg (fun s => value (drop a) s^6)+15*a 0^2*avg (fun s => value (drop a) s^4)+
        15*a 0^4*energy (drop a)+a 0^6 := by
      rw [avg_step,← avg_sq,← avg_const (n:=n) (a 0^6)]
      simp only [← avg_mul,← avg_add]
      apply avg_congr
      intro s
      simp only [value_cons,sign,if_true,Bool.false_eq_true,if_false]
      ring
    rw [h,ih,avg_fourth,energy_step a,Fin.sum_univ_succ (fun i => a i^4),
      Fin.sum_univ_succ (fun i => a i^6)]
    simp only [drop]
    ring

theorem flat_chaos (hn : 2 ≤ n) :
    ∃ Y : Signs n → ℝ, Quadratic Y ∧ 0 < avg (fun s => Y s^2) ∧
      avg (fun s => Y s^2*value (flat n) s^2) = radius n * avg (fun s => Y s^2) := by
  let a := flat n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : energy a=1 := flat_unit (by omega)
  have ht (i) : a i^2 = 1/n := by
    simp only [a,flat,div_pow,one_pow,sq_sqrt (by positivity)]
  have h4 : (∑ i,a i^4) = 1/(n:ℝ) := by
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,ht,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have h6 : (∑ i,a i^6) = 1/(n:ℝ)^2 := by
    simp only [show (6:ℕ)=2*3 by decide,pow_mul,ht,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  let Y := fun s => value a s^2-1
  have hy : Quadratic Y := by simpa only [ha] using square_centered a
  have he : avg (fun s => Y s^2) = 2-2/(n:ℝ) := by
    have hi (s) : Y s^2 = value a s^4-2*value a s^2+1 := by unfold Y;ring
    simp only [hi,avg_add,avg_sub,avg_mul,avg_const,avg_sq,avg_fourth,ha,h4]
    ring
  refine ⟨Y,hy,?_,?_⟩
  · rw [he,sub_pos,div_lt_iff₀ (by positivity)];linarith
  change avg (fun s => Y s^2*value a s^2) = _
  have hi (s) : Y s^2*value a s^2 = value a s^6-2*value a s^4+value a s^2 := by unfold Y;ring
  simp only [hi,avg_add,avg_sub,avg_mul,avg_sq,avg_fourth,avg_sixth,ha,h4,h6,he,radius]
  ring

theorem best_multiplier (hn : 2 ≤ n) (c : ℝ) : Mixture.ProductBound n c ↔ radius n ≤ c := by
  constructor
  · intro h
    obtain ⟨Y,hy,hp,he⟩ := flat_chaos hn
    have hh := h hy (flat n)
    rw [he,energy,flat_unit (by omega),mul_one] at hh
    exact le_of_mul_le_mul_right hh hp
  · intro h Y hy a
    exact (hy.product_dim hn a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (avg_nn fun _ => sq_nonneg _)) (energy_nn a))

end EK.Cube
