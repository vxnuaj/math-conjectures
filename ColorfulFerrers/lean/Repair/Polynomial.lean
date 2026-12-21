import Repair.Iteration
import Repair.Exchange
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist

def degree (d : ℕ) : ℕ := (d-1)*2*d
def budgetCost (d : ℕ) : ℝ := (d:ℝ) * (3*d+3)
def repairCoeff (d : ℕ) : ℝ := 2^d * (budgetCost d + 1)^degree d

theorem samples {d K : ℕ} (hd : 2 ≤ d) (hk : 0 < K) :
    1 ≤ ((K^(d-1):ℕ):ℝ)*(1/(K:ℝ)) ∧
    ((d-2:ℕ) + 1:ℝ) * (3*(1/(K:ℝ))) +
    (6 / ((K^(d-1):ℕ):ℝ)) / (1/(K:ℝ))^(d-2) = (3*(d:ℝ)+3)/K := by
  have a : (1:ℝ) ≤ K := by exact_mod_cast hk
  have b : 0 < (K:ℝ) := by positivity
  have c : ((d-2:ℕ):ℝ) = (d:ℝ)-2 := by rw [Nat.cast_sub hd];norm_num
  rw [Nat.cast_pow,show d-1 = d-2+1 by omega,pow_succ]
  constructor
  · rw [mul_assoc,mul_one_div,div_self b.ne',mul_one]
    exact one_le_pow₀ a
  rw [c,div_pow,one_pow]
  field_simp
  ring

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem canFit_all (hw : ∀ i a, 0 < (w i).p a) (D : Finset I)
    (hd : 2 ≤ D.card) (Z : ℕ) (hZ : 0 < Z) (g : grain w D Z) (K : ℕ) (hk : 0 < K) :
    canFit w D (Z*K^(D.card-1)) ((3*(D.card:ℝ)+3)/K) := by
  intro s v P S L i hD hi h hc hg hr
  have ex : 0 < (D.erase i).card := by rw [card_erase_of_mem hD];omega
  obtain ⟨j,hj⟩ := card_pos.mp ex
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  let m := Z*K^(D.card-1)
  let t := 1/(K:ℝ)
  have hm : 0 < m := Nat.mul_pos hZ (pow_pos hk _)
  have ht : 0 < t := by unfold t;positivity
  have z : 1 ≤ (Z:ℝ) := by exact_mod_cast hZ
  have nz : 0 < (Z:ℝ) := by positivity
  have l : 1 ≤ (m:ℝ)*t := by
    unfold m
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le z (samples hd hk).1
  have b := incoherent_step w s v P S L i hi h hc hg m hm hr t l
  obtain ⟨q,hq,ha,u⟩ := choose_heavy w v P S i j (h i (mem_insert_self _ _)) m hm t ht
    (fun q g f => b q g f j)
  refine ⟨q,forecast w D Z i j q P t,hq,ha,forecast_mono w D Z i j q P t,
    forecast_support w D Z i j q P t,?_⟩
  refine (forecast_error w D Z nz (fix_axes w D _ z g hw) i j hD mem ne q P ht (b q hq ha)).trans ?_
  rw [← (samples hd hk).2]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right u (div_pos (pow_pos ht (D.card-2)) nz).le).trans_eq ?_
  unfold m t
  rw [Nat.cast_mul]
  field_simp

def scaledRisk (d Z : ℕ) (p : ℝ) : ℝ := (Z:ℝ)^(2*(d+1))*p

theorem repair_scale (hw : ∀ i a, 0 < (w i).p a) (D : Finset I)
    (hd : 2 ≤ D.card) (Z : ℕ) (hZ : 0 < Z) (g : grain w D Z)
    (K : ℕ) (hk : 0 < K) (S : Rel V)
    (h : 2^D.card * (K:ℝ)^degree D.card * scaledRisk D.card Z (risk w S) < 1) :
    ∃ T : Rel V, Ample univ T ∧ distEdit w S T ≤ budgetCost D.card / K := by
  rw [budgetCost,mul_div_assoc]
  apply repair_by_fit w hw D Z (by exact_mod_cast hZ) g (canFit_all w hw D hd Z hZ g K hk)
  refine lt_of_eq_of_lt ?_ h
  simp only [degree,scaledRisk,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_mul,pow_succ (a := (Z:ℝ)^2)]
  ring

omit [Fintype I] [∀ i, Fintype (V i)] in
theorem ample_false (s : Finset I) : Ample (V := V) s (fun _ => False) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    refine ample_iff.mpr ⟨?_,?_⟩
    · intro i j hi hj ne a b c d x; simp [step]
    intro q i a b hi
    have e : step (V := V) q i a b (fun _ => False) = (fun _ => False) := by
      funext x; cases q <;> simp [step]
    rw [e]
    exact ih _ (erase_ssubset hi)

theorem adaptive_repair (hw : ∀ i a, 0 < (w i).p a) (D : Finset I)
    (hd : 2 ≤ D.card) (Z : ℕ) (hZ : 0 < Z) (hg : grain w D Z) (S : Rel V) :
    ∃ T : Rel V, Ample univ T ∧
      distEdit w S T ^ degree (D.card) ≤ repairCoeff (D.card) * (scaledRisk D.card Z (risk w S)) := by
  let U := Finset.univ.filter (fun T : Rel V => Ample univ T)
  have hU : U.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,ample_false univ⟩⟩
  obtain ⟨T,hT,e⟩ := exists_min_image U (distEdit w S) hU
  refine ⟨T,(mem_filter.mp hT).2,?_⟩
  let d := D.card
  let r := distEdit w S T
  have hr : 0 ≤ r := mass_nn _ _
  have hr' : r ≤ 1 := mass_le_one _ _
  have a : 0 ≤ budgetCost d := by unfold budgetCost;positivity
  have b : 0 ≤ scaledRisk D.card Z (risk w S) := mul_nonneg (by positivity) (mass_nn _ _)
  rcases hr.eq_or_lt with h|h
  · have g : degree d ≠ 0 := by
      unfold degree
      have : d ≥ 2 := hd
      exact (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)).ne'
    change r ^ degree d ≤ repairCoeff d * (scaledRisk D.card Z (risk w S))
    rw [← h,zero_pow g]
    unfold repairCoeff;positivity
  let K := ⌊budgetCost d / r⌋₊ + 1
  have hk : 0 < K := Nat.succ_pos _
  have k : (K:ℝ) = ⌊budgetCost d / r⌋₊ + (1:ℝ) := by simp [K]
  have u : (K:ℝ) * r ≤ budgetCost d + 1 := by
    rw [k,add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ h).mp (Nat.floor_le (div_nonneg a h.le))) hr'
  have l : 1 ≤ 2^d * (K:ℝ)^degree d * (scaledRisk D.card Z (risk w S)) := by
    by_contra! z
    obtain ⟨Q,hQ,f⟩ := repair_scale w hw D hd Z hZ hg K hk S z
    have lt : budgetCost d / (K:ℝ) < r := by
      rw [div_lt_iff₀ (by positivity : 0 < (K:ℝ)),mul_comm r,← div_lt_iff₀ h,k]
      exact Nat.lt_floor_add_one _
    exact lt.not_ge ((e _ (mem_filter.mpr ⟨mem_univ _,hQ⟩)).trans f)
  calc
    _ ≤ 2^d * (K:ℝ)^degree d * (scaledRisk D.card Z (risk w S)) * r^degree d :=
      le_mul_of_one_le_left (pow_nonneg hr _) l
    _ = 2^d * ((K:ℝ)*r)^degree d * (scaledRisk D.card Z (risk w S)) := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) u _) (by positivity)) b

theorem power_repair (hw : ∀ i a, 0 < (w i).p a) (hd : 2 ≤ Fintype.card I) (S : Rel V) :
    ∃ T : Rel V, Ample univ T ∧
      distEdit w S T ^ degree (Fintype.card I) ≤ repairCoeff (Fintype.card I) * risk w S := by
  have hg : grain w univ 1 := by intro x; simp
  simpa only [card_univ,scaledRisk,Nat.cast_one,one_pow,one_mul] using
    adaptive_repair w hw univ (by simpa using hd) 1 one_pos (by simpa using hg) S

end Ferrers.Stab
