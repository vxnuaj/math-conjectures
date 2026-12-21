import EvenKhintchine.TwoSlots

/-! The zero-sum extremal problem. -/
noncomputable section
namespace EK.Simplex
open Real Finset Cube
variable {n : ℕ} {p : ℝ} {a : Fin n → ℝ} {i j : Fin n}

def powerSum (p : ℝ) (a : Fin n → ℝ) := ∑ i, |a i|^p
def Feasible (a : Fin n → ℝ) := (∑ i, a i) = 0 ∧ energy a = 1
def Opt (p : ℝ) (a : Fin n → ℝ) :=
  Feasible a ∧ ∀ b : Fin n → ℝ, Feasible b → powerSum p b ≤ powerSum p a

/-- Two exceptional entries and a common value in the other slots. -/
def triple (i j : Fin n) (x y t : ℝ) (k : Fin n) :=
  if k=i then x else if k=j then y else t

theorem triple_sum (hij : i ≠ j) (x y t : ℝ) (f : ℝ → ℝ) :
    (∑ k, f (triple i j x y t k)) = f x + f y + ((n:ℝ)-2)*f t := by
  have h : triple i j x y t = slots (fun _ => t) i j (x-t) (y-t) := by
    funext k
    by_cases h : k=i
    · subst k;simp [slots,move,triple,hij]
    by_cases h' : k=j <;> simp [slots,move,triple,h,h',hij.symm]
  rw [h,slots_sum _ _ _ _ _ f hij]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_sub_cancel]
  ring

theorem two_indices (hn : 2 ≤ n) : ∃ i j : Fin n, i ≠ j :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem third_index (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  let t := ({i,j} : Finset (Fin n))
  have h : #t ≤ 2 := (card_insert_le ..).trans (by simp)
  have h' : ¬ (univ : Finset (Fin n)) ⊆ t := fun he =>
    (show ¬ n ≤ 2 by omega) (by simpa using (card_le_card he).trans h)
  simpa [t] using Finset.not_subset.mp h'

theorem feasible_pair (hij : i ≠ j) :
    Feasible (triple i j (1/√2) (-(1/√2)) 0) := by
  unfold Feasible energy
  rw [triple_sum hij _ _ _ (fun u => u),triple_sum hij _ _ _ (fun x => x^2)]
  norm_num [div_pow,sq_sqrt]

theorem compact_feasible : IsCompact {a : Fin n → ℝ | Feasible a} := by
  apply (isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ : Fin n => 1)).of_isClosed_subset
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by unfold energy;fun_prop) continuous_const)
  intro a ha
  have h (i) : a i ^ 2 ≤ 1 :=
    (single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq ha.2
  exact ⟨fun i => by change -1 ≤ a i;nlinarith [h i],
    fun i => by change a i ≤ 1;nlinarith [h i]⟩

theorem optimum (hn : 2 ≤ n) (hp : 2 < p) : ∃ a : Fin n → ℝ, Opt p a := by
  let S := {a : Fin n → ℝ | Feasible a}
  have hs : IsCompact S := by
    exact compact_feasible
  have hc : Continuous (powerSum p (n:=n)) := by
    unfold powerSum
    fun_prop (disch := first | linarith | right;linarith)
  obtain ⟨i,j,hij⟩ := two_indices hn
  obtain ⟨a,ha,h⟩ := hs.exists_isMaxOn ⟨_,feasible_pair hij⟩ hc.continuousOn
  exact ⟨a,ha,fun _ hh => h hh⟩

theorem homogeneous (hp : 2 < p) (ha : Opt p a)
    (b : Fin n → ℝ) (hb : ∑ i,b i = 0) :
    powerSum p b ≤ powerSum p a * (energy b)^(p/2) := by
  rcases eq_or_lt_of_le (energy_nn b) with hz|hz
  · have h (i) : b i = 0 := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hz.symm i (mem_univ _))
    simp only [← hz,powerSum,h,abs_zero,zero_rpow (by linarith : p ≠ 0),
      zero_rpow (by linarith : p/2 ≠ 0),mul_zero,sum_const_zero,le_refl]
  let u := √(energy b)
  have hu : 0 < u := sqrt_pos_of_pos hz
  have hu' : u ^ 2 = energy b := sq_sqrt hz.le
  have hc : Feasible (fun i => b i / u) := by
    constructor
    · rw [← sum_div,hb,zero_div]
    · simp only [energy,div_pow,← sum_div,hu']
      exact div_self hz.ne'
  have hh := ha.2 _ hc
  simp only [powerSum,abs_div,abs_of_pos hu,div_rpow (abs_nonneg _) hu.le,← sum_div] at hh
  rw [← hu',← rpow_natCast_mul hu.le]
  push_cast
  rw [show 2*(p/2)=p by ring]
  exact (div_le_iff₀ (by positivity)).mp hh

theorem Feasible.neg (ha : Feasible a) : Feasible (-a) := by
  simp only [Feasible,Pi.neg_apply,sum_neg_distrib,ha.1,neg_zero,energy,neg_sq]
  exact ⟨trivial,ha.2⟩

theorem powerSum_neg (a : Fin n → ℝ) (p : ℝ) : powerSum p (-a) = powerSum p a := by
  simp [powerSum]

theorem Opt.neg (ha : Opt p a) : Opt p (-a) :=
  ⟨ha.1.neg,fun b hb => by rw [powerSum_neg];exact ha.2 b hb⟩

end EK.Simplex
