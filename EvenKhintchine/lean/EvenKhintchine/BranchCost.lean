import EvenKhintchine.Transversality

noncomputable section
namespace EK.Transition
open Real Finset
variable {m n : ℕ}

theorem cost_swap (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    cost a b = cost b a := by
  unfold cost
  simp only [abs_of_nonneg (ha _),abs_of_nonneg (hb _)]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · congr 1;exact sum_congr rfl fun _ _ => by ring

theorem cost_via (a b c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    cost a b ≤ 2*cost a c + 2*cost c b := by
  have hd (x y z : ℝ) : (x-y)^2 ≤ 2*(x-z)^2 + 2*(z-y)^2 := by
    linarith only [sq_nonneg (x+y-2*z)]
  have h1 := sum_le_sum (s:=univ) fun i _ => hd (a i^2) (b i^2) (c i^2)
  have h2 := sum_le_sum (s:=univ) fun i _ => hd |a i| (b i) (c i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h1 h2
  have hh := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold cost
  simp only [abs_of_nonneg (hc _),div_eq_mul_inv] at hh ⊢
  linarith only [hh,h1]

theorem pad_range (hm : 0 < m) (j : Fin (m+1)) :
    (↑(m+1:ℕ):ℝ)^2 * cost (pad j) (flat (m+1)) ∈ Set.Icc (1:ℝ) 4 := by
  have he : (↑(m+1:ℕ):ℝ)/m ∈ Set.Icc (1:ℝ) 2 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    push_cast;constructor <;> linarith
  constructor
  · apply he.1.trans
    rw [← pad_C hm j,offset_quartic]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold cost
    apply le_add_of_le_of_nonneg _ (by positivity)
    simp only [flat,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _),defect,le_refl]
  · have hu := flat_cost_le (pad j)
    rw [pad_C hm j] at hu
    linarith only [hu,he.2]

theorem padCost_range (hm : 0 < m) :
    (↑(m+1:ℕ):ℝ)^2 * padCost (flat (m+1)) ∈ Set.Icc (1:ℝ) 4 := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => cost (flat (m+1)) (pad j))
  rw [padCost,hj,cost_swap _ _ (fun _ => by unfold flat;positivity) (pad_nonneg j)]
  exact pad_range hm j

theorem padCost_nn (a : Fin (m+1) → ℝ) : 0 ≤ padCost a :=
  le_inf' _ _ fun _ _ => cost_nonneg ..

theorem cost_compare (hm : 0 < m) (a : Fin (m+1) → ℝ) :
    let s := (↑(m+1:ℕ):ℝ)^2
    let f := s*cost a (flat (m+1))
    let g := s*padCost a
    f ≤ 2*g+8 ∧ g ≤ 2*f+8 := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => cost a (pad j))
  dsimp only [padCost]
  rw [hj]
  have h1 := (pad_range hm j).2
  have h2 := cost_via a (flat (m+1)) (pad j) (pad_nonneg j)
  have h3 := cost_triangle a (pad j) (pad_nonneg j)
  have h4 := sq_nonneg (↑(m+1:ℕ):ℝ)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h2 h4,h1]
  · linarith only [mul_le_mul_of_nonneg_left h3 h4,h1]

end EK.Transition
