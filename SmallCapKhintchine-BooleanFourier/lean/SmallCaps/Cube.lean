import SmallCaps.Walk

noncomputable section
namespace SmallCaps
open Finset Real
variable {n k : ℕ} {a : Vec n} {s : Finset (Fin n)}

def flip (i : Fin n) : Equiv.Perm (Cube n) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem E_pair (i : Fin n) (f : Cube n → ℝ) :
    2 * E f = E (fun x => f x + f (flip i x)) := by
  rw [E_add, E, E, Equiv.sum_comp, two_mul]

theorem X_flip (i : Fin n) (x : Cube n) : X (flip i x) i = -X x i := by
  cases h : x i <;> simp [X, flip, h]

theorem block_flip {i : Fin n} (hi : i ∉ s) (a : Vec n) (x : Cube n) :
    block s a (flip i x) = block s a x := by
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [X, flip, h]

def bin (k : ℕ) (F : ℝ → ℝ) :=
  ∑ j ∈ range (k+1), (k.choose j : ℝ) * F (2*j - k)

theorem bin_step (k : ℕ) (F : ℝ → ℝ) :
    bin (k+1) F = bin k (fun z => F (z+1)+F (z-1)) := by
  unfold bin
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
    mul_add, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
  have e : ∀ j : ℕ, 2*(j:ℝ)+2*1-(k+1) = 2*j-k+1 := fun _ => by ring
  simp only [e]
  rw [add_assoc]
  congr 1
  rw [sum_range_succ' (fun j : ℕ => (k.choose j : ℝ) * F (2*j-k-1)) k]
  rw [sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.cast_add]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [show 2*((j:ℝ)+1)-k-1 = 2*j-k+1 by ring]
  · ring_nf

theorem block_law (s : Finset (Fin n)) (a : Vec n) (F : ℝ → ℝ) :
    E (fun x => F (block s a x)) = bin s.card F / 2^s.card := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp [E, block, bin, Cube]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, bin_step, pow_succ, div_mul_eq_div_div,
      ← ih]
    apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [mul_comm, E_pair i]
    congr 1
    funext x
    have h : sg (a i) * X x i = 1 ∨ sg (a i) * X x i = -1 := by
      unfold sg X
      split <;> split <;> simp
    have hx : ∀ y, block (insert i s) a y = sg (a i) * X y i + block s a y :=
      fun _ => sum_insert hi
    rw [hx,hx,block_flip hi,X_flip,mul_neg]
    rcases h with h|h <;> rw [h] <;> ring_nf

theorem block_parity (s : Finset (Fin n)) (a : Vec n) (x : Cube n) :
    ∃ l : ℕ, block s a x = 2*l - s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [block]⟩
  | @insert i s hi ih =>
    obtain ⟨l,hl⟩ := ih
    have hx : block (insert i s) a x = sg (a i) * X x i + block s a x := sum_insert hi
    rw [hx, hl, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have h : sg (a i) * X x i = 1 ∨ sg (a i) * X x i = -1 := by
      unfold sg X
      split <;> split <;> simp
    rcases h with h|h
    · exact ⟨l+1, by rw [h]; push_cast; ring⟩
    · exact ⟨l, by rw [h]; ring⟩

theorem block_gap (ho : Odd s.card) (a : Vec n) (x : Cube n) :
    1 ≤ |block s a x| := by
  obtain ⟨l,hl⟩ := block_parity s a x
  obtain ⟨j,hj⟩ := ho
  rw [hl, hj]
  push_cast
  rcases lt_or_ge j l with h|h
  · have h' : (j:ℝ)+1 ≤ l := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ 2*l-(2*j+1)) (le_abs_self _)
  · have h' : (l:ℝ) ≤ j := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ -(2*l-(2*j+1))) (neg_le_abs _)


def pivot (z : ℝ) : ℝ := (sg (z+1) - sg (z-1))/2

theorem pivot_at (l j : ℕ) :
    pivot (2*j-((2*l : ℕ):ℝ)) = if j = l then 1 else 0 := by
  push_cast
  rcases lt_trichotomy j l with h|h|h
  · have h' : (j:ℝ)+1 ≤ l := by exact_mod_cast h
    unfold pivot sg
    rw [if_neg (by linarith), if_neg (by linarith), if_neg h.ne]
    norm_num
  · subst j; norm_num [pivot, sg]
  · have h' : (l:ℝ)+1 ≤ j := by exact_mod_cast h
    unfold pivot sg
    rw [if_pos (by linarith), if_pos (by linarith), if_neg h.ne']
    norm_num

theorem pivot_mean (a : Vec n) (hs : s.card = k-1) (ho : Odd k) :
    E (fun x => pivot (block s a x)) = u k := by
  obtain ⟨l,rfl⟩ := ho
  rw [block_law, hs, u, show 2*l+1-1=2*l by omega, show (2*l+1)/2=l by omega]
  unfold bin
  simp only [pivot_at, mul_ite, mul_one, mul_zero, sum_ite_eq',
    if_pos (show l ∈ range (2*l+1) from mem_range.mpr (by omega))]

theorem majority_coeff (a : Vec n) (hs : s.card = k) (ho : Odd k) (i : Fin n) :
    coeff (fun x => sg (block s a x)) i = if i ∈ s then sg (a i) * u k else 0 := by
  unfold coeff
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [E_pair i]
  by_cases hi : i ∈ s
  · rw [if_pos hi, ← pivot_mean (s := s.erase i) a ((card_erase_of_mem hi).trans
      (congrArg (fun q => q-1) hs)) ho, ← E_mul, ← E_mul]
    congr 1
    funext x
    have he : ∀ y, block s a y = block (s.erase i) a y + sg (a i) * X y i :=
      fun _ => (sum_erase_add _ _ hi).symm
    dsimp only
    rw [he, he, block_flip (notMem_erase _ _), X_flip]
    have hv : sg (a i) = 1 ∨ sg (a i) = -1 := by unfold sg; split <;> simp
    have hx : X x i = 1 ∨ X x i = -1 := by unfold X; split <;> simp
    unfold pivot
    rcases hv with hv|hv <;> rcases hx with hx|hx <;> rw [hv,hx] <;> ring_nf
  · rw [if_neg hi]
    simp [block_flip hi, X_flip, E]

theorem block_correlation (a : Vec n) (hs : s.card = k) (ho : Odd k) :
    E (fun x => sg (block s a x) * lin a x) = mass s a * u k := by
  rw [support_identity a (fun x => sg (block s a x))]
  simp only [majority_coeff a hs ho, mul_ite, mul_zero, ← mul_assoc,
    mul_comm (a _) (sg _), sg_mul, sum_ite_mem, univ_inter, mass, sum_mul]

theorem flat_stats {f : Cube n → ℝ} (ho : Odd k)
    (hs : s.card = k) (he : ∀ i, |a i| = if i ∈ s then 1 / √(k:ℝ) else 0)
    (hf : ∀ x, f x = sg (lin a x)) :
    moment a = M k ∧ W f = V k ∧ cap (coeff f) (u k) := by
  have hk := ho.pos
  have hkr : 0 < (k:ℝ) := by positivity
  have hkp := Real.sqrt_pos_of_pos hkr
  have ef : f = fun x => sg (block s a x) := funext fun x =>
    (hf x).trans (lin_flat hkr he x)
  have hc : ∀ i, |coeff f i| = if i ∈ s then u k else 0 := by
    intro i
    rw [ef, majority_coeff _ hs ho]
    split
    · rw [abs_mul, abs_of_pos (u_pos hk)]
      unfold sg
      split <;> simp
    · exact abs_zero
  refine ⟨?_,?_,?_⟩
  · have e := block_correlation a hs ho
    simp only [← lin_flat hkr he, sg_mul] at e
    rw [moment, e, mass, M]
    simp only [he, sum_ite_mem, inter_self, sum_const, nsmul_eq_mul, hs]
    congr 1
    rw [← mul_div_assoc, mul_one, div_eq_iff hkp.ne', ← sq, Real.sq_sqrt hkr.le]
  · rw [W, normSq, V_formula]
    simp_rw [← sq_abs (coeff f _), hc]
    simp [ite_pow, sum_ite_mem, hs]
  · intro i
    rw [hc]
    split
    · exact le_rfl
    · exact (u_pos hk).le

theorem canonical (ho : Odd k) :
    ∃ a : Vec k, normSq a = 1 ∧ flat k a ∧ cap a (1 / √(k:ℝ)) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
  have h := Real.sqrt_pos_of_pos hp
  refine ⟨fun _ => 1 / √(k:ℝ), ?_, ⟨univ, by simp, fun i => ?_⟩,fun i => ?_⟩
  · simp only [normSq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_pow, Real.sq_sqrt hp.le, one_pow]
    field_simp
  · simp [abs_of_pos h]
  · simp [abs_of_pos h]

end SmallCaps
