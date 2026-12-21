import SmallCaps.BoundaryList

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-- Entries of the odd list, in order of increasing excess. -/
def oddEntry : ℕ → ℕ × ℕ
  | 0 => (1,2)
  | 1 => (2,2)
  | 2 => (3,2)
  | 3 => (1,3)
  | 4 => (2,3)
  | i+5 => (1,i+4)

def stepH (j : ℕ) := (oddEntry j).1*charge (oddEntry j).2
def stepJ (j : ℕ) := (oddEntry j).1*response (oddEntry j).2
def oddLine (j : ℕ) (h : ℝ) := quoteOdd h 0 (stepH j) (stepJ j)

def nextCut (b : ℝ) := 32/9*(b-1)^2*b^3*(b+1)^3*(b+2)^2
def oddCut : ℕ → ℝ
  | 0 => 4608
  | 1 => 13824
  | 2 => 331776/13
  | 3 => 442368
  | 4 => 14745600/17
  | i+5 => nextCut (i+4)

theorem oddEntry_ok (j : ℕ) : Atom (oddEntry j).1 (oddEntry j).2 ∧ 1 ≤ (oddEntry j).1 := by
  rcases j with _|_|_|_|_|j <;> simp [oddEntry,Atom]

theorem Atom.entry (hp : Atom j k) (hj : 1 ≤ j) : ∃ i, oddEntry i=(j,k) := by
  unfold Atom at hp
  rcases lt_or_ge k 4 with h|h
  · have hk := hp.1
    interval_cases k
    · have hh : j ≤ 3 := by omega
      interval_cases j
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    have hh : j ≤ 2 := by omega
    interval_cases j
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  exact ⟨k-4+5,by rw [oddEntry]; congr 1 <;> omega⟩

theorem odd_list (h z : ℝ) : z ≤ boundary true h ↔ ∀ j, z ≤ oddLine j h := by
  rw [odd_prices]
  constructor
  · exact fun he j => he _ _ (oddEntry_ok j).1 (oddEntry_ok j).2
  intro he j k hp hj
  obtain ⟨i,hi⟩ := hp.entry hj
  simpa only [oddLine,stepH,stepJ,hi] using he i

theorem stepJ_pos (j : ℕ) : 0 < stepJ j :=
  mul_pos (by exact_mod_cast (oddEntry_ok j).2) (response_pos (oddEntry_ok j).1.1)

theorem stepJ_incr (j : ℕ) : stepJ j < stepJ (j+1) := by
  rcases j with _|_|_|_|_|j
  all_goals norm_num [stepJ,oddEntry,response,leverage]
  rw [← sub_pos]
  ring_nf
  positivity

theorem step_cut (j : ℕ) :
    16*(stepH (j+1)-stepH j)*stepJ j*stepJ (j+1) =
      3*oddCut j*(stepJ (j+1)-stepJ j) := by
  rcases j with _|_|_|_|_|j
  all_goals norm_num [stepH,stepJ,oddEntry,oddCut,nextCut,response,leverage,charge]
  ring

theorem cut_incr : StrictMono oddCut := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases j with _|_|_|_|_|j
  all_goals norm_num [oddCut,nextCut]
  gcongr <;> linarith

theorem step_difference (j : ℕ) (h : ℝ) :
    oddLine j h-oddLine (j+1) h =
      (stepJ (j+1)-stepJ j)/(8*stepJ j*stepJ (j+1))*(h^2-oddCut j) := by
  have h1 := stepJ_pos j
  have h2 := stepJ_pos (j+1)
  simp only [oddLine,quoteOdd,zero_add]
  field_simp
  linarith only [step_cut j]

theorem step_line_le (j : ℕ) (h : ℝ) :
    (oddLine j h ≤ oddLine (j+1) h ↔ h^2 ≤ oddCut j) ∧
    (oddLine (j+1) h ≤ oddLine j h ↔ oddCut j ≤ h^2) := by
  have ht := div_pos (sub_pos.mpr (stepJ_incr j))
    (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (stepJ_pos j)) (stepJ_pos (j+1)))
  constructor
  · rw [← sub_nonpos,step_difference,← sub_nonpos (a:=h^2)]
    constructor
    · intro hx
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) ht
    intro hx
    exact mul_nonpos_of_nonneg_of_nonpos ht.le hx
  rw [← sub_nonneg,step_difference,mul_nonneg_iff_of_pos_left ht,sub_nonneg]


theorem odd_selection (h : ℝ) (j : ℕ) :
    boundary true h=oddLine j h ↔ h^2 ≤ oddCut j ∧ ∀ i < j, oddCut i ≤ h^2 := by
  have hu := (odd_list h _).mp le_rfl
  constructor
  · intro he
    refine ⟨(step_line_le j h).1.mp (he ▸ hu (j+1)),?_⟩
    rintro i hi
    cases j with
    | zero => omega
    | succ j =>
      exact (cut_incr.monotone (show i ≤ j by omega)).trans
        ((step_line_le j h).2.mp (he ▸ hu j))
  rintro ⟨hh,hl⟩
  apply le_antisymm (hu j)
  rw [odd_list]
  intro i
  rcases le_total j i with hi|hi
  · induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans ((step_line_le i h).1.mpr (hh.trans (cut_incr.monotone hi)))
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih => exact ih.trans ((step_line_le i h).2.mpr (hl i hi))

theorem first_cut_exists (h : ℝ) : ∃ j, h^2 ≤ oddCut j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (h^2)
  refine ⟨j+5,hj.le.trans ?_⟩
  rw [oddCut,nextCut,← sub_nonneg]
  ring_nf
  positivity

theorem odd_explicit (h : ℝ) :
    boundary true h=oddLine (Nat.find (first_cut_exists h)) h := by
  rw [odd_selection]
  exact ⟨Nat.find_spec (first_cut_exists h),fun _ hi => le_of_not_ge (Nat.find_min (first_cut_exists h) hi)⟩

end SmallCaps.Grid

