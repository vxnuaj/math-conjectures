import TablePrefixes
noncomputable section
open Finset Real
namespace Mass.Tables
open Info
abbrev Pair (n : ℕ) := Vec n × Vec n
variable {n : ℕ} {U : Finset (Pair n)} {q : Pair n → ℝ} {E : ℝ}

def changed (x : Pair n) := Edits.edits (x.1 - x.2)

def fee (n : ℕ) (E : ℝ) := if E = 0 then 0 else log (n+1:ℝ) + E*log (2*n)

structure Budget (U : Finset (Pair n)) (q : Pair n → ℝ) (E : ℝ) : Prop where
  ternary : ∀ x ∈ U, q x ≠ 0 → ∀ i, -1 ≤ (x.1-x.2) i ∧ (x.1-x.2) i ≤ 1
  cost : ∑ x ∈ U, changed x * q x ≤ E

theorem mixBudget {T : Finset ℝ} {w : ℝ → ℝ} {v : ℝ → Pair n → ℝ}
    (hw : OnSet T w) (hv : ∀ t ∈ T, Budget U (v t) E) :
    Budget U (mix T w v) E := by
  constructor
  · intro x hx nz
    obtain ⟨t,ht,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact (hv _ ht).ternary x hx (right_ne_zero_of_mul ne)
  rw [mix_expect]
  exact (sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hv _ ht).cost (hw.nn t))).trans
    (by rw [← sum_mul,hw.norm,one_mul])

theorem noEdits (hq : OnSet U q) (e : Budget U q 0) {x : Pair n} (hx : x ∈ U) (nx : q x ≠ 0) :
    x.1 = x.2 := by
  have nn (y : Pair n) (i : Fin n) :
      0 ≤ if (y.1-y.2) i = 0 then (0:ℝ) else 1 := by split <;> norm_num
  have p (y : Pair n) (_ : y ∈ U) : 0 ≤ changed y*q y :=
    mul_nonneg (sum_nonneg (s := univ) fun i _ => nn y i) (hq.nn y)
  have b := (single_le_sum p hx).trans e.cost
  have zero : changed x ≤ 0 := nonpos_of_mul_nonpos_left b ((hq.nn _).lt_of_ne nx.symm)
  apply sub_eq_zero.mp
  ext i
  have v := (single_le_sum (fun l _ => nn x l) (mem_univ i)).trans zero
  change (x.1-x.2) i = 0
  by_contra ne
  rw [if_neg ne] at v
  exact one_pos.not_ge v

theorem sparse (hn : 0 < n) (hq : OnSet U q) (e : Budget U q E) :
    H U q Prod.fst ≤ H U q Prod.snd + fee n E := by
  by_cases z : E = 0
  · subst E
    have eq : push U q Prod.fst = push U q Prod.snd := by
      funext y
      rw [push,push,sum_filter,sum_filter]
      refine sum_congr rfl fun x hx => ?_
      by_cases nz : q x = 0
      · simp [nz]
      rw [noEdits hq e hx nz]
    simp [entSame eq,fee]
  let A := U.filter fun x => q x ≠ 0
  have pos (x) (hx : x ∈ A) := (hq.nn x).lt_of_ne (mem_filter.mp hx).2.symm
  have ss (g : Pair n → ℝ) : ∑ x ∈ A, q x * g x = ∑ x ∈ U, q x * g x := by
    rw [show A = _ from rfl,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : q x = 0 <;> simp [h]
  have tot : ∑ x ∈ A, q x = 1 := by simpa [hq.norm] using ss (fun _ => 1)
  have near (x) (hx : x ∈ A) := e.ternary x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have a := Edits.sparseEntropy hn A q pos tot Prod.fst Prod.snd near
  have same (f : Pair n → Vec n) : Hfin (A.image f) (Edits.marg A q f) = H U q f := by
    apply entSame (B := A) (p := q) (f := f)
    funext y
    simp only [push,sum_filter,A]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : q x = 0 <;> simp [h]
  rw [same,same,ss (fun x => Edits.edits (x.1-x.2))] at a
  have b : ∑ x ∈ U, q x * changed x ≤ E := by
    simpa only [mul_comm] using e.cost
  unfold changed at b
  have lp : 0 ≤ log (2*n) := log_nonneg (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [fee,if_neg z]
  linarith only [a,mul_le_mul_of_nonneg_right b lp]
end Mass.Tables
