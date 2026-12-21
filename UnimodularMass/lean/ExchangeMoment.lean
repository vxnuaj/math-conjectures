import ReplicaStart

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {k : ℕ}

theorem twoPerm {a b i j : Fin k} (ab : a ≠ b) (ij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin k), e a = i ∧ e b = j := by
  let d := Equiv.swap a i
  have e : i ≠ d b := by
    simpa only [d,Equiv.swap_apply_left] using d.injective.ne ab
  refine ⟨d.trans (Equiv.swap (d b) j),?_,?_⟩
  · rw [Equiv.trans_apply,show d a = i from Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne e ij]
  · exact Equiv.swap_apply_left _ _

section
variable {Ω : Type} (S : Finset Ω) (w : Ω → ℝ) (X : Ω → Fin k → ℝ) {v c : ℝ}

/-- The second moment of a linear combination when the raw moments
have a common diagonal and a common off-diagonal value. -/
theorem exchangeMoment (diag : ∀ i, ∑ x ∈ S, X x i ^ 2 * w x = v)
    (off : ∀ i j, i ≠ j → ∑ x ∈ S, X x i * X x j * w x = c) (a : Fin k → ℝ) :
    ∑ x ∈ S, (∑ j, a j * X x j)^2 * w x =
    (v-c) * (∑ i, a i ^ 2) + c * (∑ i, a i)^2 := by
  have e (i j : Fin k) :
      ∑ x ∈ S, (a i * X x i) * (a j * X x j) * w x =
        (if i = j then (v-c) * a i ^ 2 else 0) + c * a i * a j := by
    rw [sum_congr rfl (g := fun x => (a i*a j)*(X x i * X x j * w x))
      (fun x _ => by ring),← mul_sum]
    by_cases h : i = j
    · subst j
      simp only [← sq,diag,if_true]; ring
    rw [off i j h,if_neg h]; ring
  simp only [sq (∑ j, a j * X _ j),sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ i, ∑ x ∈ S, ∑ j, a i * X x i * (a j * X x j) * w x =
      ∑ j, ∑ x ∈ S, a i * X x i * (a j * X x j) * w x from fun _ => sum_comm, e]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul,sq (∑ j, a j)]
  ring

theorem offLower (nn : ∀ x ∈ S, 0 ≤ w x)
    (diag : ∀ i, ∑ x ∈ S, X x i ^ 2 * w x = v)
    (off : ∀ i j, i ≠ j → ∑ x ∈ S, X x i * X x j * w x = c) (hk : 0 < k) :
    (v - c) * (k - 1:ℝ) ≤ k * v := by
  have e := exchangeMoment S w X diag off (fun _ => 1)
  have p : (0:ℝ) ≤ _ := (sum_nonneg (s := S) (fun x hx => mul_nonneg
      (sq_nonneg (∑ j, (1:ℝ)*X x j)) (nn x hx))).trans_eq e
  simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  linarith
end

variable {n r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r} {a : Param n}

def entry (p : Fin n → Law) (i : Fin n) (x : Sheet n k) (j : Fin k) :=
  Trunc.x (p i) (x i j)

theorem common (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (i : Fin n) (s t : Fin k) (ne : s ≠ t) :
    (∀ j : Fin k, av A p l u b a (fun x : Sheet n k => entry p i x j ^ 2) =
      av A p l u b a (fun x => entry p i x s ^ 2)) ∧
    (∀ j j' : Fin k, j ≠ j' →
      av A p l u b a (fun x : Sheet n k => entry p i x j * entry p i x j') =
      av A p l u b a (fun x => entry p i x s * entry p i x t)) := by
  constructor
  · intro j
    simpa only [entry,perm,Equiv.swap_apply_left] using exchange A p l u b a
      (Equiv.swap s j) (fun x => entry p i x s ^ 2)
  intro j j' h
  obtain ⟨e,e₁,e₂⟩ := twoPerm ne h
  simpa only [entry,perm,e₁,e₂] using exchange A p l u b a e
    (fun x => entry p i x s * entry p i x t)
end Mass.Replicas
