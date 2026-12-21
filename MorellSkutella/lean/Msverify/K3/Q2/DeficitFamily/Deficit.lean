/- A negative answer to Q2-08 with fixed demands (9,9,5). -/
import Msverify.K3.Q2.DeficitFamily.Flow

namespace Msverify.K3.Q2.DeficitFamily
open Foundation

variable (n : ℕ)

def S : Finset (Node n) := Finset.univ.filter fun v => v.val < 10*n ∧ v.val % 2 = 1

theorem loc_mem (i : Fin n) (j : Fin 11) :
    loc i j ∈ S n ↔ j.val % 2 = 1 := by
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,loc]
  omega

theorem port_out (j : Fin 5) : port n j ∉ S n := by
  fin_cases j <;> simp +decide [port,S]

def enters (j : Fin 17) : Prop := (left j).val % 2 ≠ 1 ∧ (right j).val % 2 = 1
def exits (j : Fin 17) : Prop := (left j).val % 2 = 1 ∧ (right j).val % 2 ≠ 1

instance (j : Fin 17) : Decidable (enters j) := by unfold enters; infer_instance
instance (j : Fin 17) : Decidable (exits j) := by unfold exits; infer_instance

theorem entry_lower :
    ∑ a ∈ inCut (tail n) (head n) (S n), (X n).undiscountedLower a = 5 * (n : ℤ) := by
  unfold inCut
  rw [Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hz : (∑ e : Fin 5, if tail n (.inr e) ∉ S n ∧ head n (.inr e) ∈ S n then
      (X n).undiscountedLower (.inr e) else 0) = 0 := by simp [tail,head,port_out]
  have hi (i : Fin n) :
      (∑ j, if tail n (.inl (i,j)) ∉ S n ∧ head n (.inl (i,j)) ∈ S n then
        (X n).undiscountedLower (.inl (i,j)) else 0) = 5 := by
    simp only [tail,head,loc_mem,lower_eq,count,U,join]
    exact (show (∑ j, if enters j then
      (if 200 < block 0 j + block 1 j + block 2 j then (1:ℤ) else 0) else 0) = 5 by decide +kernel)
  simp_rw [hz,hi]
  simp [mul_comm]

theorem exit_count : (outCut (tail n) (head n) (S n)).card = 4*n := by
  suffices h : ((outCut (tail n) (head n) (S n)).card : ℤ) = (4:ℤ)*n by exact_mod_cast h
  unfold outCut
  rw [← Finset.sum_boole (R := ℤ), Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hz : (∑ e : Fin 5, if tail n (.inr e) ∈ S n ∧ head n (.inr e) ∉ S n then
      (1 : ℤ) else 0) = 0 := by simp [tail,head,port_out]
  have hi (i : Fin n) :
      (∑ j, if tail n (.inl (i,j)) ∈ S n ∧ head n (.inl (i,j)) ∉ S n then
        (1 : ℤ) else 0) = 4 := by
    simp only [tail,head,loc_mem]
    exact (show (∑ j, if exits j then (1 : ℤ) else 0) = 4 by decide +kernel)
  simp_rw [hz,hi]
  simp [mul_comm]

theorem all_mid (a : Arc n) (ha : a ∈ outCut (tail n) (head n) (S n)) :
    (X n).Mid a := by
  refine ⟨?_,(supported n a).2⟩
  rw [aggregate]
  rcases a with ⟨i,j⟩|e
  · have h : exits j := by simpa [exits,tail,head,outCut,loc_mem] using ha
    have he : ∀ j, exits j → 9 * block 0 j + 9 * block 1 j + 5 * block 2 j = 1795 := by
      decide +kernel
    have hm : mass n (.inl (i,j)) = 1795 := he j h
    rw [hm]
    change (5 : ℝ) ≤ _
    norm_num
  · simp [outCut,tail,port_out] at ha

theorem deficit : baselineDeficit (X n) (S n) = (n : ℤ) := by
  have hcard : (thinExits (X n) (S n)).card + (midExits (X n) (S n)).card = 4*n := by
    rw [← Finset.card_union_of_disjoint (thinExits_disjoint_midExits _ _),
      thinExits_union_midExits _ _ (finite n (S n)), exit_count]
  have hs : ∑ v ∈ S n, lowerSupply (tail n) (head n) (K n) v = 0 := by
    have h₀ : (K n).source ∉ S n := port_out n 0
    have ht (i) : (K n).terminal i ∉ S n := port_out n (goal i)
    rw [lowerSupply_sum]
    simp [h₀,ht]
  unfold baselineDeficit
  rw [hs,entry_lower]
  omega

/-- The uniform bound asked for in Q2-08. -/
def AbsoluteBound : Prop :=
  ∃ C : ℕ, ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (I : K3Instance u v) (Y : K3FractionalFlow u v I),
    MQOne I → I.OpenRegime → ∀ W : Finset V, FiniteCap Y W → baselineDeficit Y W ≤ (C : ℤ)

theorem unbounded : ¬ AbsoluteBound := by
  rintro ⟨C,hC⟩
  have h := hC _ _ _ _ (K (C+1)) (X (C+1)) (regime _).1 (regime _).2
    (S _) (finite _ _)
  rw [deficit] at h
  omega

end Msverify.K3.Q2.DeficitFamily
