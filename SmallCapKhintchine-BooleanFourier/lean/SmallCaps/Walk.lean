import SmallCaps.Local

noncomputable section
open Real Finset
namespace SmallCaps

theorem u_pos {k : ℕ} (hk : 0 < k) : 0 < u k := by
  have h := Nat.choose_pos (show k/2 ≤ k-1 by omega)
  unfold u
  positivity

theorem M_pos {k : ℕ} (hk : 0 < k) : 0 < M k :=
  mul_pos (Real.sqrt_pos_of_pos (by positivity)) (u_pos hk)

theorem u_step {m : ℕ} (hm : Odd m) :
    u (m+2) * (m+1) = u m * m := by
  obtain ⟨l,rfl⟩ := hm
  have h := Nat.add_one_mul_choose_eq (2*l) l
  have h' : (2*l+1).choose (l+1) = (2*l+1).choose l := by
    rw [← Nat.choose_symm (show l ≤ 2*l+1 by omega), show 2*l+1-l=l+1 by omega]
  change (2*l+1) * (2*l).choose l = (2*l+1).choose (l+1) * (l+1) at h
  have hR := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hR
  unfold u
  rw [show (2*l+1+2-1) = 2*l+1+1 by omega, show (2*l+1+2)/2=l+1 by omega,
    show 2*l+1-1=2*l by omega, show (2*l+1)/2=l by omega, Nat.choose_succ_succ',
    ← h', pow_succ, pow_succ]
  push_cast
  field_simp
  linarith only [hR]

theorem V_formula (m : ℕ) : V m = m * u m ^ 2 := by
  rw [V,M,mul_pow, Real.sq_sqrt (by positivity)]

theorem V_step {m : ℕ} (hm : Odd m) :
    V (m+2) * ((m:ℝ)+1)^2 = V m * (((m:ℝ)+1)^2-1) := by
  rw [V_formula,V_formula,mul_assoc,← mul_pow,u_step hm]
  push_cast
  ring

theorem M_step {m : ℕ} (hm : Odd m) : M (m+2) < M m := by
  have hp := M_pos (show 0 < m from hm.pos)
  have hp' := M_pos (show 0 < m+2 by omega)
  have hv : V (m+2) < V m := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ((m:ℝ)+1))
    rw [V_step hm]
    exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hp)
  exact (sq_lt_sq₀ hp'.le hp.le).mp hv

theorem M_strict {k m : ℕ} (hm : Odd m) (hk : Odd k) (hlt : m < k) : M k < M m := by
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨b,rfl⟩ := hk
  have hd : StrictAnti (fun i : ℕ => M (2*i+1)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    change M (2*(i+1)+1) < M (2*i+1)
    rw [show 2*(i+1)+1=2*i+1+2 by omega]
    exact M_step ⟨i,rfl⟩
  exact hd (show a < b by omega)

def Decrease (m : ℕ) : Prop :=
  ∀ k, Odd k → m+2 ≤ k → M k ≤ M (m+2) ∧ (M (m+2) ≤ M k → k = m+2)

theorem decrease {m : ℕ} (hm : Odd m) : Decrease m := by
  have ho : Odd (m+2) := by obtain ⟨l,rfl⟩ := hm; exact ⟨l+1, by omega⟩
  intro k hk h
  rcases h.eq_or_lt with e|e
  · subst k; exact ⟨le_rfl,fun _ => rfl⟩
  have aux := M_strict ho hk e
  exact ⟨aux.le,fun ha => (aux.not_ge ha).elim⟩

end SmallCaps
