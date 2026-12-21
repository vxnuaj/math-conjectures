module
public import PlanarCover.Crossing
/-! A uniform linear energy estimate over a slab of thickness proportional to k^(1/3). -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X K : Finset V} {f : V → ℚ} {r l : V → ℕ}
variable {k m i : ℕ} {J : Finset ℕ}

lemma once (r : V → ℕ) (K : Finset V) (z : V → V → ℚ) (J : Finset ℕ) (u v : V) :
    (∑ i ∈ J, rect (slice r K i) z u v ^ 2) ≤ z u v ^ 2 := by
  by_cases h : ∃ i ∈ J, u ∈ slice r K i
  · obtain ⟨i,hi,a⟩ := h
    have n (j) (ne : j ≠ i) : u ∉ slice r K j := disjoint_left.mp (separates (Ne.symm ne)) a
    rw [sum_eq_single_of_mem i hi (fun j _ ne => by simp [rect,n j ne])]
    unfold rect
    split
    · exact le_rfl
    simpa using sq_nonneg (z u v)
  have n (i) (hi : i ∈ J) : u ∉ slice r K i := fun e => h ⟨i,hi,e⟩
  rw [sum_eq_zero (fun i hi => by simp [rect,n i hi])]
  exact sq_nonneg _

variable [Fintype V]

def spent (K : Finset V) (z : V → V → ℚ) := ∑ u, ∑ v, rect K z u v ^ 2

lemma spent_all (sym : Sym G) (f : V → ℚ) (r : V → ℕ) (K : Finset V) (J : Finset ℕ) :
    ∑ i ∈ J, spent (slice r K i) (flow G f) ≤ E G f / 2 := by
  unfold spent
  rw [sum_comm,dissipation sym]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun v _ => once _ _ _ _ _ _

lemma choose_pair (sym : Sym G) (f : V → ℚ) (r : V → ℕ)
    (pk : 0 < k) (pm : 0 < m) (small : K.card ≤ 15*k/2) :
    ∃ i ∈ range (2*m-1), (slice r K i).card*m ≤ 8*k ∧
      (m:ℚ)*spent (slice r K i) (flow G f) ≤ E G f / 2 := by
  obtain ⟨J,sub,l,t⟩ := many r (show K.card < 4*(2*k) by omega) pm
  have p : (m:ℚ) ≤ J.card := by exact_mod_cast l
  have h : ∑ i ∈ J, (m:ℚ)*spent (slice r K i) (flow G f) ≤ ∑ _i ∈ J, E G f / 2 := by
    rw [← mul_sum,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (spent_all sym f r K J) (by positivity)).trans
      (mul_le_mul_of_nonneg_right p (div_nonneg (nn G f) (by norm_num)))
  obtain ⟨i,j,e⟩ := exists_le_of_sum_le (card_pos.mp (pm.trans_le l)) h
  exact ⟨i,sub j,by have := t i j; omega,e⟩

lemma price_rectangle (K : Finset V) (z : V → V → ℚ) (m : ℕ) :
    2*(m:ℚ)*(∑ u, ∑ v, rect K z u v) ≤
      (K.card:ℚ)^2 + (m:ℚ)^2 * spent K z := by
  have t : (∑ u, ∑ v, fee K K u v) = (K.card:ℚ)^2 := by
    simp [fee,ite_and,sum_ite_irrel,sq]
  rw [← t]
  unfold spent
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h : u ∈ K ∧ v ∈ K
  · simp only [rect,fee,if_pos h]
    linarith only [sq_nonneg (m*z u v-1)]
  simp [rect,fee,h]

omit [DecidableEq V] [Fintype V] in
lemma count_rect (pm : 0 < m) (scale : k ≤ m^3) (s : K.card*m ≤ 8*k) :
    (K.card:ℚ)^2 ≤ 64*k*m := by
  have n : K.card^2 ≤ 64*k*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    linarith only [Nat.mul_le_mul s s,Nat.mul_le_mul_left (64*k) scale]
  exact_mod_cast n

theorem ranked_energy (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) (pk : 0 < k) (pm : 0 < m)
    (scale : k ≤ m^3) (a : Heights G A B l (4*m)) :
    E G f ≤ 608*k := by
  obtain ⟨c,small,w⟩ := two_sides h o cl th
  obtain ⟨i,j,s,t⟩ := choose_pair h.sym f l pk pm small
  have e := paired_flux h a j c
  have b := price_rectangle (slice l (meeting G X A B f c) i) (flow G f) m
  have p : (0:ℚ) < m := by exact_mod_cast pm
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left w p.le,
    mul_le_mul_of_nonneg_left t p.le,b,count_rect pm scale s]

theorem power_slab (cl : Clean G) (th : Thin G k) (pk : 0 < k) (pm : 0 < m)
    (scale : k ≤ m^3) (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (a : Heights G A B l (4*m)) : Price G A B (738*k) := by
  have d : Disjoint A B := by
    refine disjoint_left.mpr fun x i j => ?_
    have := a.root _ i
    have := a.top _ j
    omega
  rw [show 738*(k:ℚ) = 608*k+130*k by ring]
  refine reduction cl th ca na cb nb d (by positivity) ?_
  intro H X r f s t y h o
  exact ranked_energy h o t y pk pm scale
    (l := l) ⟨a.root,a.top,fun u v e => a.lip u v (s u e)⟩

end Cover.Voltage.Slabs
end

