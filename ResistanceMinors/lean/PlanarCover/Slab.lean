module
public import PlanarCover.Deletes
/-! Averaging voltages in a slab. Each exceptional edge is paid at most once. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B K : Finset V} {J : Finset ℕ} {m k p i : ℕ} {r : V → ℕ}

lemma sum_square (j : 0 < J.card) (u : ℕ → ℚ) :
    (∑ i ∈ J, u i)^2 ≤ (J.card:ℚ)*∑ i ∈ J, (u i)^2 := by
  let a : ℚ := (∑ i ∈ J, u i) / J.card
  have pos : (0:ℚ) < J.card := by exact_mod_cast j
  have eq : ∑ i ∈ J, u i = a*J.card := (div_mul_cancel₀ _ pos.ne').symm
  have t : 0 ≤ ∑ i ∈ J, ((u i)^2-2*a*u i+a^2) :=
    sum_nonneg fun i _ => by linarith only [sq_nonneg (u i-a)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,eq,sum_const,nsmul_eq_mul] at t
  rw [eq]
  linarith only [mul_nonneg pos.le t]

def normal (X : Finset V) (f : V → ℚ) (x y : V) :=
  if x ∈ X ∧ y ∈ X then 0 else f x-f y

def spike (X : Finset V) (f : V → ℚ) (x y : V) :=
  if x ∈ X ∧ y ∈ X then f x-f y else 0

def mean (J : Finset ℕ) (f : ℕ → V → ℚ) (x : V) := (∑ i ∈ J, f i x) / J.card

variable {f : ℕ → V → ℚ}

omit [DecidableEq V] in
lemma mean_fixed (j : 0 < J.card) (hf : ∀ i ∈ J, Fixed A B (f i)) : Fixed A B (mean J f) := by
  have pos : (0:ℚ) < J.card := by exact_mod_cast j
  constructor
  · intro x hx
    unfold mean
    rw [sum_congr rfl (fun i hi => (hf i hi).one _ hx),sum_const,nsmul_eq_mul,
      mul_one,div_self pos.ne']
  · intro x hx
    unfold mean
    rw [sum_eq_zero (fun i hi => (hf i hi).zero _ hx),zero_div]
  · intro x
    refine ⟨div_nonneg (sum_nonneg fun i hi => ((hf i hi).range x).1) pos.le,
      (div_le_iff₀ pos).mpr ?_⟩
    simpa using (sum_le_sum (s := J) (fun i hi => ((hf i hi).range x).2))

lemma spike_bound (r : V → ℕ) (K : Finset V) (hf : ∀ i ∈ J, Fixed A B (f i)) (x y : V) :
    (∑ i ∈ J, spike (slice r K i) (f i) x y)^2 ≤ ∑ i ∈ J, fee (slice r K i) (slice r K i) x y := by
  by_cases h : ∃ i ∈ J, x ∈ slice r K i ∧ y ∈ slice r K i
  · obtain ⟨i,hi,a,b⟩ := h
    have n (l) (_ : l ∈ J) (ne : l ≠ i) : x ∉ slice r K l :=
      disjoint_left.mp (separates (Ne.symm ne)) a
    rw [sum_eq_single_of_mem i hi (fun l hl ne => by simp [spike,n l hl ne]),
      sum_eq_single_of_mem i hi (fun l hl ne => by simp [fee,n l hl ne])]
    simp only [spike,fee,if_pos (show x ∈ slice r K i ∧ y ∈ slice r K i from ⟨a,b⟩)]
    have z := (hf i hi).range x
    have t := (hf i hi).range y
    have e : 0 ≤ 1-(f i x-f i y) := by linarith
    have g : 0 ≤ 1+(f i x-f i y) := by linarith
    linarith only [mul_nonneg e g]
  · have s (i) (hi : i ∈ J) : ¬(x ∈ slice r K i ∧ y ∈ slice r K i) := fun g => h ⟨i,hi,g⟩
    rw [sum_eq_zero (fun i hi => by simp [spike,s i hi]),sum_eq_zero (fun i hi => by simp [fee,s i hi])]
    norm_num

lemma edge_bound (r : V → ℕ) (K : Finset V) (j : 0 < J.card)
    (hf : ∀ i ∈ J, Fixed A B (f i)) (x y : V) :
    (J.card:ℚ)^2*(mean J f x-mean J f y)^2 ≤
    2*J.card*(∑ i ∈ J, (normal (slice r K i) (f i) x y)^2) +
      2*∑ i ∈ J, fee (slice r K i) (slice r K i) x y := by
  let a := fun i => normal (slice r K i) (f i) x y
  let b := fun i => spike (slice r K i) (f i) x y
  have pos : (0:ℚ) < J.card := by exact_mod_cast j
  have eq : (J.card:ℚ) * (mean J f x-mean J f y) = (∑ i ∈ J, a i) + ∑ i ∈ J, b i := by
    unfold mean
    rw [← sub_div,mul_div_cancel₀ _ pos.ne',← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a b normal spike
    split <;> simp
  rw [← mul_pow,eq]
  have w : (∑ i ∈ J, b i)^2 ≤ ∑ i ∈ J, fee (slice r K i) (slice r K i) x y :=
    spike_bound r K hf _ _
  change _ ≤ 2*J.card*(∑ i ∈ J, (a i)^2) + _
  linarith only [sum_square j a,w,sq_nonneg ((∑ i ∈ J, a i) - ∑ i ∈ J, b i)]

variable [Fintype V]

lemma cut_energy (X : Finset V) (f : V → ℚ) :
    (∑ x, ∑ y ∈ G x, (normal X f x y)^2) = E (cut G X) f := by
  unfold E cut
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold normal
  split_ifs <;> norm_num

omit [DecidableEq V] in
lemma across (u : ℕ → V → V → ℚ) (J : Finset ℕ) :
    (∑ x, ∑ y ∈ G x, ∑ i ∈ J, u i x y) = ∑ i ∈ J, total G (u i) := by
  simp_rw [total]
  rw [sum_comm (s := J)]
  exact sum_congr rfl fun _ _ => sum_comm


lemma one_charge (pos : 0 < m) (scale : k ≤ p*m^3) (b : K.card*m ≤ 4*k) :
    total G (fee K K) ≤ 16*p*k*(m:ℚ) := by
  have h : K.card*K.card ≤ 16*p*k*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    have t := Nat.mul_le_mul b b
    have j := Nat.mul_le_mul_right (16*k) scale
    linarith only [t,j]
  have w := amount (G := G) (Q := K) (p := K.card) (k := K.card)
    (P := K) (fun _ _ => card_le_card inter_subset_right) le_rfl
  exact w.trans (by exact_mod_cast h)

lemma price_mean (hf : ∀ i ∈ J, Fixed A B (f i)) (pos : 0 < m)
    (size : m ≤ J.card) (scale : k ≤ p*m^3)
    (small : ∀ i ∈ J, (slice r K i).card*m ≤ 4*k)
    (pay : ∀ i ∈ J, E (cut G (slice r K i)) (f i) ≤ 46*p*k) :
    E G (mean J f) ≤ 124*p*k := by
  have j := pos.trans_le size
  let n := (J.card:ℚ)
  let a := fun (i : ℕ) (x y : V) => (normal (slice r K i) (f i) x y)^2
  let b := fun (i : ℕ) => fee (slice r K i) (slice r K i)
  have one (i) (hi : i ∈ J) : total G (a i) ≤ 46*p*k :=
    (cut_energy _ _).trans_le (pay _ hi)
  have two (i) (hi : i ∈ J) : total G (b i) ≤ 16*p*k*n :=
    (one_charge pos scale (small _ hi)).trans
      (mul_le_mul_of_nonneg_left (by unfold n; exact_mod_cast size) (by positivity))
  have h : n^2*E G (mean J f) ≤ 2*n*(∑ i ∈ J, total G (a i)) +
      2*∑ i ∈ J, total G (b i) := by
    rw [← across,← across]
    unfold E
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact edge_bound r K j hf x y
  have p1 := sum_le_sum one
  have p2 := sum_le_sum two
  rw [sum_const,nsmul_eq_mul] at p1 p2
  have t : 0 < n := by unfold n; exact_mod_cast j
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  unfold n at *
  linarith only [h,mul_le_mul_of_nonneg_left p1 t.le,p2]

/-- A unit voltage across a slab of thickness 4m costs at most 62pk,
independently of the sizes of the connected terminals. -/
theorem slab (cl : Clean G) (th : Thin G k) (pk : 0 < k) (pp : 3 ≤ p)
    (big : 24*k*2^p < 3^p) (pm : 0 < m) (scale : k ≤ p*m^3)
    (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (h : Heights G A B r (4*m)) : Price G A B (124*p*k) := by
  have d : Disjoint A B := by
    refine disjoint_left.mpr fun x t u => ?_
    have v := h.root _ t
    have j := h.top _ u
    omega
  obtain ⟨J,s,t,l⟩ := many r (kernel_size cl.2 th pk big ca cb d) pm
  have q (i : ℕ) (hi : i ∈ J) :=
    slice_trial cl th pp ca na cb nb d h i (s hi)
  unfold Price at q
  choose! f hf e using q
  exact ⟨mean J f,mean_fixed (pm.trans_le t) hf,price_mean hf pm t scale l e⟩

end Cover.Voltage.Slabs
end

