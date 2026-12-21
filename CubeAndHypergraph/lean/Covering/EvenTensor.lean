import Covering.Template
/-! Counting integral covers using balanced arrays. -/
open Finset
noncomputable section
namespace Covers.Lower
open Classical
variable {I X Y J : Type} [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype Y] [Fintype J]

def load (F : Y → J → X) (x : X) : ℕ := ∑ y, count fun j => F y j = x

def run (F : I → Y → J → X) (y : I → Y) (j : I → J) (i : I) := F i (y i) (j i)

lemma load_run (F : I → Y → J → X) (x : I → X) :
    load (run F) x = ∏ i, load (F i) (x i) := by
  unfold load
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold count
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [@Fintype.prod_boole I ℕ _ _ (fun i => F i (y i) (j i) = x i) (fun _ => Classical.propDecidable _)]
  simp only [run,funext_iff]
  split <;> simp_all

lemma total_load (F : Y → J → X) (T : Finset X)
    (sub : ∀ y j, F y j ∈ T) (P : X → Prop) :
    ∑ y, count (fun j => P (F y j)) = ∑ x ∈ T with P x, load F x := by
  rw [show (∑ x ∈ T with P x, load F x) =
    ∑ y, ∑ x ∈ T with P x, count (fun j => F y j = x) from sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let U := univ.filter fun j => P (F y j)
  have h : ∀ j ∈ U, F y j ∈ T.filter P :=
    fun j hj => mem_filter.mpr ⟨sub y j,(mem_filter.mp hj).2⟩
  have e := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [count_eq,← e]
  refine sum_congr rfl fun x hx => ?_
  rw [count_eq]
  apply congrArg Finset.card
  ext j
  simp only [U,mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp (fun he => he.symm ▸ (mem_filter.mp hx).2)

lemma even_test (F : Y → J → X) (T : Finset X) (sub : ∀ y j, F y j ∈ T)
    (same : ∀ x ∈ T, ∀ z ∈ T, load F x = load F z)
    (P : X → Prop) :
    T.card * ∑ y, count (fun j => P (F y j)) =
      Fintype.card Y * Fintype.card J * (T.filter P).card := by
  rw [total_load F T sub,mul_sum,mul_comm (Fintype.card Y * _),
    ← sum_const_nat (s := T.filter P) (f := fun _ => Fintype.card Y * Fintype.card J)
      (by intros; rfl)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_const_nat (s := T) (f := load F) (fun z hz => same z hz x (mem_filter.mp hx).1)]
  have h := total_load F T sub (fun _ => True)
  simpa [count] using h.symm

lemma even_run [Nonempty Y] (F : I → Y → J → X) (T : I → Finset X)
    (sub : ∀ i y j, F i y j ∈ T i)
    (same : ∀ i, ∀ x ∈ T i, ∀ z ∈ T i, load (F i) x = load (F i) z)
    (P : (I → X) → Prop) {u : ℕ}
    (high : ∀ y, u ≤ count (fun j => P (run F y j))) :
    (Fintype.piFinset T).card * u ≤ Fintype.card (I → J) * ((Fintype.piFinset T).filter P).card := by
  have s : ∀ y j, run F y j ∈ Fintype.piFinset T :=
    fun y j => Fintype.mem_piFinset.mpr fun i => sub i (y i) (j i)
  have e := even_test (run F) (Fintype.piFinset T) s (fun x hx z hz => by
    rw [load_run,load_run]
    exact prod_congr rfl fun i _ => same i _ (Fintype.mem_piFinset.mp hx i)
      _ (Fintype.mem_piFinset.mp hz i)) P
  have h := sum_le_sum (s := univ) fun y _ => high y
  rw [sum_const,card_univ,smul_eq_mul] at h
  have b := (Nat.mul_le_mul_left _ h).trans_eq e
  rw [mul_left_comm, mul_assoc (Fintype.card _)] at b
  exact Nat.le_of_mul_le_mul_left b Fintype.card_pos

omit [Fintype Y] in
lemma run_multiple (F : I → Y → J → X) (m : ℕ)
    (fib : ∀ i y j, count (fun a => F i y a = F i y j) = m)
    (P : (I → X) → Prop) (y : I → Y) :
    m ^ Fintype.card I ∣ count (fun j => P (run F y j)) := by
  let f := run F y
  have s : ∀ j ∈ (univ : Finset (I → J)), f j ∈ univ.image f :=
    fun j hj => mem_image_of_mem _ hj
  have e := total_load (fun _ : Unit => f) (univ.image f)
    (fun _ j => s j (mem_univ _)) P
  simp only [Fintype.sum_unique] at e
  change m ^ Fintype.card I ∣ count (fun j => P (f j))
  rw [e]
  apply dvd_sum
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  let G : I → Unit → J → X := fun i _ => F i (y i)
  have e' : load (fun _ : Unit => f) (f j) = load (run G) (f j) := by
    unfold load
    simp only [Fintype.sum_unique]
    rfl
  rw [e',load_run]
  have b : ∀ i, load (G i) (f j i) = m := by
    intro i
    unfold load
    rw [Fintype.sum_unique]
    exact fib i (y i) (j i)
  simp [b]

lemma positive_round {u t m a : ℕ}
    (hu : (u-1)*m < t) (ha : t ≤ a) (h : m ∣ a) : u*m ≤ a := by
  obtain ⟨w,rfl⟩ := h
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_pred_lt (Nat.lt_of_mul_lt_mul_right
    (hu.trans_le (ha.trans_eq (mul_comm _ _)))))

lemma chosen_multiple {r h : ℕ} (hh : 0 < h) (w : ℕ) :
    ∃ n, w ≤ n ∧ r ≤ n ∧ h.Coprime (n.choose r) := by
  let D := r.factorial * h
  have dp : 0 < D := Nat.mul_pos (Nat.factorial_pos _) hh
  refine ⟨r + w*D, le_trans (Nat.le_mul_of_pos_right _ dp) (Nat.le_add_left ..),
    Nat.le_add_right .., ?_⟩
  have aux (s : ℕ) (hs : s ≤ r) :
      (r + w*D).descFactorial s ≡ r.descFactorial s [MOD D] := by
    induction s with
    | zero => exact Nat.ModEq.refl _
    | succ s ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,
        show r + w*D - s = r - s + w*D by omega]
      apply Nat.ModEq.mul _ (ih (by omega))
      rw [Nat.ModEq,Nat.add_mul_mod_self_right]
  have b := aux r le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_self] at b
  have c := Nat.ModEq.mul_left_cancel' (Nat.factorial_pos r).ne' (m := h) b
  exact Nat.Coprime.symm (Nat.coprime_iff_gcd_eq_one.mpr (c.gcd_eq.trans (Nat.gcd_one_left _)))
end Covers.Lower
