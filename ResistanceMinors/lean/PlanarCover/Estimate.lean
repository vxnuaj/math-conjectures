module
public import PlanarCover.Tree
@[expose] public section
namespace Cover.Heap
open Finset Sum
variable {b k : ℕ} (f : V b k → ℚ)

def loss (i : Fin b) (j : Fin k) : ℚ :=
  (f (inl (child (i,j))) - f (inr (i,j)))^2 +
  (f (inl (par (i,j))) - f (inr (i,j)))^2

lemma loss_nn (i : Fin b) (j : Fin k) : 0 ≤ loss f i j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def spent (n : ℕ) : ℚ := ∑ i : Fin b with i.val < n, ∑ j, loss f i j

lemma all_energy : energy (N b k) f = ∑ i, ∑ j, loss f i j := by
  unfold N
  rw [Links.dirichlet _ _ distinct, Fintype.sum_prod_type]
  rfl

lemma spent_le (n : ℕ) : spent f n ≤ energy (N b k) f := by
  rw [all_energy]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
    sum_nonneg fun j _ => loss_nn f i j

lemma increment (i : Fin b) :
    spent f ((i.val+1)/2) + ∑ j, loss f i j ≤ spent f (i.val+1) := by
  let S := univ.filter fun a : Fin b => a.val < (i.val+1)/2
  have hi : i ∉ S := by simp [S]; omega
  have hs : insert i S ⊆ univ.filter fun a : Fin b => a.val < i.val+1 := by
    intro a ha
    simp [S] at ha ⊢
    rcases ha with rfl | h <;> omega
  unfold spent
  rw [add_comm, ← sum_insert (f := fun a => ∑ j, loss f a j) hi]
  exact sum_le_sum_of_subset_of_nonneg hs fun a _ _ => sum_nonneg fun j _ => loss_nn f a j

lemma to_root (t : ℚ) (h : ℕ) (x : Hub b) (hx : x.val < 2^h) :
    2*k*t*(f (inl x) - f (inl 0)) ≤ 2*k*h*t^2 + spent f x.val := by
  induction h generalizing x with
  | zero =>
    have h0 : x = 0 := by simpa using hx
    simp [h0,spent]
  | succ h ih =>
    by_cases hz : x.val = 0
    · have h0 : x = 0 := Fin.ext hz
      simp [h0,spent]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (by exact_mod_cast Nat.zero_le (h+1))) (sq_nonneg _)
    let i : Fin b := ⟨x.val-1,by omega⟩
    let y : Hub b := ⟨x.val/2,by omega⟩
    have hi : i.val+1 = x.val := by simp only [i]; omega
    have hy : y.val < 2^h := by rw [pow_succ] at hx; simp only [y]; omega
    have hs : ∑ _j : Fin k, (2*t*(f (inl x) - f (inl y)) - 2*t^2) ≤
        ∑ j, loss f i j := by
      refine sum_le_sum fun j _ => ?_
      have hc : child (i,j) = x := Fin.ext hi
      have hp : par (i,j) = y := Fin.ext (by simp [par,hi,y])
      unfold loss
      rw [hc,hp]
      linarith [sq_nonneg (t - (f (inl x) - f (inr (i,j)))),
        sq_nonneg (t + (f (inl y) - f (inr (i,j))))]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hb := increment f i
    rw [hi] at hb
    have ht := ih y hy
    change _ ≤ _ + spent f (x.val/2) at ht
    rw [Nat.cast_succ]
    linarith

lemma any_root (t : ℚ) (h : ℕ) (hb : b < 2^h) (x : V b k) :
    2*k*t*(f x - f (inl 0)) ≤ (2*k*h + (k:ℚ)^2)*t^2 + 2*energy (N b k) f := by
  have he : 0 ≤ energy (N b k) f := by
    rw [all_energy]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => loss_nn f i j
  have ht (z : Hub b) : 2*k*t*(f (inl z) - f (inl 0)) ≤
      2*k*h*t^2 + energy (N b k) f :=
    (to_root f t h z (by omega)).trans (add_le_add le_rfl (spent_le f _))
  cases x with
  | inl z => linarith [ht z, sq_nonneg ((k:ℚ)*t)]
  | inr e =>
    have hl : loss f e.1 e.2 ≤ energy (N b k) f := by
      rw [all_energy]
      exact (single_le_sum (fun j _ => loss_nn f e.1 j) (mem_univ e.2)).trans
        (single_le_sum (fun i _ => sum_nonneg fun j _ => loss_nn f i j) (mem_univ e.1))
    unfold loss at hl
    linarith [ht (child e), sq_nonneg ((k:ℚ)*t + f (inl (child e)) - f (inr e)),
      sq_nonneg (f (inl (par e)) - f (inr e))]

theorem oscillation (hk : 0 < k) (h : ℕ) (hb : b < 2^h) (x y : V b k) :
    (f x - f y)^2 ≤ (8*(2*h+(k:ℚ))/k) * energy (N b k) f := by
  let D : ℚ := 2*h+k
  have hp : (0:ℚ) < k := by exact_mod_cast hk
  have hd : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp
  let t : ℚ := (f x - f y)/(2*D)
  have hl : 2*k*t*(f x-f y) ≤ 2*k*D*t^2 + 4*energy (N b k) f := by
    unfold D
    linarith only [any_root f t h hb x, any_root f (-t) h hb y]
  change _ ≤ 8*D/k * _
  unfold t at hl
  field_simp at hl ⊢
  linarith

theorem finite_bound (hb : 0 < b) (hk : 0 < k) (h p : ℕ)
    (hbh : b < 2^h) (hn : b+1+b*k ≤ 2^p) (t : ℕ) (x : V b k) :
    cost (N b k) t univ x ≤ 64*(2*h+(k:ℚ))*b*(p+1) := by
  let m := 32*(2*h+k)*b
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hb
  have hp : (0:ℚ) < k := by exact_mod_cast hk
  have hr : (0:ℚ) ≤ 8*(2*h+(k:ℚ))/k := div_nonneg
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp.le)) hp.le
  have hitMax : ∀ v s u, hit (N b k) v s u ≤ m := by
    intro v s u
    refine (hit_bound (N b k) hr (fun g => oscillation g hk h hbh) v s u).trans_eq ?_
    rw [volume_eq]
    unfold m
    push_cast
    field_simp
    ring
  have hc : Fintype.card (V b k) ≤ 2^p := by rw [size]; exact hn
  refine (cover (N b k) (pos hb hk) m p hm hitMax hc t x).trans_eq ?_
  unfold m
  push_cast
  ring
end Cover.Heap
