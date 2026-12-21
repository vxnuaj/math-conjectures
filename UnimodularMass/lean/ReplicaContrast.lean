import ExchangeMoment

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n m r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r} {a : Param n}

def fstHalf (x : Sheet n (m+m)) : Sheet n m := fun i j => x i (leftIx j)

def sndHalf (x : Sheet n (m+m)) : Sheet n m := fun i j => x i (rightIx j)

def both (x : Sheet n (m+m)) : Pair n := (total (fstHalf x),total (sndHalf x))

def sign (m : ℕ) (j : Fin (m+m)) : ℝ :=
  Sum.elim (fun _ => 1/2) (fun _ => -(1/2)) (finSumFinEquiv.symm j)

theorem signSum (m : ℕ) : ∑ j, sign m j = 0 := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := m)),Fintype.sum_sum_type]
  simp only [sign,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem signSq (m : ℕ) : ∑ j, sign m j ^ 2 = (m:ℝ)/2 := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := m)),Fintype.sum_sum_type]
  simp only [sign,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem contrast (p : Fin n → Law) (i : Fin n) (x : Sheet n (m+m)) :
    ∑ j, sign m j * entry p i x j = delta (both x) i := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := m)),Fintype.sum_sum_type]
  simp only [sign,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,entry,Trunc.x,← mul_sum,
    sum_sub_distrib,delta,both,total,fstHalf,sndHalf,leftIx,rightIx,Int.cast_sum]
  ring

def factor (m : ℕ) := (m:ℝ)^2 / (2*m-1)

theorem factorPos {m : ℕ} (hm : 0 < m) : 0 < factor m := by
  have g : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact div_pos (by positivity) (by linarith)

theorem deltaBound {h : SupportBox p l u} (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (hm : 0 < m) (o : MinTilt h A b (m+m) a) (i : Fin n) :
    av A p l u b a (fun x : Sheet n (m+m) => delta (both x) i ^ 2) ≤
      factor m * (p i).variance * Z h A b (m+m) a := by
  let s := leftIx (⟨0,hm⟩ : Fin m)
  let t := rightIx (⟨0,hm⟩ : Fin m)
  have st : s ≠ t := fun h => by
    have f := finSumFinEquiv.injective h
    cases f
  let v := av A p l u b a (fun x => entry p i x s ^ 2)
  let c := av A p l u b a (fun x => entry p i x s * entry p i x t)
  have H := common A p l u b a i s t st
  have eq := exchangeMoment (pool A (m+m) l u b) (weight p a) (entry p i)
    (v := v) (c := c) H.1 H.2 (sign m)
  rw [signSum, signSq,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at eq
  simp only [contrast] at eq
  have inequality := offLower (pool A (m+m) l u b) (weight p a) (entry p i)
    (v := v) (c := c) (fun x _ => weightNN p a x) H.1 H.2 (by omega)
  push_cast at inequality
  refine le_trans eq.le ?_
  rw [mul_assoc (factor m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (second tu hb o i s) (factorPos hm).le)
  have g : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (2:ℝ)*m-1)]
  change _ ≤ (m:ℝ)^2 * v
  linarith only [mul_le_mul_of_nonneg_right inequality (by positivity : (0:ℝ) ≤ m)]

end Mass.Replicas
