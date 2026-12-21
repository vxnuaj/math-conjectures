import Exchange

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Four
variable {r n : ℕ} {p : Fin n → Law} {A : Mat r n} {l u : Vec n} {b : Vec r}
    {a : Param n} (h : SupportBox p l u)
include h

theorem fourVar (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) a ≤
      part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) t)
    (i : Fin n) :
    ∑ q ∈ halves A (l+l) (u+u) (b+b), delta q i ^ 2 * W h.doubled a q ≤
      (4/3)*(p i).variance * ∑ q ∈ halves A (l+l) (u+u) (b+b), W h.doubled a q := by
  let T := av A p l u b a
  let X (x : Vec n) := Trunc.x (p i) (x i)
  have cm := compress h A b a (fun q => Trunc.x (h.doubled i) (q.1 i))
  rw [h.doubleBox.halfCentered m] at cm
  have cs : T (fun q => X q.1.1 + X q.1.2) = 0 := by
    refine Eq.trans ?_ cm
    apply sum_congr rfl
    intro q _
    simp only [X,both,merge,Trunc.x,Pi.add_apply,Int.cast_add,h.doubleMean]
    ring
  have cm1 : T (fun q => X q.1.1) = 0 := by
    have w := avrev A p l u b a (fun q => X q.1.1)
    simp only [T,av,add_mul,sum_add_distrib,rev,Prod.fst_swap] at cs w ⊢
    linarith
  have norm : ∑ q ∈ halves A (l+l) (u+u) (b+b), W h.doubled a q = T (fun _ => 1) := by
    simpa only [T,av,one_mul] using (compress h A b a (fun _ => 1)).symm
  have c0 : 0 < T (fun _ => 1) := by
    rw [← norm,h.doubleBox.pairNorm]
    exact h.doubleBox.doubleBox.partPos tu (h.doubleBox.doubleCentral (h.doubleCentral hb)) a
  have var1 : T (fun q => X q.1.1 ^ 2) ≤ (p i).variance * T (fun _ => 1) := by
    have wt := expand A p l u b a (fun _ => 1)
    simp only [one_mul] at wt
    have L (q : FourVec n) : Trunc.x (clone p (leftIx i)) ((block q).1 (leftIx i)) =
        X q.1.1 := by simp only [X,clone,leftIx,block,pack,joinVec,Function.comp_apply,
          Equiv.symm_apply_apply,Sum.elim_inl]
    simp only [T,av,one_mul] at c0 ⊢
    have pos := wt.symm ▸ c0
    have ct := expand A p l u b a
      (fun q => Trunc.x (clone p (leftIx i)) (q.1 (leftIx i)))
    simp only [L] at ct
    have v := (cloneBox h).varianceFromCenter (A := dup A) (b := b+b) (a := clone a)
      (tu.submatrix _ _) pos (leftIx i) (ct.trans cm1)
    have vv := expand A p l u b a
      (fun q => Trunc.x (clone p (leftIx i)) (q.1 (leftIx i)) ^ 2)
    rw [vv,wt] at v
    simp only [L] at v
    simpa only [clone,leftIx,Equiv.symm_apply_apply,Sum.elim_inl] using v
  let D (q : FourVec n) := delta (both q) i ^ 2
  have sym1 : T D = T (fun q => D (cross q)) := avcross _ _ _ _ _ _ _
  have sym2 : T D = T (fun q => D (alt q)) := avalt _ _ _ _ _ _ _
  have vx2 : T (fun q => X q.1.1 ^ 2) = T (fun q => X q.1.2 ^ 2) :=
    avrev _ _ _ _ _ _ (fun q => X q.1.1 ^ 2)
  have vx3 : T (fun q => X q.1.1 ^ 2) = T (fun q => X q.2.1 ^ 2) :=
    avflip _ _ _ _ _ _ (fun q => X q.1.1 ^ 2)
  have vx4 : T (fun q => X q.1.2 ^ 2) = T (fun q => X q.2.2 ^ 2) :=
    avflip _ _ _ _ _ _ (fun q => X q.1.2 ^ 2)
  have point (q : FourVec n) : D q + D (cross q) + D (alt q) ≤
      X q.1.1 ^ 2 + X q.1.2 ^ 2 + X q.2.1 ^ 2 + X q.2.2 ^ 2 := by
    have s := sq_nonneg (X q.1.1 + X q.1.2 + X q.2.1 + X q.2.2)
    simp only [X,Trunc.x,D,delta,both,cross,alt,merge,Pi.add_apply,Int.cast_add] at s ⊢
    linarith
  have E := sum_le_sum (s := pool A l u b) (fun q _ =>
    mul_le_mul_of_nonneg_right (point q) (mul_nonneg (Wnn p a q.1) (Wnn p a q.2)))
  rw [← compress h A b a (fun q => delta q i ^ 2),norm]
  change T D ≤ _
  simp only [T,av,weight,add_mul,sum_add_distrib] at E sym1 sym2 vx2 vx3 vx4 var1 ⊢
  linarith only [E,sym1,sym2,vx2,vx3,vx4,var1]

end Mass.Four
