import EvenKhintchine.Chaos

/-! Exact mixed moment identities for the symmetric coefficient matrix of a
homogeneous quadratic polynomial on a sign cube. -/
noncomputable section
namespace EK.Cube
open Finset
variable {n : ℕ} {Y : Signs n → ℝ}
abbrev Rows (n : ℕ) := Fin n → Fin n → ℝ

def border (l : Fin n → ℝ) (R : Rows n) : Rows (n+1) :=
  Fin.cons (Fin.cons 0 l) fun i => Fin.cons (l i) (R i)

def proj (R : Rows n) (a : Fin n → ℝ) := ∑ i,pairing (R i) a ^2
def share (R : Rows n) (a : Fin n → ℝ) := ∑ i,energy (R i)*a i^2
def bil (R : Rows n) (a b : Fin n → ℝ) := ∑ i,pairing (R i) a * b i

structure MatrixOf (Y : Signs n → ℝ) (R : Rows n) : Prop where
  diag : ∀ i, R i i = 0
  sym : ∀ i j, R i j = R j i
  norm : (∑ i,energy (R i))=2*avg (fun s => Y s ^2)
  mixed : ∀ a b, avg (fun s => Y s * value a s * value b s) = bil R a b
  product : ∀ a, avg (fun s => Y s^2 * value a s^2) =
    avg (fun s => Y s^2)*energy a + 2*proj R a - 2*share R a

theorem border_proj (R : Rows n) (l : Fin n → ℝ) (a : Fin (n+1) → ℝ) :
    proj (border l R) a = pairing l (drop a)^2 + proj R (drop a) +
      a 0^2*energy l + 2*a 0*bil R (drop a) l := by
  rw [proj,Fin.sum_univ_succ]
  have he (i : Fin n) : pairing (border l R i.succ) a ^2 =
      pairing (R i) (drop a)^2 + a 0^2*l i^2+2*a 0*(pairing (R i) (drop a)*l i) := by
    rw [pairing_step,show border l R i.succ 0=l i by simp [border],
      show drop (border l R i.succ)=R i by funext j;simp [drop,border]]
    ring
  have h0 : pairing (border l R 0) a = pairing l (drop a) := by
    rw [pairing_step,show border l R 0 0=0 by simp [border],
      show drop (border l R 0)=l by funext j;simp [drop,border],zero_mul,zero_add]
  simp only [h0,he,sum_add_distrib,← mul_sum,bil,proj,energy]
  ring

theorem drop_prepend (c : ℝ) (r : Fin n → ℝ) : drop (Fin.cons c r) = r := by
  funext i;simp [drop]

theorem border_share (R : Rows n) (l : Fin n → ℝ) (a : Fin (n+1) → ℝ) :
    share (border l R) a =
      energy l*a 0^2+share R (drop a)+∑ i,l i^2*drop a i^2 := by
  rw [share,Fin.sum_univ_succ]
  simp only [border,Fin.cons_zero,Fin.cons_succ,energy_step,drop_prepend,drop,share,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,add_mul,sum_add_distrib]
  ring

theorem border_bil (R : Rows n) (l : Fin n → ℝ) (a b : Fin (n+1) → ℝ) :
    bil (border l R) a b =
      bil R (drop a) (drop b)+a 0*pairing l (drop b)+b 0*pairing l (drop a) := by
  rw [bil,Fin.sum_univ_succ]
  simp only [border,Fin.cons_zero,Fin.cons_succ,pairing_step,drop_prepend,drop,bil,zero_mul,zero_add,
    add_mul,sum_add_distrib,show ∀ i,l i*a 0*b i.succ = a 0*(l i*b i.succ) by intro;ring,
    ← mul_sum]
  simp only [pairing,drop]
  ring

theorem Quadratic.rows (hY : Quadratic Y) : ∃ R, MatrixOf Y R := by
  induction n with
  | zero =>
    change ∀ s, Y s = 0 at hY
    exact ⟨fun _ _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      by simp [hY,avg_const],fun a b => by simp [hY,avg_const,bil],
      fun a => by simp [hY,avg_const,proj,share]⟩
  | succ n ih =>
    obtain ⟨Q,l,hq,h⟩ := hY
    obtain ⟨R,hR⟩ := ih hq
    have he : avg (fun s => Y s^2) = avg (fun s => Q s^2) + energy l := by
      rw [avg_step,← avg_sq,← avg_add]
      apply avg_congr
      intro s
      simp only [h,sign,if_true,Bool.false_eq_true,ite_false]
      ring
    refine ⟨border l R,?_,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases <;> simp [border,hR.diag]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border]
      exact hR.sym _ _
    · rw [he,Fin.sum_univ_succ]
      have h0 : energy (border l R 0) = energy l := by
        rw [energy_step];simp [border,drop_prepend]
      have hi (i : Fin n) : energy (border l R i.succ)=l i^2+energy (R i) := by
        rw [energy_step];simp [border,drop_prepend]
      simp only [h0,hi,sum_add_distrib,hR.norm]
      unfold energy;ring
    · intro a b
      rw [border_bil,← hR.mixed,← avg_pair,← avg_pair]
      conv_rhs => rw [← add_zero (_+_+_),← mul_zero (a 0*b 0),← hq.mean]
      rw [avg_step,← avg_mul,← avg_mul,← avg_mul,← avg_add,← avg_add,← avg_add]
      apply avg_congr
      intro s
      simp only [h,value_cons,sign,if_true,Bool.false_eq_true,ite_false]
      ring
    intro a
    let x := drop a
    let u := a 0
    have h2 : avg (fun s => Y s^2 * value a s^2) =
        avg (fun s => Q s^2 * value x s^2) + u^2 * avg (fun s => Q s^2) +
        avg (fun s => value l s^2 * value x s^2) + u^2 * energy l +
        4*u * avg (fun s => Q s * value x s * value l s) := by
      rw [avg_step,← avg_sq]
      simp only [← avg_mul,← avg_add]
      apply avg_congr
      intro s
      simp only [h,value_cons,sign,if_true,Bool.false_eq_true,ite_false,x,u]
      ring
    rw [he,h2,hR.product,mixed_fourth,hR.mixed,energy_step a,border_proj,border_share]
    unfold u x;ring

end EK.Cube
