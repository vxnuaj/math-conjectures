import EvenKhintchine.Cube

/-! Degree-two homogeneous Rademacher polynomials under multiplication by
a linear form. The recursion conditions on the first sign. -/
noncomputable section
namespace EK.Cube
open Finset
variable {n : ℕ} {Y Z : Signs n → ℝ}

def Quadratic : {n : ℕ} → (Signs n → ℝ) → Prop
  | 0, Y => ∀ s, Y s = 0
  | n+1, Y => ∃ (Q : Signs n → ℝ) (l : Fin n → ℝ), Quadratic Q ∧
      ∀ s b, Y (Fin.cons b s) = Q s + sign b * value l s

theorem Quadratic.zero (n : ℕ) : Quadratic (n:=n) (fun _ => 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact ⟨_,fun _ => 0,ih,fun _ _ => by simp [value]⟩

theorem Quadratic.add (hy : Quadratic Y) (hz : Quadratic Z) :
    Quadratic (fun s => Y s + Z s) := by
  induction n with
  | zero =>
    change ∀ s, Y s = 0 at hy
    change ∀ s, Z s = 0 at hz
    exact fun s => by dsimp only; rw [hy,hz,add_zero]
  | succ n ih =>
    obtain ⟨Q,l,hq,h⟩ := hy
    obtain ⟨P,m,hp,h'⟩ := hz
    exact ⟨_,fun i => l i + m i,ih hq hp,fun s b => by
      dsimp only;rw [h,h'];simp only [value,add_mul,sum_add_distrib];ring⟩

theorem Quadratic.mul (hy : Quadratic Y) (c : ℝ) :
    Quadratic (fun s => c * Y s) := by
  induction n with
  | zero =>
    change ∀ s, Y s = 0 at hy
    exact fun s => by dsimp only; rw [hy,mul_zero]
  | succ n ih =>
    obtain ⟨Q,l,hq,h⟩ := hy
    exact ⟨_,fun i => c*l i,ih hq,fun s b => by
      dsimp only;rw [h];simp only [value,mul_assoc,← mul_sum];ring⟩

theorem Quadratic.sub (hy : Quadratic Y) (hz : Quadratic Z) :
    Quadratic (fun s => Y s - Z s) := by
  simpa [sub_eq_add_neg] using hy.add (hz.mul (-1))

theorem Quadratic.sum {ι : Type*} (F : ι → Signs n → ℝ)
    (h : ∀ i, Quadratic (F i)) (t : Finset ι) :
    Quadratic (fun s => ∑ i ∈ t, F i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Quadratic.zero n
  | @insert i t hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem square_centered (a : Fin n → ℝ) :
    Quadratic (fun s => value a s ^ 2 - energy a) := by
  induction n with
  | zero => exact fun _ => by simp [value,energy]
  | succ n ih =>
    let l := fun i => 2*a 0*drop a i
    refine ⟨_,l,ih (drop a),fun s b => ?_⟩
    have hl : value l s = 2*a 0 * value (drop a) s := by
      simp only [l,value,mul_sum,mul_assoc]
    dsimp only;rw [value_cons,energy_step,hl]
    cases b <;> norm_num [sign] <;> ring

theorem Quadratic.mean (hy : Quadratic Y) : avg Y = 0 := by
  induction n with
  | zero =>
    change ∀ s, Y s = 0 at hy
    rw [show Y = fun _ => 0 from funext hy,avg_const]
  | succ n ih =>
    obtain ⟨Q,l,hq,h⟩ := hy
    rw [avg_step,← ih hq]
    apply avg_congr
    intro s
    simp only [h,sign,if_true,Bool.false_eq_true,ite_false]
    ring

theorem mixed_bound (a b : Fin n → ℝ) :
    avg (fun s => value a s ^ 2 * value b s ^ 2) ≤
      energy a * energy b + 2*pairing a b^2 ∧ pairing a b^2 ≤ energy a * energy b := by
  rw [mixed_fourth]
  refine ⟨sub_le_self _ (by positivity),?_⟩
  exact Finset.sum_mul_sq_le_sq_mul_sq univ a b

end EK.Cube
