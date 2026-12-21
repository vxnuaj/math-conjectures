import SmallCaps.MassInterior

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-! The even Poincaré inequality on a finite sign cube. -/
variable {f₀ : Cube n → ℝ}
def negative (n : ℕ) : Equiv.Perm (Cube n) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

def prepend (b : Bool) (x : Cube n) : Cube (n+1) := Fin.cons b x

theorem prepend_neg (b : Bool) (x : Cube n) :
    negative (n+1) (prepend b x)=prepend (!b) (negative n x) := by
  ext i
  cases i using Fin.cases <;> simp [negative,prepend]

theorem prepend_zero (b : Bool) (x : Cube n) :
    flip 0 (prepend b x)=prepend (!b) x := by
  ext i
  cases i using Fin.cases <;> simp [flip,prepend]

theorem prepend_tail (i : Fin n) (b : Bool) (x : Cube n) :
    flip i.succ (prepend b x)=prepend b (flip i x) := by
  ext j
  cases j using Fin.cases <;> simp [flip,prepend,Ne.symm (Fin.succ_ne_zero i)]

theorem E_prepend (f : Cube (n+1) → ℝ) :
    E f=E (fun x : Cube n => (f (prepend true x)+f (prepend false x))/2) := by
  rw [E,← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)) f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  change ((∑ x : Cube n, f (prepend true x)) + ∑ x : Cube n, f (prepend false x))
    / (2:ℝ)^(n+1) = _
  rw [E,← sum_div,sum_add_distrib,pow_succ]
  ring

def mid (f : Cube (n+1) → ℝ) (x : Cube n) :=
  (f (prepend true x)+f (prepend false x))/2
def dif (f : Cube (n+1) → ℝ) (x : Cube n) :=
  (f (prepend true x)-f (prepend false x))/2
def squareAvg (f : Cube n → ℝ) := E (fun x => f x^2)
def flux (f : Cube n → ℝ) (i : Fin n) := E (fun x => ((f x-f (flip i x))/2)^2)
def energy (f : Cube n → ℝ) := ∑ i, flux f i

theorem square_split (f : Cube (n+1) → ℝ) :
    squareAvg f=squareAvg (mid f)+squareAvg (dif f) := by
  rw [squareAvg,E_prepend,squareAvg,squareAvg,← E_add]
  congr 1
  funext x
  unfold mid dif
  ring

theorem flux_zero (f : Cube (n+1) → ℝ) : flux f 0=squareAvg (dif f) := by
  rw [flux,E_prepend,squareAvg]
  congr 1
  funext x
  rw [prepend_zero,prepend_zero]
  simp only [Bool.not_true,Bool.not_false,dif]
  ring

theorem flux_tail (f : Cube (n+1) → ℝ) (i : Fin n) :
    flux f i.succ=flux (mid f) i + flux (dif f) i := by
  rw [flux,E_prepend,flux,flux,← E_add]
  congr 1
  funext x
  simp only [prepend_tail,mid,dif]
  ring

theorem energy_split (f : Cube (n+1) → ℝ) :
    energy f=squareAvg (dif f)+energy (mid f)+energy (dif f) := by
  simp only [energy,Fin.sum_univ_succ,flux_zero,flux_tail,sum_add_distrib,add_assoc]


theorem cube_variance (f : Cube n → ℝ) :
    squareAvg f-(E f)^2 ≤ energy f ∧
    ((∀ x, f (negative n x)=f x) → 2*(squareAvg f-(E f)^2) ≤ energy f) := by
  induction n with
  | zero =>
    simp [squareAvg,energy,E,Cube]
  | succ n ih =>
    have hh : E f=E (mid f) := E_prepend _
    rw [square_split,hh,energy_split]
    have hm := ih (mid f)
    have hd := (ih (dif f)).1
    have hl : 0 ≤ energy (dif f) := by unfold energy flux E; positivity
    refine ⟨by linarith only [hm.1,hl],?_⟩
    intro he
    have hs (b : Bool) (x : Cube n) : f (prepend (!b) (negative n x))=f (prepend b x) := by
      rw [← prepend_neg,he]
    have h1 (x : Cube n) : mid f (negative n x) = mid f x := by
      rw [mid,mid,show f (prepend true (negative n x)) = _ from hs false x,
        show f (prepend false (negative n x)) = _ from hs true x,add_comm]
    have h2 (x : Cube n) : dif f (negative n x) = -dif f x := by
      rw [dif,dif,show f (prepend true (negative n x)) = _ from hs false x,
        show f (prepend false (negative n x)) = _ from hs true x]
      ring
    have hz : E (dif f)=0 := by
      have hv := Equiv.sum_comp (negative n) (dif f)
      simp_rw [h2,sum_neg_distrib] at hv
      have ht : ∑ x, dif f x=0 := by linarith only [hv]
      rw [E,ht,zero_div]
    rw [hz] at hd
    linarith only [hm.2 h1,hd]

theorem energy_abs (w : Vec n) : energy (fun x => |lin w x|) ≤ normSq w := by
  apply sum_le_sum
  intro i _
  rw [flux,← E_const n (w i^2)]
  apply E_le
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (lin w x) (lin w (flip i x))) 2
  rw [sq_abs,sq_abs,flip_lin,mul_pow,mul_pow,show X x i^2=1 by simp [X]] at h
  linarith only [h]

theorem szarek (w : Vec n) : normSq w ≤ 2*moment w^2 := by
  have hf (x : Cube n) : |lin w (negative n x)|=|lin w x| := by
    have he : lin w (negative n x)= -lin w x := by
      rw [lin,lin,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      cases h : x i <;> simp [negative,X,h]
    rw [he,abs_neg]
  have hv := ((cube_variance (fun x => |lin w x|)).2 hf).trans (energy_abs w)
  simp only [squareAvg,sq_abs,mean_square] at hv
  unfold moment
  linarith only [hv]

end SmallCaps.Grid

