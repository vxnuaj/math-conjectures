import SmallCaps.ChowGrid

noncomputable section
namespace SmallCaps.Chow
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {i : Fin n} {p q c L ρ : ℝ} {w : Fin n → ℤ} {g : Cube n → ℝ}

theorem atom (ho : Odd m) (a : ℝ) :
    E (fun x : Cube m => if walk x=a then (1:ℝ) else 0) ≤ u m := by
  let F := fun z : ℝ => if z=a then (1:ℝ) else 0
  let G := fun z : ℝ => if a < z then (1:ℝ) else 0
  have h : ∀ x y, x < 0 → 1 < y → G y-G x ≤ 1 := by
    intros;unfold G;split_ifs <;> norm_num
  have hc : ∀ z, z ≤ -3 ∨ z = -1 ∨ 1 ≤ z → F z ≤ G (z+2)-G z := by
    intro z _
    unfold F G
    split_ifs <;> linarith
  exact (walk_telescope ho F (fun _ => by unfold F;split <;>norm_num) G h hc).trans_eq (one_mul _)

theorem move_scalar {z : ℝ} (hz : ∃ j : ℤ, z=2*j+1) (hy : y=1 ∨ y= -1) :
    |z+2*y| ≤ |z| + 2*(sg z*y) + 2*(if z= -y then (1:ℝ) else 0) := by
  obtain ⟨j,rfl⟩ := hz
  have hh : (j:ℝ) ≤ -2 ∨ (j:ℝ)= -1 ∨ (j:ℝ)=0 ∨ 1 ≤ (j:ℝ) := by
    exact_mod_cast (show j ≤ -2 ∨ j= -1 ∨ j=0 ∨ 1 ≤ j by omega)
  rcases hy with rfl|rfl <;> rcases hh with h|h|h|h <;>
    simp only [sg,abs_eq_max_neg,max_def] <;> split_ifs <;> linarith (config := {splitNe:=true})

def changeAt (w : Fin n → ℤ) (i : Fin n) (j : ℤ) (l : Fin n) :=
  w l + if l=i then j else 0

theorem change_score (d : Vec n) (w : Fin n → ℤ) (i : Fin n) (j : ℤ) :
    (∑ l, 2*(changeAt w i j l:ℝ)*d l) =
    (∑ l, 2*(w l:ℝ)*d l)+2*j*d i := by
  simp [changeAt,mul_add,add_mul,ite_mul,mul_ite,sum_add_distrib]

theorem move_mean (ho : Odd m) (w : Fin n → ℤ) (i : Fin n) {j : ℤ}
    (hj : j=1 ∨ j= -1) :
    moment (weights m (changeAt w i j)) ≤ moment (weights m w)+
      2*j*coeff (gate m w) (i.castAdd m) + 2*u m := by
  have h (x : Cube n) : E (fun y : Cube m =>
      |lin (weights m (changeAt w i j)) (Fin.append x y)|) ≤
      E (fun y : Cube m => |lin (weights m w) (Fin.append x y)|) +
      2*j*E (fun y : Cube m => gate m w (Fin.append x y)*X (Fin.append x y) (i.castAdd m)) +
      2*u m := by
    let a : ℝ := -(j*X x i)-lin (fun l => 2*(w l:ℝ)) x
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (atom ho a) (by norm_num :
      (0:ℝ) ≤ 2)))
    rw [← E_mul,← E_add,← E_mul,← E_add]
    apply E_le
    intro y
    have hy : j*X x i=1 ∨ j*X x i= -1 := by
      rcases hj with rfl|rfl <;> unfold X <;> split <;> norm_num
    have he : lin (weights m (changeAt w i j)) (Fin.append x y) =
        lin (weights m w) (Fin.append x y)+2*(j*X x i) := by
      rw [score_split,score_split,lin,change_score]
      unfold lin;ring
    have hc : lin (weights m w) (Fin.append x y)= -(j*X x i) ↔ walk y=a := by
      rw [score_split]
      unfold a
      constructor <;> intro hh <;> linarith only [hh]
    rw [he,X_left,gate,show 2*(j:ℝ)*(sg (lin (weights m w) (Fin.append x y))*X x i) =
      2*(sg (lin (weights m w) (Fin.append x y))*(j*X x i)) by ring]
    simp only [← hc]
    exact move_scalar (odd_score ho _ _) hy
  have hl := E_le h
  rw [E_add,E_add,E_mul,E_const] at hl
  rw [moment,moment,coeff,split_cube,split_cube,split_cube]
  exact hl

theorem move_price (ho : Odd m) (w : Fin n → ℤ) (i : Fin n)
    {j : ℤ} (hj : j=1 ∨ j= -1) (d : Vec n) :
    cell m (changeAt w i j) d ≤
      cell m w d + 2*j*(coeff (gate m w) (i.castAdd m)-d i) + 2*u m := by
  unfold cell
  rw [change_score]
  linarith only [move_mean ho w i hj]

end SmallCaps.Chow

