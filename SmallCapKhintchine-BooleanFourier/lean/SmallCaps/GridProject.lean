import SmallCaps.GridDeficit

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

def projection (A : Vec n) (β : Fin n → ℕ) :=
  (∑ i, coeffs β i*|A i|)/(size β:ℝ)

def restVec (A : Vec n) (β : Fin n → ℕ) : Vec n :=
  fun i => |A i|-projection A β*coeffs β i

def length (A : Vec n) (β : Fin n → ℕ) := √(normSq (restVec A β))
def sigma (A : Vec n) (β : Fin n → ℕ) := length A β/projection A β
def dir (A : Vec n) (β : Fin n → ℕ) : Vec n :=
  fun i => 1/length A β*restVec A β i

theorem projection_nn (A : Vec n) (β : Fin n → ℕ) : 0 ≤ projection A β := by
  unfold projection coeffs
  positivity

theorem length_nn (A : Vec n) (β : Fin n → ℕ) : 0 ≤ length A β := sqrt_nonneg _

theorem length_sq (A : Vec n) (β : Fin n → ℕ) :
    length A β^2=normSq (restVec A β) := sq_sqrt (QI.nn _)

theorem sigma_nn (A : Vec n) (β : Fin n → ℕ) : 0 ≤ sigma A β :=
  div_nonneg (length_nn _ _) (projection_nn _ _)

theorem rest_orth (hk : 0 < size β) (A : Vec n) :
    QI.orth (coeffs β) (restVec A β) := by
  simp only [QI.orth,restVec,mul_sub,sum_sub_distrib,
    mul_left_comm (coeffs β _) (projection A β),← sq,← mul_sum]
  rw [← normSq,size_norm,projection,div_mul_cancel₀ _ (by positivity),sub_self]

theorem dir_orth (hk : 0 < size β) (A : Vec n) :
    QI.orth (coeffs β) (dir A β) := QI.scaled_orth (rest_orth hk _) _

theorem dir_full (A : Vec n) (β : Fin n → ℕ) :
    normSq (dir A β) ≤ 1 ∧ (sigma A β=0 ∨ normSq (dir A β)=1) := by
  unfold dir
  rw [QI.scaled_norm,← length_sq]
  rcases (length_nn A β).eq_or_lt with h|h
  · simp [sigma,← h]
  have hh : (1/length A β)^2*length A β^2=1 := by field_simp
  exact ⟨hh.le,Or.inr hh⟩

theorem dir_eq (A : Vec n) (β : Fin n → ℕ) (i : Fin n) :
    length A β*dir A β i=restVec A β i := by
  rcases (length_nn A β).eq_or_lt with h|h
  · have he : restVec A β i^2 ≤ normSq (restVec A β) :=
      single_le_sum (f := fun j => restVec A β j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [← length_sq,← h] at he
    rw [← h,zero_mul]
    nlinarith only [he]
  rw [dir,← mul_assoc,mul_one_div_cancel h.ne',one_mul]

theorem projection_eq (hh : 0 < projection A β) (i : Fin n) :
    projection A β*addRow β (sigma A β) (dir A β) i=|A i| := by
  rw [addRow,mul_add,← mul_assoc,sigma,mul_div_cancel₀ _ hh.ne',dir_eq,restVec]
  ring

theorem fit_pyth (hk : 0 < size β) (A : Vec n) (r : ℝ) :
    ∑ i, (|A i|-r*coeffs β i)^2=(projection A β-r)^2*size β+length A β^2 := by
  have hh : ∑ i, coeffs β i*restVec A β i=0 := rest_orth hk _
  have hf (i) : |A i|-r*coeffs β i=(projection A β-r)*coeffs β i+restVec A β i := by
    unfold restVec
    ring
  simp_rw [hf,add_sq,mul_pow,sum_add_distrib,show ∀ i, 2*((projection A β-r)*coeffs β i)*
     restVec A β i = 2*(projection A β-r)*(coeffs β i*restVec A β i) by intros; ring,← mul_sum,hh]
  rw [← normSq,size_norm,mul_zero,add_zero,length_sq,normSq]

theorem fit_unit (hk : 0 < size β) (hn : normSq A=1) :
    projection A β^2*size β+length A β^2=1 := by
  simpa only [zero_mul,sub_zero,sq_abs,← hn,normSq] using (fit_pyth hk A 0).symm

theorem fit_error (hk : 0 < size β) (hr : 0 < r) (A : Vec n) :
    phaseErrorSq A r (lift β)=size β*(projection A β/r-1)^2+(length A β/r)^2 := by
  have hh (i) : (lift β i:ℝ)=coeffs β i := by simp [lift,coeffs]
  simp_rw [phaseErrorSq,hh]
  rw [fit_pyth hk]
  field_simp

theorem project_radius (hk : 0 < size β) (hn : normSq A=1) (hh : 0 < projection A β) :
    radius β (sigma A β)=projection A β := by
  apply (sq_eq_sq₀ (by unfold radius; positivity) hh.le).mp
  rw [radius_sq,sigma]
  field_simp
  linarith only [fit_unit hk hn]

theorem project_unit (hk : 0 < size β) (hn : normSq A=1) (hh : 0 < projection A β) :
    unitRow β (sigma A β) (dir A β)=(fun i => |A i|) := by
  ext i
  rw [unitRow,project_radius hk hn hh,projection_eq hh]


theorem reflect_four (A : Vec n) : fourth (fun i => |A i|) = fourth A := by
  simp only [fourth,Even.pow_abs (show Even 4 by decide)]

theorem reflect_moment (A : Vec n) : moment (fun i => |A i|) = moment A := by
  have hh (x : Cube n) : lin (fun i => |A i|) x=lin A (reflect A x) := by
    simp only [lin,X_reflect,← mul_assoc,mul_comm (A _) (sg _),sg_mul]
  simp_rw [moment,E,hh]
  rw [Equiv.sum_comp (reflect A) (fun x => |lin A x|)]

theorem reflect_loss (o : Bool) (A : Vec n) : loss o (fun i => |A i|)=loss o A := by
  rw [loss,loss,reflect_four,reflect_moment]

theorem project_additive (hk : 0 < size β) (hh : 0 < projection A β) :
    additiveQ β (sigma A β) (dir A β)=
      (fourth A/projection A β^2)/(projection A β^2*size β) := by
  have he := reflect_four A
  rw [← he]
  have h1 : fourth (fun i => |A i|) = projection A β^4*
      fourth (addRow β (sigma A β) (dir A β)) := by
    simp_rw [← projection_eq hh,fourth,mul_pow,← mul_sum]
  rw [h1,additiveQ]
  field_simp

def natural (p : Fin n → ℤ) := fun i => (p i).toNat

theorem err_sum (hr : 0 < r) (A : Vec n) (p : Fin n → ℤ) :
    phaseErrorSq A r p = ∑ i, (|A i|/r-(p i:ℝ))^2 := by
  rw [phaseErrorSq,sum_div]
  apply sum_congr rfl
  intro i _
  field_simp

theorem coord_error (hr : 0 < r) (i : Fin n) :
    (|A i|/r-(p i:ℝ))^2 ≤ phaseErrorSq A r p := by
  rw [err_sum hr]
  exact single_le_sum (f := fun j => (|A j|/r-(p j:ℝ))^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)

theorem natural_eq (hr : 0 < r) (he : phaseErrorSq A r p < 1) :
    lift (natural p) = p := by
  ext i
  unfold lift natural
  apply Int.toNat_of_nonneg
  by_contra! h
  have ht : (p i:ℝ) ≤ -1 := by exact_mod_cast (show p i ≤ -1 by omega)
  have hu : 1 ≤ |A i|/r-(p i:ℝ) := by
    linarith only [ht,div_nonneg (abs_nonneg (A i)) hr.le]
  linarith only [he,coord_error (p := p) (A := A) hr i,pow_le_pow_left₀ zero_le_one hu 2]

theorem size_pos (hn : normSq A = 1) (hr : 0 < r) (he : phaseErrorSq A r (lift β) < 1)
    (hu : r ≤ 1) : 0 < size β := by
  by_contra! h
  have hz (i) : β i=0 := by
    have hh : β i^2 ≤ size β := single_le_sum (f := fun j => β j^2)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa using (show β i^2=0 by omega)
  simp only [phaseErrorSq,lift,hz,Nat.cast_zero,Int.cast_zero,mul_zero,sub_zero,sq_abs] at he
  rw [← normSq,hn,div_lt_iff₀ (by positivity)] at he
  linarith only [he,pow_le_one₀ hr.le hu (n := 2)]

end SmallCaps.Grid

