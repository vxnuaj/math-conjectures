import Capacity

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def width (l u : ℤ) : ℝ := (u:ℝ)-l+1

namespace SupportBox
variable {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
include h

theorem widthCard (i : Fin n) : ((Icc (l i) (u i)).card:ℝ) = width (l i) (u i) := by
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by have := h.endpoints i; omega)]
  unfold width
  push_cast
  ring

theorem entropy (i : Fin n) :
    -log (width (l i) (u i)) ≤
    ∑ k ∈ Icc (l i) (u i), (p i).p k * log ((p i).p k) := by
  have hw : 0 < width (l i) (u i) := by
    unfold width
    linarith [Int.cast_le (R := ℝ) |>.mpr (h.endpoints i)]
  simpa using cost (Icc (l i) (u i)) (p i).p (fun _ => 1) _ (h.positive i)
    (fun _ _ => one_pos) hw (h.coord i) (by rw [sum_const,nsmul_eq_mul,mul_one,h.widthCard])

theorem rounding (i : Fin n) :
    ∃ a b : ℤ, ∃ t : ℝ, l i ≤ a ∧ b ≤ u i ∧ (a:ℝ) ≤ means p i ∧ means p i ≤ (b:ℝ) ∧
      ∀ k ∈ Icc a b, -log (width (l i) (u i)) + t * Trunc.x (p i) k ≤ log ((p i).p k) := by
  rcases h.interior i with ⟨hl,hu⟩|⟨e,m⟩
  · let a := ⌊means p i⌋
    let t := log ((p i).p (a+1)) - log ((p i).p a)
    have la : l i ≤ a := Int.le_floor.mpr hl.le
    have au : a < u i := Int.floor_lt.mpr hu
    have e : -log (width (l i) (u i)) ≤ log ((p i).p a) + (means p i-a)*t := by
      refine (h.entropy i).trans ?_
      calc
        _ ≤ ∑ k ∈ Icc (l i) (u i), (p i).p k *
            (log ((p i).p a) + ((k:ℝ)-a)*t) := by
          apply sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left ((h.site i).secant la au
            (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) ((p i).nonneg _)
        _ = _ := by
          simp only [mul_add,mul_sub,← mul_assoc,sum_add_distrib,← sum_mul,sum_sub_distrib,
            h.coord,one_mul,h.meanEq i]
          simp_rw [mul_comm ((p i).p _) (_:ℝ)]
    refine ⟨a,a+1,t,la,au,Int.floor_le _,by push_cast; exact (Int.lt_floor_add_one _).le,?_⟩
    intro k hk
    have := mem_Icc.mp hk
    change _ + t * ((k:ℝ) - means p i) ≤ _
    rcases (show k = a ∨ k = a+1 by omega) with rfl|rfl
    · linarith
    · unfold t at *
      push_cast
      linarith
  · refine ⟨l i,u i,0,le_rfl,le_rfl,m.ge,by rw [e] at m; exact m.le,?_⟩
    have c := h.coord i
    simp [e] at c
    simp [e,c,width]

variable {A : Mat r n} {b : Vec r}

theorem partPos (tu : A.IsTotallyUnimodular) (hb : Central A p b) (a : Param n) :
    0 < part A p l u b a := by
  have hp := massPositive tu hb
  rw [h.event] at hp
  exact sum_pos (fun x hx => mul_pos (h.jointPos (mem_filter.mp hx).1) (exp_pos _))
    ((posCountIff h.site _).mp hp)

theorem startingBound (tu : A.IsTotallyUnimodular) (hb : Central A p b) (a : Param n) :
    -log (part A p l u b a) ≤ ∑ i, log (width (l i) (u i)) := by
  choose L U t hl hu hlm hum g using h.rounding
  have hz : means p ∈ boxFiber A L U b := ⟨⟨hlm,hum⟩,hb⟩
  suffices e : (t+a) ⬝ᵥ (means p - means p) ≤
      log (part A p l u b a) + ∑ i, log (width (l i) (u i)) by
    rw [sub_self,dotProduct_zero] at e
    linarith
  refine affineBound tu _ _ _ ?_ hz
  intro x hx
  obtain ⟨mem,eq⟩ := mem_filter.mp hx
  have hx' : x ∈ Icc l u := Icc_subset_Icc hl hu mem
  have pos := h.jointPos hx'
  have le : tilt p a x ≤ part A p l u b a :=
    single_le_sum (f := tilt p a)
      (fun z _ => mul_nonneg (nn p _) (exp_pos _).le) (mem_filter.mpr ⟨hx',eq⟩)
  have e := log_le_log (show 0 < tilt p a x from mul_pos pos (exp_pos _)) le
  rw [tilt,log_mul pos.ne' (exp_pos _).ne',log_exp,joint,log_prod
    (fun i _ => (h.positive _ _ (Fintype.mem_piFinset.mp hx' i)).ne')] at e
  have z := sum_le_sum (s := univ) (fun i _ => g i (x i) (Fintype.mem_piFinset.mp mem i))
  rw [sum_add_distrib,sum_neg_distrib] at z
  rw [add_dotProduct]
  change -_ + t ⬝ᵥ (liftV x - means p) ≤ _ at z
  linarith

theorem plainPart (A : Mat r n) (b : Vec r) : part A p l u b 0 = mass A p b := by
  rw [h.event]
  simp only [part,tilt,zero_dotProduct,exp_zero,mul_one]
  rfl

end SupportBox
end Mass
