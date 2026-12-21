import SmallCaps.BoundaryZero

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-- Only directions with a nontrivial linear response are needed. -/
structure Pattern (β : Fin n → ℕ) (w : Vec n) : Prop where
  pos : 0 < H β
  unit : normSq w=1
  force : 1 ≤ |linearTerm β w|

def tariff (o : Bool) (β : Fin n → ℕ) (w : Vec n) (h : ℝ) :=
  if o then 2/3*H β+h^2/(8*linearTerm β w^2)
  else 4/3*H β+|H β^2-h| *moment w/|linearTerm β w|

def tariffs (o : Bool) (h : ℝ) : Set ℝ :=
  {v | ∃ n : ℕ, ∃ (β : Fin n → ℕ) (w : Vec n), Pattern β w ∧ tariff o β w h=v}

def boundary (o : Bool) (h : ℝ) := sInf (tariffs o h)

theorem Pattern.nonzero (hp : Pattern β w) : linearTerm β w ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le hp.force)

theorem Pattern.gap (hp : Pattern β w) : 12 ≤ H β := (H_gap β).resolve_left hp.pos.ne'

theorem Pattern.floor (hp : Pattern β w) (o : Bool) (h : ℝ) :
    8 ≤ tariff o β w h := by
  have hm := moment_positive w
  cases o
  · simp only [tariff,Bool.false_eq_true,if_false]
    exact le_add_of_le_of_nonneg (by linarith only [hp.gap]) (by positivity)
  simp only [tariff,if_true]
  exact le_add_of_le_of_nonneg (by linarith only [hp.gap]) (by positivity)

def singleDir (i : Fin n) : Vec n := fun j => if i=j then 1 else 0

theorem single_point (i : Fin n) :
    normSq (singleDir i)=1 ∧ moment (singleDir i)=1 := by
  have hm (x : Cube n) : |lin (singleDir i) x|=1 := by
    simp [lin,singleDir,ite_mul]
    cases h : x i <;> simp [X,h]
  simp [normSq,singleDir,moment,hm,E_const]

theorem single_force (β : Fin n → ℕ) (i : Fin n) (hi : 2 ≤ β i) :
    6 ≤ linearTerm β (singleDir i) := by
  have ht : 2 ≤ (β i:ℝ) := by exact_mod_cast hi
  rw [linearTerm]
  simp only [singleDir,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2)
    (show 0 ≤ (β i:ℝ) by positivity),ht]

theorem some_force (hh : 0 < H β) :
    ∃ w : Vec n, Pattern β w ∧ 6 ≤ |linearTerm β w| := by
  have ht : ∃ i, 2 ≤ β i := by
    by_contra! hf
    have hz : H β=0 := by
      unfold H excess
      apply sum_eq_zero
      intro i _
      rcases (show β i=0 ∨ β i=1 by have := hf i; omega) with he|he <;> simp [charge,he]
    exact hh.ne' hz
  obtain ⟨i,hi⟩ := ht
  have he := (single_force β i hi).trans (le_abs_self _)
  exact ⟨_,⟨hh,(single_point i).1,(by norm_num : (1:ℝ) ≤ 6).trans he⟩,he⟩

theorem tariffs_nonempty (o : Bool) (h : ℝ) : (tariffs o h).Nonempty := by
  obtain ⟨w,hw,_⟩ := some_force (β:=spike 0 2) (by norm_num [spike_H,charge])
  exact ⟨_,_,_,w,hw,rfl⟩

theorem boundary_floor (o : Bool) (h : ℝ) : 8 ≤ boundary o h := by
  apply le_csInf (tariffs_nonempty o h)
  rintro _ ⟨_,_,_,hp,rfl⟩
  exact hp.floor _ _

theorem Pattern.upper (hp : Pattern β w) (o : Bool) (h : ℝ) :
    boundary o h ≤ tariff o β w h := by
  refine csInf_le ⟨8,?_⟩ ⟨n,β,w,hp,rfl⟩
  rintro _ ⟨_,_,_,hu,rfl⟩
  exact hu.floor _ _

theorem Pattern.modulus (hp : Pattern β w) (o : Bool) (a b : ℝ) :
    tariff o β w a ≤ tariff o β w b+(|a^2-b^2| + |a-b|) := by
  have hl := zero_lt_one.trans_le hp.force
  cases o
  · simp only [tariff,Bool.false_eq_true,if_false]
    have hg : |H β^2-a|-|H β^2-b| ≤ |a-b| := by
      have ht := abs_sub_abs_le_abs_sub (H β^2-a) (H β^2-b)
      rwa [show H β^2-a-(H β^2-b)= -(a-b) by ring,abs_neg] at ht
    have hq : (|H β^2-a|-|H β^2-b|)*moment w/|linearTerm β w| ≤ |a-b| := by
      rw [div_le_iff₀ hl]
      exact (mul_le_mul_of_nonneg_right hg (moment_positive _)).trans
        (mul_le_mul_of_nonneg_left ((moment_hi hp.unit.le).trans hp.force) (abs_nonneg _))
    rw [sub_mul,sub_div] at hq
    linarith only [hq,abs_nonneg (a^2-b^2)]
  simp only [tariff,if_true]
  have ht := pow_le_pow_left₀ zero_le_one hp.force 2
  rw [sq_abs,one_pow] at ht
  have hh := div_le_self (abs_nonneg (a^2-b^2))
    (by linarith only [ht] : 1 ≤ 8*linearTerm β w^2)
  have he := (div_le_div_of_nonneg_right (le_abs_self (a^2-b^2))
    (show 0 ≤ 8*linearTerm β w^2 by positivity)).trans hh
  rw [sub_div] at he
  linarith only [he,abs_nonneg (a-b)]

theorem boundary_modulus (o : Bool) (a b : ℝ) :
    |boundary o a-boundary o b| ≤ |a^2-b^2| + |a-b| := by
  have hh (u v : ℝ) : boundary o u-(|u^2-v^2| + |u-v|) ≤ boundary o v := by
    apply le_csInf (tariffs_nonempty o v)
    rintro _ ⟨_,_,_,hp,rfl⟩
    linarith only [hp.upper o u,hp.modulus o u v]
  have h1 := hh b a
  rw [abs_sub_comm (b^2),abs_sub_comm b] at h1
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [hh a b]⟩

end SmallCaps.Grid

