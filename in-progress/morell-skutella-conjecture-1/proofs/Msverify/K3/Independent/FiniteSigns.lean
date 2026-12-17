import Msverify.Question
import Mathlib.Data.Fintype.Pigeonhole

namespace Msverify.Signs

open Finset

variable {I : Type} [Fintype I]

def box (n : ℕ) : ℕ := (4*n+1)^n

theorem collide {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1)
    {j : I} (hj : x j = 1) :
    ∃ (z : I → ℕ) (t : ℝ), 0 < t ∧ 0 < z j ∧ (∀ i, z i ≤ box (Fintype.card I)) ∧
      ∀ i, |(z i : ℝ) - t*x i| < 1 / (4*(Fintype.card I : ℝ)+1) := by
  classical
  let n := Fintype.card I
  let C := 4*n+1
  let B := box n
  have hc : (0:ℝ) < C := by unfold C; positivity
  let p (u : ℕ) (i : I) := ⌊(u : ℝ)*x i⌋₊
  let f (u : ℕ) (i : I) := (u : ℝ)*x i - p u i
  have hf (u i) : 0 ≤ f u i ∧ f u i < 1 := by
    have h := Nat.floor_le (show 0 ≤ (u : ℝ)*x i from mul_nonneg (by positivity) (hx i))
    have g := Nat.lt_floor_add_one ((u : ℝ)*x i)
    unfold f p
    constructor <;> linarith
  let code (u : Fin (B+1)) (i : I) : Fin C :=
    ⟨⌊(C:ℝ)*f u.val i⌋₊, (Nat.floor_lt (mul_nonneg hc.le (hf _ _).1)).mpr
      (by simpa using mul_lt_mul_of_pos_left (hf u.val i).2 hc)⟩
  have hcard : Fintype.card (I → Fin C) < Fintype.card (Fin (B+1)) := by
    simp [B,box,C,n]
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  wlog h : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hab.symm)
  have hle (i : I) : p a.val i ≤ p b.val i :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le : (a.val:ℝ) ≤ b.val) (hx i))
  have hlt : a.val < b.val := h
  refine ⟨fun i => p b.val i - p a.val i, (b.val:ℝ)-a.val,
    sub_pos.mpr (by exact_mod_cast hlt),?_,?_,?_⟩
  · simpa [p,hj] using Nat.sub_pos_of_lt hlt
  · intro i
    have hb : p b.val i ≤ b.val := by
      simpa using Nat.floor_mono (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg (α := ℝ) b.val))
    exact (Nat.sub_le _ _).trans (hb.trans (Nat.le_of_lt_succ b.isLt))
  intro i
  have eq : ⌊(C:ℝ)*f a.val i⌋₊ = ⌊(C:ℝ)*f b.val i⌋₊ :=
    congrArg Fin.val (congrFun he i)
  have hl (u) := Nat.floor_le (mul_nonneg hc.le (hf u i).1)
  have hh (u) := Nat.lt_floor_add_one ((C:ℝ)*f u i)
  have close : |f a.val i - f b.val i| < 1/(C:ℝ) := by
    rw [lt_div_iff₀ hc,← abs_of_pos hc,← abs_mul,abs_lt]
    have ha := hl a.val
    have hb := hh a.val
    rw [eq] at ha hb
    constructor <;> linarith [hl b.val,hh b.val]
  have hC : (C:ℝ) = 4*(Fintype.card I : ℝ)+1 := by simp [C,n]
  rw [← hC,Nat.cast_sub (hle i)]
  convert close using 2
  unfold f
  ring


abbrev Form (I : Type) := (Finset I × Finset I) × (Finset I × Finset I)

noncomputable def value (a : Form I) (x : I → ℝ) : ℝ :=
  ((∑ i ∈ a.1.1, x i) + ∑ i ∈ a.1.2, x i) -
  ((∑ i ∈ a.2.1, x i) + ∑ i ∈ a.2.2, x i)

def unit (i : I) : Form I := (({i},∅),∅,∅)

omit [Fintype I] in
theorem single (x : I → ℝ) (i : I) : value (unit i) x = x i := by simp [value,unit]

omit [Fintype I] in
theorem opp (x : I → ℝ) (a : Form I) : value a.swap x = -value a x := by
  simp [value]

omit [Fintype I] in
theorem sub (x y : I → ℝ) (t : ℝ) (a : Form I) :
    value a (fun i => x i - t*y i) = value a x - t * value a y := by
  simp only [value,sum_sub_distrib,← mul_sum]
  ring

noncomputable def lift (v : I → ℕ) : I → ℝ := fun i => v i

omit [Fintype I] in
theorem add (v w : I → ℕ) (a : Form I) :
    value a (lift (fun i => v i+w i)) = value a (lift v) + value a (lift w) := by
  simp only [lift,value,Nat.cast_add,sum_add_distrib]
  ring

omit [Fintype I] in
theorem gap {v : I → ℕ} {a : Form I} (h : 0 < value a (lift v)) :
    1 ≤ value a (lift v) := by
  let z := ((∑ i ∈ a.1.1, (v i:ℤ)) + ∑ i ∈ a.1.2, (v i:ℤ)) -
    ((∑ i ∈ a.2.1, (v i:ℤ)) + ∑ i ∈ a.2.2, (v i:ℤ))
  have he : value a (lift v) = z := by simp [z,value,lift]
  rw [he] at h ⊢
  have ht : 0 < z := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ z by omega)

theorem approx {x : I → ℝ} {v : I → ℕ} {t : ℝ} (ht : 0 < t)
    (h : ∀ i, |(v i : ℝ) - t*x i| < 1 / (4*(Fintype.card I : ℝ)+1))
    {a : Form I} (ha : 0 < value a (lift v)) : 0 < value a x := by
  let n : ℝ := Fintype.card I
  let δ := 1 / (4*n+1)
  have hn : 0 ≤ n := by unfold n; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have b (S : Finset I) : |∑ i ∈ S, (lift v i - t*x i)| ≤ n*δ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ => δ) fun i _ => (h i).le).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast card_le_univ S) hd.le
  have key : value a (fun i => lift v i - t*x i) ≤ 4*n*δ := by
    unfold value
    linarith [(abs_le.mp (b a.1.1)).2,(abs_le.mp (b a.1.2)).2,
      (abs_le.mp (b a.2.1)).1,(abs_le.mp (b a.2.2)).1]
  rw [sub] at key
  have hh : 4*n*δ < 1 := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  by_contra! hle
  linarith [gap ha,mul_nonpos_of_nonneg_of_nonpos ht.le hle]

theorem piece {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {j : I} (hj : 0 < x j) :
    ∃ v : I → ℕ, (∀ i, v i ≤ box (Fintype.card I)) ∧
      (∃ a : Form I, 0 < value a (lift v)) ∧
      ∀ a : Form I, 0 < value a (lift v) → 0 < value a x := by
  obtain ⟨l,_,hl⟩ := exists_max_image univ x ⟨j,mem_univ j⟩
  have hp := hj.trans_le (hl j (mem_univ j))
  obtain ⟨v,t,ht,hv,hb,he⟩ := collide (x := fun i => x i / x l)
    (fun i => div_nonneg (hx i) hp.le)
    (fun i => (div_le_one hp).mpr (hl i (mem_univ i))) (div_self hp.ne')
  refine ⟨v,hb,⟨unit l,?_⟩,fun a ha => ?_⟩
  · rw [single]; unfold lift; exact_mod_cast hv
  apply approx (v := v) (div_pos ht hp) _ ha
  intro i
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact he i


noncomputable def positive (x : I → ℝ) : Finset (Form I) := by
  classical
  exact univ.filter fun a => 0 < value a x

theorem mem (x : I → ℝ) (a : Form I) : a ∈ positive x ↔ 0 < value a x := by
  classical
  simp [positive]

theorem peel {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {v : I → ℕ}
    (hp : ∃ a, 0 < value a (lift v))
    (hv : ∀ a, 0 < value a (lift v) → 0 < value a x) :
    ∃ (y : I → ℝ), (∀ i, 0 ≤ y i) ∧ (positive y).card < (positive x).card ∧
      ∀ a, 0 < value a x ↔ 0 < value a y ∨ 0 < value a (lift v) := by
  classical
  obtain ⟨a,ha⟩ := hp
  let ratio := fun b => value b x / value b (lift v)
  obtain ⟨m,hm,hl⟩ := exists_min_image (positive (lift v)) ratio ⟨a,(mem ..).mpr ha⟩
  have hmp := (mem ..).mp hm
  have ht : 0 < ratio m := div_pos (hv m hmp) hmp
  let y := fun i => x i - ratio m*lift v i
  have nonneg (b : Form I) (hb : 0 ≤ value b x) : 0 ≤ value b y := by
    unfold y
    rw [sub]
    apply sub_nonneg.mpr
    rcases le_or_gt (value b (lift v)) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans hb
    exact (le_div_iff₀ h).mp (hl b ((mem ..).mpr h))
  have old (b : Form I) (h : 0 < value b y) : 0 < value b x := by
    by_contra! hn
    have hh := nonneg b.swap (by rw [opp]; exact neg_nonneg.mpr hn)
    rw [opp] at hh
    linarith
  refine ⟨y,fun i => ?_,?_,fun b => ?_⟩
  · simpa only [single] using nonneg (unit i) (by rw [single]; exact hx i)
  · apply card_lt_card
    have hm0 : value m y = 0 := by
      unfold y
      rw [sub]
      unfold ratio
      rw [div_mul_cancel₀ _ hmp.ne',sub_self]
    exact ⟨fun b hb => (mem ..).mpr (old b ((mem ..).mp hb)),
      fun h => (lt_irrefl (0:ℝ)) (hm0 ▸ (mem ..).mp
        (h ((mem ..).mpr (hv m hmp))))⟩
  constructor
  · intro h
    rcases le_or_gt (value b (lift v)) 0 with h'|h'
    · left
      unfold y
      rw [sub]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h']
    exact Or.inr h'
  exact fun h => h.elim (old b) (hv b)

theorem compress (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (m : ℕ) (hm : (positive x).card ≤ m) :
    ∃ z : I → ℕ, (∀ i, z i ≤ m * box (Fintype.card I)) ∧
      ∀ a, 0 < value a x ↔ 0 < value a (lift z) := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
  by_cases h : ∃ j, 0 < x j
  · obtain ⟨j,hj⟩ := h
    obtain ⟨v,hb,hp,hv⟩ := piece hx hj
    obtain ⟨y,hy,hs,he⟩ := peel hx hp hv
    obtain ⟨w,hw,hw'⟩ := ih (positive y).card (hs.trans_le hm) y hy le_rfl
    refine ⟨fun i => w i + v i,fun i => ?_,fun a => ?_⟩
    · have hh := Nat.mul_le_mul_right (box (Fintype.card I)) (Nat.succ_le_of_lt (hs.trans_le hm))
      rw [Nat.succ_mul] at hh
      exact (Nat.add_le_add (hw i) (hb i)).trans hh
    rw [add,he,hw']
    constructor
    · have back := he a.swap
      rw [hw',opp,opp,opp] at back
      have fwd := he a
      rw [hw'] at fwd
      rintro (h|h) <;> by_contra! hn <;>
        have ha : 0 < value a x := fwd.mpr (by first | exact Or.inl h | exact Or.inr h)
      · have := back.mpr (Or.inr (by linarith)); linarith
      · have := back.mpr (Or.inl (by linarith)); linarith
    intro h
    by_contra! hh
    linarith
  push Not at h
  have hz : x = lift (fun _ => 0) := funext fun i => by
    simp [lift,le_antisymm (h i) (hx i)]
  exact ⟨fun _ => 0,fun i => Nat.zero_le _,fun a => by rw [hz]⟩


def bound (n : ℕ) : ℕ := ((2^n * 2^n) * (2^n * 2^n)) * box n

/-- One bounded integral replacement preserves all comparisons jointly. -/
theorem replace (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ z : I → ℕ, (∀ i, z i ≤ bound (Fintype.card I)) ∧
      ∀ A B C D : Finset I,
        ((∑ i ∈ A, x i) + ∑ i ∈ B, x i < (∑ i ∈ C, x i) + ∑ i ∈ D, x i) ↔
        ((∑ i ∈ A, (z i : ℝ)) + ∑ i ∈ B, (z i : ℝ) <
         (∑ i ∈ C, (z i : ℝ)) + ∑ i ∈ D, (z i : ℝ)) := by
  obtain ⟨z,hz,he⟩ := compress x hx _ (card_le_univ _)
  refine ⟨z,?_,fun A B C D => ?_⟩
  · simpa only [Form,Fintype.card_prod,Fintype.card_finset,bound] using hz
  simpa only [value,lift,sub_pos] using he ((C,D),A,B)

end Msverify.Signs
