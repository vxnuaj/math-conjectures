import Covering.IdleCount
import Covering.Precision

/-! The same number of idle and active witnesses suffices. The distinct
letter version will only be used when the alphabet is large. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {I : Type} [Fintype I] [DecidableEq I] {q d l r : ℕ} [NeZero q]
    {g : Bool} {D : Finset I}

def cap (q d l : ℕ) := number (q/4) d l

omit [NeZero q] in
lemma enough (hg : g = true → 4*d ≤ q) :
    cap q d l ≤ d.choose l * choices g (q/2) (d-l) := by
  apply Nat.mul_le_mul_left
  unfold choices
  split
  · exact le_trans (Nat.pow_le_pow_left (by have := hg ‹_›; omega) _)
      (Nat.pow_sub_le_descFactorial ..)
  exact Nat.pow_le_pow_left (by omega) _

lemma idle_count (hg : g = true → 4*D.card ≤ q) (x : I → Fin q) :
    cap q D.card l ≤ (anchors g D x l).card := by
  let f := Fin.castLEEmb (by omega : q/2 ≤ q)
  apply (enough hg).trans
  apply count (x:=x) f
  intro P hp h
  refine mem_filter.mpr ⟨hp,?_⟩
  intro i hi ha
  have he := fixed.mp ha
  have ha' : i ∉ stars P := fun hc => he.2 (by simp [plain,star.mp hc])
  obtain ⟨y,hy⟩ := h i (mem_sdiff.mpr ⟨hi,ha'⟩)
  apply he.1
  have hy' : (f y).val < q/2 := y.isLt
  simp [plain,← some_read ha',← hy,collapse,hy']

lemma busy_count (hq : 16 ≤ q) (hg : g = true → 4*D.card ≤ q) (x : I → Fin q) :
    cap q D.card l ≤ (requests g true D x l).card := by
  let f : Fin (q/2) ↪ Fin q :=
    ⟨fun i => ⟨i.val+q/2,by omega⟩,fun i j he =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))⟩
  apply (enough hg).trans
  apply count (x:=x) f
  intro P hp h
  refine mem_filter.mpr ⟨hp,?_⟩
  intro _ i hi
  rw [active]
  by_cases ha : i ∈ stars P
  · simp [plain,star.mp ha]
  obtain ⟨y,hy⟩ := h i (mem_sdiff.mpr ⟨hi,ha⟩)
  have hy' : ¬(f y).val < q/2 := by change ¬ y.val+q/2 < q/2; omega
  have hy'' : f y ≠ 0 := fun h0 => hy' (by rw [h0,Fin.val_zero]; omega)
  simp [plain,← some_read ha,← hy,collapse,hy',hy'']

lemma all_count (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    D.card.choose l * choices g q (D.card-l) ≤ (requests g false D x l).card := by
  apply count (x:=x) (Function.Embedding.refl _)
  exact fun _ hp _ => mem_filter.mpr ⟨hp,by simp⟩

lemma portion (hr : 64 ≤ r) (hg : g = true → r*d^2 ≤ q) :
    (1 - err r) * (q:ℝ)^(d-l) ≤ choices g q (d-l) := by
  have he := err_pos hr
  cases g
  · simp only [choices, Bool.false_eq_true,↓reduceIte,Nat.cast_pow]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hq' : (r:ℝ)*d^2 ≤ q := by exact_mod_cast hg rfl
  have hr' : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hl' : ((d-l:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d l
  have hd' : (d:ℝ) ≤ q := by
    have h := hg rfl
    have h' : d ≤ q := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) <|
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < r)) h
    exact_mod_cast h'
  have h1 : 1-err r ≤ 1+((d-l:ℕ):ℝ)*(-(d:ℝ)/q) := by
    have hr'' : (0:ℝ) < r := by linarith
    have h2 : (r:ℝ)*((d-l:ℕ):ℝ)*d ≤ q :=
      le_trans (by rw [sq,← mul_assoc]; gcongr) hq'
    unfold err
    field_simp
    linarith
  have h2 : (-2:ℝ) ≤ -(d:ℝ)/q := by
    rw [le_div_iff₀ hq]
    linarith
  apply (mul_le_mul_of_nonneg_right (h1.trans (one_add_mul_le_pow h2 (d-l)))
    (pow_nonneg hq.le _)).trans
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hq.ne']
  have h3 := Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial q (d-l))
  rw [Nat.cast_pow] at h3
  apply le_trans _ h3
  apply pow_le_pow_left₀ (by linarith)
  have hd'' : d ≤ q := by exact_mod_cast hd'
  exact (show (q:ℝ)+ -(d:ℝ) ≤ ((q+1-(d-l):ℕ):ℝ) from by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; linarith)

end Cube.Idle
