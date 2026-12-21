import EvenKhintchine.EntropyBases

noncomputable section
open Finset Real
namespace EK
namespace Four

theorem support_cs (a : V) (ha : ∑ i, a i ^ 2 = 1) :
    1 ≤ ((nz a).card : ℝ) * ∑ i, (a i ^ 2)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (nz a) (fun _ => (1:ℝ)) (fun i => a i^2)
  have h1 : ∑ i ∈ nz a, a i^2 = 1 :=
    (sum_filter_of_ne (fun i _ hi => by simpa using hi)).trans ha
  have h2 : ∑ i ∈ nz a, (a i^2)^2 = ∑ i, (a i^2)^2 :=
    sum_filter_of_ne fun i _ hi => by simpa using hi
  simpa [h1,h2] using h

private theorem had_bound (y : V) (hy : ∑ i, y i ^ 2 = 1) (hc : (nz y).card = 2)
    (i : Fin 4) : had y i ^ 2 ≤ 1/2 := by
  have h (s : Fin 4 → ℝ) (hs : ∀ j, s j ^ 2 = 1) :
      ((∑ j, s j*y j)/2)^2 ≤ 1/2 := by
    have hh := sum_mul_sq_le_sq_mul_sq (nz y) s y
    have h1 : ∑ j ∈ nz y, s j*y j = ∑ j, s j*y j :=
      sum_filter_of_ne fun j _ hj hy' => hj (by rw [hy',mul_zero])
    have h2 : ∑ j ∈ nz y, y j^2 = 1 :=
      (sum_filter_of_ne (fun j _ hj => by simpa using hj)).trans hy
    simp [hs,h1,h2,hc] at hh
    linarith
  let s : Fin 4 → ℝ := fun j => if i = 0 ∨ j = 0 ∨ i = j then 1 else -1
  have he : had y i = (∑ j, s j * y j)/2 := by
    fin_cases i <;> norm_num [had,s,Fin.sum_univ_four, Fin.reduceFinMk,Fin.isValue] <;>
      simp (config:={decide:=true}) <;> ring
  rw [he]
  apply h
  intro j; unfold s; split <;> norm_num

theorem had_twice (a : V) : had (had a) = a := by
  have h (b : V) : had b 0 = (b 0+b 1+b 2+b 3)/2 := rfl
  have i (b : V) : had b 1 = (b 0+b 1-b 2-b 3)/2 := rfl
  have j (b : V) : had b 2 = (b 0-b 1+b 2-b 3)/2 := rfl
  have k (b : V) : had b 3 = (b 0-b 1-b 2+b 3)/2 := rfl
  funext l; fin_cases l <;> simp only [Fin.isValue,Fin.reduceFinMk,h,i,j,k] <;> ring

theorem two_supports (a : V) (ha : ∑ i, a i^2 = 1) (hn : ¬ IsFlat a)
    (ht : entropy a = entropy (flat 4)) :
    (nz (had a)).card = 2 ∧ defect a = 1/4 := by
  rw [entropy_formula a ha,four_tie.2.2.2] at ht
  let y := had a
  let x := reflect y
  have hy := had_unit a ha
  have hx := (norm y).trans hy
  have he : information x + information y = -2*log 2 := by unfold x y; linarith
  have hk : ((nz x).card : ℝ) = 4 * ∑ i, (y i^2)^2 := support_equation y hy he
  have hl := support_equation x hx (by rw [show reflect x = y from reflect_twice _,add_comm];exact he)
  rw [show reflect x = y from reflect_twice _] at hl
  have hv : 0 < defect a := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _)
    (Ne.symm (mt (defect_zero a).mp hn))
  have hc : (∑ i, (x i^2)^2) + (∑ i, (y i^2)^2) = 5/4-defect a := collision a ha
  have hh : (nz x).card + (nz y).card < 5 := by
    have : ((nz x).card:ℝ) + (nz y).card < 5 := by linarith
    exact_mod_cast this
  have hm : 4 ≤ (nz x).card * (nz y).card := by
    have : 4 ≤ ((nz x).card:ℝ) * (nz y).card := by
      linarith only [support_cs y hy,congrArg (fun z : ℝ => z * (nz y).card) hk]
    exact_mod_cast this
  have h2 : (nz x).card = 2 ∧ (nz y).card = 2 := by
    generalize (nz x).card = m, (nz y).card = n at hh hm ⊢
    have : m ≤ 4 := by omega
    interval_cases m <;> omega
  rw [h2.1] at hk
  rw [h2.2] at hl
  norm_num at hk hl
  exact ⟨h2.2,by linarith⟩

end Four

def IsPair {n : ℕ} (a : Fin n → ℝ) := ∀ i, a i ^ 2 = 0 ∨ a i ^ 2 = 1/2

private theorem pair_of_entropy (a : Four.V) (ha : ∑ i, a i^2 = 1)
    (hn : ¬ IsFlat a) (ht : entropy a = entropy (flat 4)) : IsPair a := by
  obtain ⟨hc,hv⟩ := Four.two_supports a ha hn ht
  have hh (i) : a i ^ 2 ≤ 1/2 := by
    simpa only [Four.had_twice] using Four.had_bound _ (Four.had_unit a ha) hc i
  have hz : ∑ i, (a i ^ 2)*(1/2-a i ^ 2) = 0 := by
    norm_num [defect,Fin.sum_univ_four] at hv ha ⊢
    linarith
  intro i
  have h := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (hh j))).mp hz i (mem_univ i)
  exact (mul_eq_zero.mp h).imp_right fun e => (sub_eq_zero.mp e).symm

theorem pair_permutation (a : Four.V) (ha : ∑ i, a i^2 = 1) (hp : IsPair a) :
    ∃ e : Equiv.Perm (Fin 4), ∀ i, |a i| = padded (e i) := by
  have h (i) : a i^2 = if a i ≠ 0 then (1:ℝ)/2 else 0 := by
    split
    · exact (hp i).resolve_left (by simp_all)
    · simp_all
  have hc : (Four.nz a).card = 2 := by
    simp_rw [h] at ha
    rw [← sum_filter,sum_const,nsmul_eq_mul] at ha
    have : ((Four.nz a).card : ℝ) = 2 := by unfold Four.nz; linarith
    exact_mod_cast this
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc
  let f : Bool → Fin 4 := fun b => if b then i else j
  let g : Bool → Fin 4 := fun b => if b then 0 else 1
  obtain ⟨e,he'⟩ := Equiv.Perm.exists_extending_pair f g
    (by intro b c; cases b <;> cases c <;> simp [f,hij,hij.symm])
    (by intro b c; cases b <;> cases c <;> simp [g])
  have hi : e i = 0 := he' true
  have hj : e j = 1 := he' false
  refine ⟨e,fun k => ?_⟩
  have hk : a k ≠ 0 ↔ e k = 0 ∨ e k = 1 := by
    rw [← hi,← hj,e.injective.eq_iff,e.injective.eq_iff]
    have hx := show k ∈ Four.nz a ↔ k = i ∨ k = j by rw [he];simp
    simpa [Four.nz] using hx
  rw [← sqrt_sq_eq_abs, h]
  simp only [hk]
  have hs : √((1:ℝ)/2) = √2/2 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  generalize e k = l
  fin_cases l <;> simp (config:={decide:=true}) [padded] <;> simpa using hs

theorem logarithmic_four_eq (a : Four.V) (ha : ∑ i, a i^2 = 1) :
    entropy a = entropy (flat 4) ↔ IsFlat a ∨ IsPair a := by
  constructor
  · intro ht
    exact or_iff_not_imp_left.mpr fun hn => pair_of_entropy a ha hn ht
  rintro (hf|hp)
  · have hd := deriv_moment a
    rw [show moment a = moment (flat 4) by funext p; exact flat_eq hf p] at hd
    exact hd.unique (deriv_moment _)
  obtain ⟨e,he⟩ := pair_permutation a ha hp
  have hd := deriv_moment a
  rw [show moment a = moment padded by
        funext p; exact (moment_moduli (b:=padded ∘ e) he p).trans (moment_perm e padded p)] at hd
  exact (hd.unique (deriv_moment _)).trans (four_tie.2.2.1.trans four_tie.2.2.2.symm)

theorem entropy_zero_cons {n : ℕ} (a : Fin n → ℝ) :
    entropy (Fin.cons (0:ℝ) a) = entropy a := by
  have hd := deriv_moment (Fin.cons (0:ℝ) a)
  rw [show moment (Fin.cons (0:ℝ) a) = moment a by funext p;exact moment_zero_cons a p] at hd
  exact hd.unique (deriv_moment _)

theorem logarithmic_three (a : Fin 3 → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a ≤ log 2 / 2 ∧ (entropy a = log 2 / 2 ↔ IsPair a) := by
  let b : Four.V := Fin.cons 0 a
  have hb : ∑ i, b i^2 = 1 := by simpa [b,Fin.sum_univ_succ] using ha
  have hf : ¬ IsFlat b := by
    intro h
    have hx := h 0
    simp [b] at hx
    exact (show 0 < √(4:ℝ) by positivity).ne hx
  have ht := logarithmic_four_eq b hb
  have hl := endpoint (hb.trans (flat_unit (n:=4) (by decide)).symm) 0
    (fun p hp hq => by simpa using (sharp_four p hp (by linarith) b hb).1)
  rw [four_tie.2.2.2, show entropy b = entropy a from entropy_zero_cons _] at ht hl
  rw [or_iff_right hf] at ht
  refine ⟨by simpa using hl,ht.trans ⟨fun h i => ?_,fun h i => ?_⟩⟩
  · simpa [b] using h i.succ
  · cases i using Fin.cases
    · simp [b]
    · rename_i i;simpa [b] using h i

theorem logarithmic_two_eq (a : Fin 2 → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a = entropy (flat 2) ↔ IsFlat a := by
  have hh (b : Fin 2 → ℝ) (hb : ∑ i, b i^2 = 1) : entropy b = log 2/2 ↔ IsFlat b := by
    have he := (logarithmic_three (Fin.cons 0 b) (by simpa [Fin.sum_univ_succ] using hb)).2
    rw [entropy_zero_cons] at he
    rw [he,← defect_zero]
    norm_num [Fin.sum_univ_two,defect] at hb ⊢
    constructor
    · intro h
      have hi := h (Fin.succ (0:Fin 2))
      have hj := h (Fin.succ (1:Fin 2))
      simp only [Fin.cons_succ] at hi hj
      rcases hi with h|h <;> rcases hj with k|k <;> rw [h,k] <;> first | norm_num; done | linarith
    · intro h i
      cases i using Fin.cases
      · simp
      rename_i i
      simp only [Fin.cons_succ]
      right
      fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (b 0 ^2-1/2),sq_nonneg (b 1 ^2-1/2)]
  rw [(hh (flat 2) (flat_unit (by decide))).mpr (fun i => abs_of_nonneg (by unfold flat;positivity))]
  exact hh a ha
end EK
