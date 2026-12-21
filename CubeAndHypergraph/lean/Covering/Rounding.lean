import Covering.Vertex
import Covering.Bernoulli

/-! Whole-level rounding in the cube, uniformly in the alphabet. -/
open Finset Real Classical Covers.Law
noncomputable section
namespace Cube
open Bernoulli

theorem flat_indicator {X : Type} [Fintype X] [Nonempty X]
    (f : X → Prop) [DecidablePred f] :
    (flat X).avg (fun x => if f x then 1 else 0) =
    ((univ.filter f).card:ℝ)/Fintype.card X := by
  unfold Covers.Law.avg flat
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  ring

variable {n d q t : ℕ} [NeZero q] {u : ℝ}

lemma balance (hq : 2 ≤ q) :
    ∃ (Y : Fin q → ℝ) (p : ℝ), (∀ x, Y x = 0 ∨ Y x = 1) ∧
      (flat (Fin q)).avg Y = p ∧ 1/6 ≤ p*(1-p) := by
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr
    (show q/2 ≤ (univ : Finset (Fin q)).card by simp; omega)
  refine ⟨fun x => if x ∈ B then 1 else 0,((q/2:ℕ):ℝ)/q,fun _ => ?_,?_,?_⟩
  · dsimp; split <;> simp
  · rw [flat_indicator,Fintype.card_fin,show univ.filter (fun x => x ∈ B) = B by ext; simp,
      (mem_powersetCard.mp hB).2]
  have h : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hh : 1/(3:ℝ) ≤ ((q/2:ℕ):ℝ)/q := by
    rw [div_le_div_iff₀ (by norm_num) h,one_mul]
    exact_mod_cast show q ≤ q/2*3 by omega
  have he : ((q/2:ℕ):ℝ)/q ≤ 1/2 := by
    rw [div_le_div_iff₀ h (by norm_num),one_mul]
    exact_mod_cast show q/2*2 ≤ q by omega
  nlinarith

def rounding (n : ℕ) (Y : Fin q → ℝ) (u : ℝ) :=
  (univ : Finset (Word n q)).filter (fun x => accept u (Bernoulli.count Y x))

omit [NeZero q] in
lemma rounding_count (D : Finset (Fin n)) (x : Word n q) (Y : Fin q → ℝ) (u : ℝ) :
    let a := ∑ i ∈ Dᶜ, Y (x i)
    (rounding n Y u ∩ face D x).card =
      (univ.filter fun w : ↥D → Fin q => accept u (a+Bernoulli.count Y w)).card := by
  intro a
  let f := fun y : Word n q => fun i : ↥D => y i.val
  have hi : Set.InjOn f ↑(face D x) := by
    intro y hy z hz he
    funext i
    by_cases h : i ∈ D
    · exact congrFun he ⟨i,h⟩
    rw [onFace.mp hy i h,onFace.mp hz i h]
  have hh : (face D x).image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hi,faceCard,card_univ,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_fin]
  have h (y : Word n q) (hy : y ∈ face D x) :
      Bernoulli.count Y y = a + Bernoulli.count Y (f y) := by
    have he : a = ∑ i ∈ Dᶜ, Y (y i) :=
      sum_congr rfl fun i hi => by rw [onFace.mp hy i (mem_compl.mp hi)]
    rw [he,add_comm]
    unfold Bernoulli.count
    rw [← sum_add_sum_compl D (fun i => Y (y i)),D.sum_subtype (fun i => Iff.rfl)]
  symm
  rw [← hh,filter_image,card_image_of_injOn (hi.mono (by exact filter_subset _ _))]
  congr 1
  ext y
  by_cases hy : y ∈ face D x
  · simp [rounding,hy,h y hy]
  simp [rounding,hy]

lemma rounding_error (D : Finset (Fin n)) (x : Word n q) (hd : 0 < D.card)
    {Y : Fin q → ℝ} {v : ℝ} (hy : ∀ x, Y x = 0 ∨ Y x = 1) (hp : (flat (Fin q)).avg Y = v)
    (hv : 1/6 ≤ v*(1-v)) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |((rounding n Y u ∩ face D x).card:ℝ)/(q:ℝ)^D.card-u| ≤ 6 / √(D.card:ℝ) := by
  have he := discrepancy (I := ↥D) hy hp hv (by simpa using hd) hu (∑ i ∈ Dᶜ, Y (x i))
  rw [flat_indicator,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow] at he
  rw [rounding_count]
  exact he

theorem dense_vertex (hq : 2 ≤ q) (hd : 0 < d) (hn : d ≤ n) (ht : t ≤ q^d) :
    affordable (Fin n) q d 0 t ((t:ℝ)/(q:ℝ)^d + 12/√(d:ℝ)) := by
  let p := (t:ℝ)/(q:ℝ)^d
  let u := p+6/√(d:ℝ)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  by_cases hu : u ≤ 1
  · obtain ⟨Y,v,hy,hp,hv⟩ := balance hq
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold u p; positivity,hu⟩
    apply affordable_zero.mpr
    refine ⟨rounding n Y u,?_,?_⟩
    · intro D he x
      have h := (abs_le.mp (rounding_error D x (by omega) hy hp hv hu')).1
      rw [he] at h
      have h' : p ≤ ((rounding n Y u ∩ face D x).card:ℝ)/(q:ℝ)^d := by unfold u at h; linarith
      exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<(q:ℝ)^d)).mp h')
    have h := (abs_le.mp (rounding_error univ (fun _ : Fin n => (0 : Fin q))
      (by simp; omega) hy hp hv hu')).2
    have he : face univ (fun _ : Fin n => (0 : Fin q)) = univ := by ext; simp [face]
    rw [he,inter_univ,card_univ,Fintype.card_fin] at h
    have hm : 6/√(n:ℝ) ≤ 6/√(d:ℝ) := by gcongr
    rw [← div_le_iff₀ (by positivity)]
    change _ ≤ p + _
    rw [show (12:ℝ) = 6+6 by norm_num,add_div]
    unfold u at h ⊢; linarith
  apply (full (Fin n) (l := 0) (d := d) (q := q) (by rwa [num_zero])).mono le_rfl
  unfold u p at hu
  rw [show (12:ℝ) = 6+6 by norm_num,add_div]
  linarith [show (0:ℝ) ≤ 6 / √(d:ℝ) by positivity]

end Cube
