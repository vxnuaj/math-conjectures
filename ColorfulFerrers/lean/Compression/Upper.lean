import Repair
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression
open Dist

theorem support_card {A : Type} [Fintype A] (q : Dist A) (M : ℕ)
    (h : ∀ a, 0 < q.p a → 1 ≤ (M:ℝ) * q.p a) :
    (univ.filter fun a => 0 < q.p a).card ≤ M := by
  let s := univ.filter fun a => 0 < q.p a
  have u : ∑ a ∈ s, q.p a ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun a _ _ => q.nn a)).trans_eq q.total
  have l : ∑ _a ∈ s, (1:ℝ) ≤ ∑ a ∈ s, (M:ℝ)*q.p a :=
    sum_le_sum fun a ha => h a (mem_filter.mp ha).2
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at l
  exact_mod_cast l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) u)

theorem size_cost {d M : ℕ} (hd : 2 ≤ d) (hm : 0 < M) :
    let t := 1 / (M:ℝ)^(1 / ((d:ℝ)-1))
    0 < t ∧ ((d-2:ℕ)+1:ℝ)*(3*t) + (6/(M:ℝ))/t^(d-2) = (3*(d:ℝ)+3)*t := by
  intro t
  have ht : 0 < t := by unfold t;positivity
  have a : (1:ℝ) < d := by exact_mod_cast hd
  have b : (M:ℝ) * (t^(d-2) * t) = 1 := by
    rw [← pow_succ,show d-2+1=d-1 by omega]
    unfold t
    rw [div_pow,one_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ M),
      Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one,one_div,
      one_div,inv_mul_cancel₀ (sub_pos.mpr a).ne',Real.rpow_one]
    field_simp
  have g : (6/(M:ℝ))/t^(d-2) = 6*t := by
    field_simp
    linarith
  rw [Nat.cast_sub hd,Nat.cast_ofNat,g]
  exact ⟨ht,by ring⟩

variable {I : Type} [DecidableEq I] {V : I → Type}

/-- A single shared set of labels suffices for all output functions on this axis. -/
def uses (i : I) (A : Finset (V i)) (F : V i → (V i → Prop) → Prop) : Prop :=
  (∀ a, Monotone (F a)) ∧ ∀ a (u v : V i → Prop), (∀ b ∈ A, u b ↔ v b) → (F a u ↔ F a v)

variable [Fintype I] [∀ i, Fintype (V i)]

theorem compress (w : ∀ i, Dist (V i)) (hd : 2 ≤ Fintype.card I)
    (P : Rel V) (hp : Ample univ P) (i : I) (M : ℕ) (hm : 0 < M) :
    ∃ (A : Finset (V i)) (F : V i → (V i → Prop) → Prop), A.card ≤ M ∧ uses i A F ∧
      Ample univ (extend i F P) ∧ distEdit w P (extend i F P) ≤
        (3*(Fintype.card I:ℝ)+3) * (1 / (M:ℝ)^(1 / ((Fintype.card I:ℝ)-1))) := by
  have ex : 0 < (univ.erase i).card := by rw [card_erase_of_mem (mem_univ i),card_univ];omega
  obtain ⟨j,hj⟩ := card_pos.mp ex
  let t := 1 / (M:ℝ)^(1 / ((Fintype.card I:ℝ)-1))
  have ht : 0 < t := (size_cost hd hm).1
  have none_bad (x y : Point V) : ¬failed univ P x y :=
    not_not.mpr (ample_reindex (W := Bits I) (fun k b => if b then y k else x k) hp)
  have hr (v : ∀ i, Dist (V i)) : risk v P = 0 := by
    simp only [risk,Dist.mass,none_bad,if_false,Dist.const]
  have b (q : Dist (V i)) (h : ∀ a, 0 < q.p a → 1 ≤ (M:ℝ)*q.p a) (k : I) :
      incoherent w (profile i q P) k ≤ t^2 :=
    (cross_risk w P i q M h k).trans (by rw [hr,mul_zero];exact sq_nonneg _)
  obtain ⟨q,hq,_,u⟩ := choose_heavy w w P P i j rfl M hm t ht (fun q h _ => b q h j)
  let F := forecast w univ 1 i j q P t
  have mo := forecast_mono w univ 1 i j q P t
  refine ⟨_,F,support_card q M hq,⟨mo,?_⟩,extend_ample i F mo hp,?_⟩
  · intro a f g h
    exact forecast_support w univ 1 i j q P t a f g fun c hc => h c (mem_filter.mpr ⟨mem_univ _,hc⟩)
  rw [← (size_cost hd hm).2]
  have fix (x : Point V) (E : Rel V) :
      (tensor w).mass (fun y => E (redrawOn univ x y)) ≤ (1:ℝ) * (tensor w).mass E := by
    have e (y : Point V) : redrawOn univ x y = y := by funext k;simp [redrawOn]
    simp only [e,one_mul,le_refl]
  have e := forecast_error w univ 1 one_pos fix i j (mem_univ _) (mem_univ _)
    (mem_erase.mp hj).1 q P ht (b q hq)
  rw [card_univ,div_one] at e
  exact e.trans (add_le_add le_rfl (div_le_div_of_nonneg_right u (pow_pos ht _).le))
end Ferrers.Stab.Compression
