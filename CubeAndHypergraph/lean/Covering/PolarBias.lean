import Covering.AllFlats

/-! Signed moments for a multiset. Positions of the multiset have an
arbitrary index type. This avoids any distinctness assumption after projection. -/
open Finset
noncomputable section
namespace Polar
variable {X : Type} {d : ℕ}

def part (U : Finset X) (f : X → V d) (u : V d) :=
  U.filter (fun i => q u = B (f i) u)

def g (U : Finset X) (f : X → V d) (u : V d) : ℤ :=
  ∑ i ∈ U, D (f i) u

lemma g_eq (U : Finset X) (f : X → V d) (u : V d) :
    g U f u = 2*((part U f u).card:ℤ)-U.card := by
  have hh : (U.card:ℤ) = ∑ _ ∈ U, (1:ℤ) := by simp
  rw [g,part,card_filter,Nat.cast_sum,mul_sum,hh,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases casesF (q u) with e|e <;> rcases casesF (B (f i) u) with h|h <;>
    simp [D,sgn,e,h,double]

lemma g_le (U : Finset X) (f : X → V d) (u : V d) : g U f u ≤ U.card := by
  have h : (part U f u).card ≤ U.card := card_filter_le ..
  rw [g_eq]; omega

lemma g_zero (U : Finset X) (f : X → V d) : g U f 0 = U.card := by
  simp [g,D,sgn,B]

lemma g_total (U : Finset X) (f : X → V d) (hs : ∀ i ∈ U, f i ∈ points d) :
    ∑ u, g U f u = (U.card:ℤ)*2^d := by
  unfold g
  rw [sum_comm]
  simp [sum_congr (s₁ := U) rfl (fun i hi => sum_D (hs i hi))]

lemma g_square (U : Finset X) (f : X → V d) :
    (U.card:ℤ)*2^d*2^d ≤ ∑ u, g U f u ^ 2 := by
  classical
  have hh : (∑ u, g U f u ^ 2) =
      ∑ i ∈ U, ∑ j ∈ U, if f i = f j then (Fintype.card (V d):ℤ) else 0 := by
    simp only [g,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp only [orthogonal,eq_comm (a := f j)]
  have hle (i : X) (hi : i ∈ U) : (Fintype.card (V d):ℤ) ≤
      ∑ j ∈ U, if f i = f j then (Fintype.card (V d):ℤ) else 0 := by
    simpa only [if_true] using single_le_sum (f := fun j =>
      if f i = f j then (Fintype.card (V d):ℤ) else 0) (fun _ _ => by split <;> simp) hi
  rw [hh]
  refine le_trans (le_of_eq ?_) (sum_le_sum hle)
  rw [sum_const,nsmul_eq_mul,size_V]
  push_cast; ring

lemma sum_D_any (x : V d) : ∑ u, D x u = sgn (q x) * (2:ℤ)^d := by
  have p : Function.Involutive (fun u : V d => x+u) :=
    fun u => by change x+(x+u) = u; rw [← add_assoc,twice,zero_add]
  rw [← sum_sgn,mul_sum]
  refine Fintype.sum_bijective _ p.bijective _ _ (fun u => ?_)
  rw [← sgn_add,q_add,← add_assoc,← add_assoc,double,zero_add,D]

lemma B_sum (U : Finset X) (f : X → V d) (u : V d) :
    B (∑ i ∈ U, f i) u = ∑ i ∈ U, B (f i) u := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [B]
  | @insert i U hi ih => rw [sum_insert hi,sum_insert hi,B_add,ih]

lemma parity (U : Finset X) (f : X → V d) (u : V d) (hh : U.card = 2*(U.card/2)+1) :
    ((part U f u).card:F) = 1+q u+B (∑ i ∈ U, f i) u := by
  have hm : (U.card:F) = 1 := by
    have he := congrArg (fun n : ℕ => (n:F)) hh
    simp only [Nat.cast_add,Nat.cast_one,two_mul,double,zero_add] at he
    exact he
  rw [part,card_filter,Nat.cast_sum,B_sum]
  have he : (∑ _ ∈ U, (1+q u)) = 1+q u := by rw [sum_const,nsmul_eq_mul,hm,one_mul]
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rcases casesF (q u) with a|a <;> rcases casesF (B (f i) u) with b|b <;>
    simp [a,b,double]

lemma sign_sq (x : F) : sgn x * sgn x = 1 := by unfold sgn; split <;> simp

/-- A positive transform has an integral lower envelope of mean at least 2−1/N. -/
theorem floor_sum (U : Finset X) (f : X → V d) (hp : ∀ u, 0 < g U f u) :
    ∃ L : V d → ℤ, (∀ u, L u ≤ 3 ∧ L u ≤ g U f u) ∧
      2*(2:ℤ)^d*2^d-2^d ≤ ∑ u, L u := by
  by_cases hh : U.card = 2*(U.card/2)+1
  · let c := sgn ((U.card:F)+((U.card/2+1:ℕ):F))
    let x := ∑ i ∈ U, f i
    have hc : c = 1 ∨ c = -1 := by unfold c sgn; split <;> simp
    refine ⟨fun u => 2-c*D x u, fun u => ?_,?_⟩
    · have hb : 2-c*D x u ≤ 3 := by
        unfold D sgn
        rcases hc with h|h <;> split <;> linarith
      refine ⟨hb,?_⟩
      change 2-c*D x u ≤ g U f u
      by_cases h1 : g U f u = 1
      · have he : (part U f u).card = U.card/2+1 := by rw [g_eq] at h1; omega
        have hq := parity U f u hh
        rw [he] at hq
        have hm : (U.card:F) = 1 := by
          have h := congrArg (fun n : ℕ => (n:F)) hh
          simp only [Nat.cast_add,Nat.cast_one,two_mul,double,zero_add] at h
          exact h
        have ce : c = D x u := by
          unfold c D x
          rw [hm,hq,← add_assoc,← add_assoc,double,zero_add]
        rw [ce,D,sign_sq,h1]; decide
      have hh' := hp u
      rw [g_eq] at h1 hh' ⊢
      omega
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_D_any,size_V]
    push_cast
    have hc' : sgn (q x) = 1 ∨ sgn (q x) = -1 := by unfold sgn; split <;> simp
    rcases hc with h|h <;> rcases hc' with h'|h' <;> rw [h,h'] <;> linarith [show 0 < (2:ℤ)^d by positivity]
  refine ⟨fun _ => 2,fun u => ⟨show (2:ℤ) ≤ 3 by decide,?_⟩,?_⟩
  · change 2 ≤ g U f u
    have := hp u
    rw [g_eq] at this ⊢
    omega
  rw [sum_const,card_univ,nsmul_eq_mul,size_V]
  push_cast
  linarith [show 0 < (2:ℤ)^d by positivity]

theorem positive (U : Finset X) (f : X → V d) (hs : ∀ i ∈ U, f i ∈ points d)
    (hp : ∀ u, 0 < g U f u) : 3*2^d ≤ U.card + 4 := by
  obtain ⟨L,hL,hl⟩ := floor_sum U f hp
  have step (u : V d) : g U f u ^ 2 ≤ (U.card+3:ℤ)*g U f u - U.card*L u := by
    have he := g_le U f u
    have hh := (hL u).2
    have h1 := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hh)
    have h2 := mul_le_mul_of_nonneg_right (hL u).1 (hp u).le
    linarith
  have h := (g_square U f).trans (sum_le_sum fun u _ => step u)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,g_total U f hs] at h
  have ha := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg U.card)
  have hq := hp 0
  rw [g_zero] at hq
  have he : 3*(2:ℤ)^d ≤ U.card+4 := by
    apply le_of_mul_le_mul_left _ (mul_pos hq (show 0 < (2:ℤ)^d by positivity))
    linarith
  exact_mod_cast he

end Polar
