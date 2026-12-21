import Covering.Conjugate
import Covering.FlatCount

/-! Fourier inversion forces equality sets to be affine. -/
open Finset
noncomputable section
namespace Polar
variable {d : ℕ}

def sgn (x : F) : ℤ := if x = 0 then 1 else -1
def D (x u : V d) : ℤ := sgn (q u + B x u)
def bias (S : Finset (V d)) (u : V d) := ∑ x ∈ S, D x u

lemma sgn_add (a b : F) : sgn (a+b) = sgn a * sgn b := by
  rcases casesF a with rfl|rfl <;> rcases casesF b with rfl|rfl <;> simp [double,sgn]

lemma size_V (d) : Fintype.card (V d) = 2^d*2^d := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,mul_pow]

lemma sum_sgn (d) : ∑ u : V d, sgn (q u) = (2:ℤ)^d := by
  have h1 : (∑ u : V d, sgn (q u)) = 2*((points d).card:ℤ)-Fintype.card (V d) := by
    have he : (Fintype.card (V d):ℤ) = ∑ _ : V d, (1:ℤ) := by simp
    rw [points,card_filter,Nat.cast_sum,mul_sum,he,← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by by_cases h : q u = 0 <;> simp [sgn,h]
  rw [h1,size_V]
  have he : 2*((points d).card:ℤ) = 2^d*(2^d+1) := by exact_mod_cast size d
  push_cast; rw [he]; ring

lemma sum_D {x : V d} (hx : x ∈ points d) : ∑ u, D x u = (2:ℤ)^d := by
  have p : Function.Involutive (fun u : V d => x+u) :=
    fun u => by change x+(x+u) = u; rw [← add_assoc,twice,zero_add]
  apply Eq.trans _ (sum_sgn d)
  exact Fintype.sum_bijective _ p.bijective _ _
    (fun u => by rw [D,q_add,point.mp hx,zero_add])

lemma sgn_sum_zero {x : V d} (hx : x ≠ 0) : ∑ u, sgn (B x u) = 0 := by
  obtain ⟨h,he⟩ := dual hx
  have p : Function.Involutive (fun u : V d => u+h) := fun u => undo ..
  have hh : ∑ u, sgn (B x u) = ∑ u, -sgn (B x u) := by
    refine Fintype.sum_bijective _ p.bijective _ _ (fun u => ?_)
    simp [B_right,he,sgn_add,show sgn 1 = -1 by simp [sgn]]
  rw [sum_neg_distrib] at hh
  omega

lemma orthogonal (x z : V d) :
    ∑ u, D x u * D z u = if x = z then (Fintype.card (V d):ℤ) else 0 := by
  have h : (∑ u, D x u*D z u) = ∑ u, sgn (B (x+z) u) := by
    refine sum_congr rfl fun u _ => ?_
    rw [D,D,← sgn_add,add_add_add_comm,double,zero_add,B_add]
  rw [h]
  by_cases e : x = z
  · rw [if_pos e,e,twice]
    simp [B,sgn]
  rw [if_neg e]
  apply sgn_sum_zero
  intro he
  apply e
  exact add_right_cancel (he.trans (twice z).symm)

lemma invert (S : Finset (V d)) (z : V d) :
    ∑ u, bias S u * D z u = if z ∈ S then (Fintype.card (V d):ℤ) else 0 := by
  simp only [bias,sum_mul]
  rw [sum_comm]
  simp [orthogonal]

lemma bias_total {S : Finset (V d)} (hs : S ⊆ points d) :
    ∑ u, bias S u = (S.card:ℤ)*2^d := by
  unfold bias
  rw [sum_comm]
  simp [sum_congr (s₁ := S) rfl (fun x hx => sum_D (hs hx))]

lemma bias_cut (S : Finset (V d)) (u : V d) :
    bias S u = 2*((compatible S u).card:ℤ)-S.card := by
  have hh : (S.card:ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
  rw [bias,compatible,card_filter,Nat.cast_sum,mul_sum,hh,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rcases casesF (q u) with e|e <;> rcases casesF (B x u) with f|f <;>
    simp [D,sgn,e,f,double]

lemma bias_nn {S : Finset (V (d+1))} (hs : Cover S 1) (hc : S.card = 2^(d+1))
    (u : V (d+1)) : 0 ≤ bias S u := by
  have hh := cut_min hs u
  rw [bias_cut,hc,pow_succ]
  omega

lemma sign_positive {S : Finset (V d)} (hs : S ⊆ points d) (hc : S.card = 2^d)
    (hn : ∀ u, 0 ≤ bias S u) {x : V d} (hx : x ∈ S) {u : V d} (hu : bias S u ≠ 0) :
    q u = B x u := by
  have h : (∑ v, bias S v * D x v) = ∑ v, bias S v := by
    rw [invert,if_pos hx,bias_total hs,hc,size_V]
    push_cast; rfl
  by_contra he
  apply h.not_lt
  have hneg : D x u = -1 := by
    have hh : q u + B x u ≠ 0 := fun ht => he (add_right_cancel (ht.trans (double _).symm))
    simp [D,sgn,hh]
  refine sum_lt_sum (fun v _ => ?_) ⟨u,mem_univ _,?_⟩
  · have := hn v
    unfold D sgn
    split <;> linarith
  rw [hneg]
  have := hn u
  omega

theorem rigidity {S : Finset (V d)} (hs : Cover S 1) (hc : S.card = 2^d) : Flat S := by
  have hn : ∀ u, 0 ≤ bias S u := by
    cases d with
    | zero =>
      intro u
      have hu : u = 0 := Subsingleton.elim _ _
      simp [bias,D,sgn,hu,B]
    | succ d => exact bias_nn hs hc
  refine ⟨hc,hs.1,?_⟩
  intro x hx y hy z hz
  have ha : ∑ u, bias S u * D (x+y+z) u = ∑ u, bias S u := by
    refine sum_congr rfl (fun u _ => ?_)
    by_cases hu : bias S u = 0
    · simp [hu]
    have eq {v w} (hv : v ∈ S) (hw : bias S w ≠ 0) := sign_positive hs.1 hc hn hv hw
    rw [D,B_add,B_add,← eq hx hu,← eq hy hu,← eq hz hu,double,zero_add,double]
    simp [sgn]
  by_contra hno
  rw [invert,if_neg hno,bias_total hs.1,hc] at ha
  exact (ne_of_gt (by positivity)) ha.symm

end Polar
