/- The transfer of §3.3 of the private audit, with a variable error allowance. -/
import Msverify.K3.Independent.Shift
import Msverify.K3.Independent.FiniteRatio

namespace Msverify.K3.Bridge

open Finset Game Game.Ratio

/-- The coefficient of the discrepancy in source supply is zero.
    a, b and c indicate the three destinations in an arbitrary cut.
    The same estimate holds in either orientation. -/
theorem cut {t q p : ℝ} (ht : 0 < t)
    (mismatch : 2 * |q*t - p| < 2+t)
    (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    |((a:ℝ) + b - 2*c) * ((q*t-p)/(2+t))| < 1 := by
  have small : |(q*t-p)/(2+t)| < 1/2 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2+t by linarith),
        div_lt_iff₀ (by linarith : (0:ℝ) < 2+t)]
    linarith
  have coeff : |(a:ℝ) + b - 2*c| ≤ 2 := by
    have ha' : (a:ℝ) ≤ 1 := by exact_mod_cast ha
    have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
    have hc' : (c:ℝ) ≤ 1 := by exact_mod_cast hc
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a,
      Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right coeff (abs_nonneg _))
    (by linarith)

/-- Q = q h and P = p h. The hypotheses lo and hi are the scaled
    inequalities from integer routing and floor/ceiling rounding. -/
theorem arc {t x Q P ε : ℝ} (he : 0 < ε) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 2 + t) (total : 2*Q + P = 2 + t)
    (below : -ε ≤ Q - 1) (above : Q - 1 ≤ ε/2)
    (m j : ℕ) (hm : m ≤ 2) (hj : j ≤ 1)
    (lo : Q*m + P*j - Q < x) (hi : x < Q*m + P*j + Q) :
    |(m : ℝ) + t*j - x| < 1 + ε := by
  interval_cases m <;> interval_cases j <;> norm_num at lo hi ⊢ <;>
    rw [abs_lt] <;> constructor <;> linarith

variable {q p : ℕ} {t ε : ℝ}

/-- The inverse scale converting total mass 2+t into 2q+p. -/
noncomputable def factor (q p : ℕ) (t : ℝ) : ℝ := (2*(q:ℝ)+p)/(2+t)

theorem close (ht : 0 < t) (mismatch : 2 * |(q:ℝ)*t - p| < 2+t) :
    Shift.Close ![factor q p t,factor q p t,t*factor q p t] (vector q p) := by
  intro T
  let i (j : Fin 3) : ℕ := if j ∈ T then 1 else 0
  have hi j : i j ≤ 1 := by unfold i; split <;> decide
  have H := cut ht mismatch (i 0) (i 1) (i 2) (hi 0) (hi 1) (hi 2)
  let w := ![factor q p t,factor q p t,t*factor q p t]
  have eq : ∑ j ∈ T, (w j - (vector q p j : ℝ)) =
      - (((i 0:ℝ) + i 1 - 2*i 2) * (((q:ℝ)*t-p)/(2+t))) := by
    calc
      _ = ∑ j, (i j : ℝ) * (w j - (vector q p j : ℝ)) := by
        simp [i,ite_mul,sum_ite_mem]
      _ = _ := by
        simp [Fin.sum_univ_three,w,vector,factor]
        field_simp
        ring
  rw [eq,abs_neg]
  exact H

theorem scale {h : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hh : h = (factor q p t)⁻¹) :
    0 < h ∧ 2*(h*q) + h*p = 2+t ∧
    h*q - 1 = ((q:ℝ)*t-p)/(2*q+p) := by
  rw [hh,factor,inv_div]
  refine ⟨by positivity,?_,?_⟩ <;> field_simp
  ring

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {I : K3Instance u v}

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem users {s : V} {d : Fin 3 → V} (r : Routing u v s d) (a : A) :
    ∃ m j : ℕ, m ≤ 2 ∧ j ≤ 1 ∧
      (∀ α β : ℝ, routingLoad u v ![α,α,β] r a = α*m + β*j) := by
  rcases (r 0).flow_eq_zero_or_one a with h0|h0 <;>
    rcases (r 1).flow_eq_zero_or_one a with h1|h1 <;>
    rcases (r 2).flow_eq_zero_or_one a with h2|h2 <;>
    refine ⟨((r 0).flow a).toNat + ((r 1).flow a).toNat, ((r 2).flow a).toNat,
      ?_, ?_, ?_⟩ <;>
    simp [routingLoad,Fin.sum_univ_three,h0,h1,h2] <;>
    intros <;> ring

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem restore_arc {s : V} {d : Fin 3 → V}
    (r : Routing u v s d) (a : A) {x h : ℝ}
    (ht' : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 2+t) (hh : 0 < h)
    (total : 2*(h*q) + h*p = 2+t)
    (he : 0 < ε) (below : -ε ≤ h*q - 1) (above : h*q - 1 ≤ ε/2)
    (fit : |routingLoad u v (fun i => (vector q p i : ℝ)) r a - h⁻¹*x| < (q:ℝ)) :
    |routingLoad u v ![1,1,t] r a - x| < 1 + ε := by
  obtain ⟨m,j,hm,hj,eq⟩ := users r a
  have cast : (fun i => (vector q p i : ℝ)) = ![(q:ℝ),q,p] := by
    funext i
    fin_cases i <;> rfl
  rw [cast,eq,abs_lt] at fit
  rw [eq,one_mul]
  apply arc he ht' hx hx' total below above m j hm hj
  all_goals
    have h1 := mul_lt_mul_of_pos_left fit.1 hh
    have h2 := mul_lt_mul_of_pos_left fit.2 hh
    rw [mul_sub,mul_inv_cancel_left₀ hh.ne'] at h1 h2
    linarith


/-- The balance perturbation and the arc correction need only one successful
integer ratio, independently of the size of the input graph. -/
theorem tied (X : K3FractionalFlow u v I) (hq : 0 < q)
    (good : Strict (vector q p) q)
    (ht : 0 < t) (ht' : t ≤ 1)
    (mismatch : 2 * |(q:ℝ)*t - p| < 2+t) (he : 0 < ε)
    (below : -ε ≤ ((q:ℝ)*t-p)/(2*q+p)) (above : ((q:ℝ)*t-p)/(2*q+p) ≤ ε/2) :
    ∃ r : Routing u v I.source I.terminal, (∀ i, Omit.Supported X.aggregate (r i)) ∧
      ∀ a, |routingLoad u v ![1,1,t] r a - ∑ i, ![(1:ℝ),1,t] i * X.normalized i a| <
        1 + ε := by
  let c := factor q p t
  have hc : 0 < c := by unfold c factor; positivity
  let w := ![c,c,t*c]
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,hc.le,mul_nonneg ht.le hc.le]
  have f := change X w hw
  obtain ⟨r,hs,fit⟩ := Shift.nearby good I.dag I.terminal_ne_source f (close ht mismatch)
  refine ⟨r,fun i a ha => ?_,fun a => ?_⟩
  · have hpos := hs i a ha
    by_contra! hz
    apply hpos.not_ge
    refine le_of_eq (sum_eq_zero fun j _ => ?_)
    have zero : X.commodity j a = 0 :=
      le_antisymm ((single_le_sum (f := fun k => X.commodity k a)
        (fun k _ => X.nonneg k a) (mem_univ j)).trans hz) (X.nonneg j a)
    rw [K3FractionalFlow.normalized,zero,zero_div,mul_zero]
  obtain ⟨hh,htot,herr⟩ := scale (p := p) ht hq (h := c⁻¹) rfl
  have h0 := X.windows.normalized_bounds 0 a
  have h1 := X.windows.normalized_bounds 1 a
  have h2 := X.windows.normalized_bounds 2 a
  refine restore_arc r a ht' ?_ ?_ hh htot he (herr.symm ▸ below) (herr.symm ▸ above) ?_
  · simp [Fin.sum_univ_three]
    exact add_nonneg (add_nonneg h0.1 h1.1) (mul_nonneg ht.le h2.1)
  · simp [Fin.sum_univ_three]
    linarith [h0.2,h1.2,mul_le_mul_of_nonneg_left h2.2 ht.le]
  rw [inv_inv]
  have eq : c * (∑ i, ![(1:ℝ),1,t] i * X.normalized i a) =
      ∑ i, w i * X.normalized i a := by
    simp [w,Fin.sum_univ_three]
    ring
  rw [eq]
  exact fit a

theorem restore_tied (X : K3FractionalFlow u v I) (r : Routing u v I.source I.terminal)
    (a : A) (ht : t = I.d3/I.d2)
    (fit : |routingLoad u v ![1,1,t] r a - ∑ i, ![(1:ℝ),1,t] i * X.normalized i a| <
        1 + ε) :
    |routingLoad u v I.demand r a - X.aggregate a| < I.d1 + ε*I.d2 := by
  let w := ![I.d2,I.d2,I.d3]
  have eq (i : Fin 3) : w i = I.d2 * ![(1:ℝ),1,t] i := by
    fin_cases i <;> simp [w,ht,mul_div_cancel₀ _ I.d2_pos.ne']
  have e : routingLoad u v w r a - ∑ i, w i * X.normalized i a =
      I.d2 * (routingLoad u v ![1,1,t] r a - ∑ i, ![(1:ℝ),1,t] i * X.normalized i a) := by
    simp only [routingLoad,eq,mul_sub,mul_sum,mul_assoc]
  refine (restore X r a w rfl rfl).trans_lt ?_
  rw [e,abs_mul,abs_of_pos I.d2_pos,show w 2 = I.d3 from rfl,sub_self,abs_zero]
  linarith [mul_lt_mul_of_pos_left fit I.d2_pos]

open C1

/-- Transfer to arbitrary real demands with the loss proportional only to
the middle demand. A successful test can be chosen after inspecting the ratio. -/
theorem transfer {s : V} {l : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : Acyclic u v) (hi : Function.Injective l) (hn : ∀ i, l i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s l d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ))
    (ht : t = d (σ 2) / d (σ 1)) (hq : 0 < q) (good : Strict (vector q p) q)
    (mismatch : 2 * |(q:ℝ)*t - p| < 2+t) (he : 0 < ε)
    (below : -ε ≤ ((q:ℝ)*t-p)/(2*q+p)) (above : ((q:ℝ)*t-p)/(2*q+p) ≤ ε/2) :
    ∃ r : Routing u v s l, (∀ a, |routingLoad u v d r a - x a| <
      largest d + ε*d (σ 1)) ∧ ∀ a, x a = 0 → ∀ i, (r i).flow a = 0 := by
  let K : K3Instance u v :=
    ⟨s,l ∘ σ,d ∘ σ,(ranked_iff_acyclic u v).mpr ac,fun i => hn (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have hf := (equationOne_iff hi hn).mp hx
  have flow : FractionalMultiflow u v s (l ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨X,hX⟩ := (K.fractional_iff_exists_aggregate u v x).mp flow
  have hpos : 0 < t := ht.symm ▸ div_pos K.d3_pos K.d2_pos
  have hu : t ≤ 1 := by rw [ht]; exact (div_le_one K.d2_pos).mpr K.d3_le_d2
  obtain ⟨r,hr,he'⟩ := tied X hq good hpos hu mismatch he below above
  obtain ⟨z,hz⟩ := unpermute (d := d) σ r
  refine ⟨z,fun a => ?_,fun a ha i => ?_⟩
  · rw [hz,sorted_maximum hs,← hX]
    exact restore_tied X r a ht (he' a)
  have zero : routingLoad u v d z a = 0 := by
    rw [hz]
    apply sum_eq_zero
    intro j _
    rcases (r j).flow_eq_zero_or_one a with hj|hj
    · rw [hj,Int.cast_zero,mul_zero]
    have hpos' := hr j a hj
    rw [hX,ha] at hpos'
    exact (lt_irrefl _ hpos').elim
  rcases (z i).flow_eq_zero_or_one a with h|h
  · exact h
  have pos : 0 < routingLoad u v d z a := by
    unfold routingLoad
    exact sum_pos' (fun j _ => mul_nonneg (hd j).le (by exact_mod_cast (z j).flow_nonneg a))
      ⟨i,mem_univ _,by simpa [h] using hd i⟩
  exact (pos.ne' zero).elim

end Msverify.K3.Bridge
