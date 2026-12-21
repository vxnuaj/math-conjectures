/- Avoiding direct entries to a heavy terminal when the reduced total is
at least twice the largest demand.  See Gate.md. -/
import Msverify.K3.Independent.RankThree
import Msverify.K3.Independent.LightPrice

namespace Msverify.K3.Price

open Finset

namespace Gate

abbrev Arc (A : Type) := A ⊕ Fin 3
abbrev Vertex (V : Type) := V ⊕ Bool

variable {V A : Type}

def dest (t : Fin 3 → V) : Fin 3 → Vertex V :=
  ![.inl (t 0), .inr true, .inr false]

def tail (u : A → V) (t : Fin 3 → V) : Arc A → Vertex V
  | .inl e => .inl (u e)
  | .inr i => ![.inl (t 2), .inr false, .inl (t 1)] i

def head (v : A → V) : Arc A → Vertex V
  | .inl e => .inl (v e)
  | .inr i => ![.inr false, .inr true, .inr true] i

noncomputable def ref (x : A → ℝ) (D α β : ℝ) : Arc A → ℝ
  | .inl e => x e
  | .inr i => ![β, D-α, α] i

private theorem ranked [Fintype V] {u v : A → V} (t : Fin 3 → V)
    (dag : IsRankedDAG u v) : IsRankedDAG (tail u t) (head v) := by
  obtain ⟨r,hr⟩ := dag
  let k := univ.sup r + 1
  have hk (z : V) : r z < k := Nat.lt_succ_of_le (le_sup (s := univ) (f := r) (mem_univ z))
  refine ⟨Sum.elim r (fun j => if j then k+1 else k),?_⟩
  rintro (a|i)
  · exact hr a
  · have h₁ := hk (t 1)
    have h₂ := hk (t 2)
    fin_cases i <;> simp [tail,head] <;> omega

section Div

variable [Fintype A] [DecidableEq V] (u v : A → V) (t : Fin 3 → V)
  {M : Type} [AddCommGroup M] (y : Arc A → M)

private theorem div_old (w : V) :
    div (tail u t) (head v) y (.inl w) =
    div u v (fun e => y (.inl e)) w +
      (if w = t 2 then y (.inr 0) else 0) + (if w = t 1 then y (.inr 2) else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_three,tail,head,
    @eq_comm V (t 2) w,@eq_comm V (t 1) w]
  abel

private theorem div_light :
    div (tail u t) (head v) y (.inr false) = y (.inr 1) - y (.inr 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_three,tail,head]

private theorem div_heavy :
    div (tail u t) (head v) y (.inr true) = -(y (.inr 1) + y (.inr 2)) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_three,tail,head]

end Div

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b α β : ℝ}

omit [Fintype V] [DecidableEq A] in
private theorem balance (ha : 0 < α) (hb : 0 < β) (hle : α ≤ D)
    (hx : FractionalMultiflow u v s t ![D,α,β] x) :
    FractionalMultiflow (tail u t) (head v) (.inl s) (dest t)
      (Amplify.weights D (α+β-D)) (ref x D α β) := by
  constructor
  · rintro (e|i)
    · exact hx.1 e
    · fin_cases i <;> simp [ref] <;> linarith
  rintro (z|j)
  · rw [div_old]
    change div u v x z + _ + _ = _
    rw [hx.2]
    simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,Amplify.weights,dest,ref]
    split_ifs <;> ring
  · cases j
    · rw [div_light]
      simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,Amplify.weights,dest,ref]
      ring
    · rw [div_heavy]
      simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,Amplify.weights,dest,ref]

/- Restrict an augmented routing to the original arcs. The sole entry into
the light terminal has mass strictly below b, so it cannot carry both a
heavy and the light path. -/
private theorem project
    (dag : IsRankedDAG u v) (nt : ∀ i, t i ≠ s) (hb : 0 < b) (hd : b ≤ D)
    (lt : β < b)
    (R : Routing (tail u t) (head v) (.inl s) (dest t))
    (fit : ∀ e, Amplify.Fits false true D (ref x D α β e)
      (routingLoad (tail u t) (head v) (Amplify.weights D b) R e)) :
    ∃ p : Routing u v s t, ∀ e, Amplify.Fits false true D (x e)
      (routingLoad u v (Amplify.weights D b) p e) := by
  have light (i : Fin 3) := DirectedPath.div_flow _ _ (R i) (.inr false)
  have heavy (i : Fin 3) := DirectedPath.div_flow _ _ (R i) (.inr true)
  have aux (i : Fin 3) :
      (R i).flow (.inr 1) - (R i).flow (.inr 0) = -(if i = 2 then 1 else 0) ∧
      (R i).flow (.inr 1) + (R i).flow (.inr 2) = (if i = 1 then 1 else 0) := by
    have hl := light i
    have hh := heavy i
    rw [div_light] at hl
    rw [div_heavy] at hh
    fin_cases i <;> simp +decide [dest,endpointBalance] at hl hh ⊢ <;> omega
  have forced : (R 2).flow (.inr 0) = 1 := by
    have hl := (aux 2).1
    have hn := (R 2).flow_nonneg (.inr 1)
    have he := (R 2).flow_eq_zero_or_one (.inr 0)
    omega
  have avoid : (R 1).flow (.inr 0) = 0 := by
    have hu := (abs_le.mp (fit (.inr 0)).1).2
    simp [routingLoad,Fin.sum_univ_three,Amplify.weights,ref,forced] at hu
    have hn : (0 : ℝ) ≤ (R 0).flow (.inr 0) := by exact_mod_cast (R 0).flow_nonneg (.inr 0)
    rcases (R 1).flow_eq_zero_or_one (.inr 0) with h|h
    · exact h
    rw [h,Int.cast_one] at hu
    linarith [mul_nonneg (hb.trans_le hd).le hn]
  have entrances (i : Fin 3) :
      (R i).flow (.inr 0) = (if i = 2 then 1 else 0) ∧
      (R i).flow (.inr 2) = (if i = 1 then 1 else 0) := by
    obtain ⟨hl,hh⟩ := aux i
    have hn₁ := (R i).flow_nonneg (.inr 1)
    have hn₂ := (R i).flow_nonneg (.inr 2)
    fin_cases i <;> simp +decide at hl hh hn₁ hn₂ ⊢ <;> omega
  have unit (i : Fin 3) (z : V) :
      div u v (fun e => (R i).flow (.inl e)) z = endpointBalance s (t i) 1 z := by
    have h := DirectedPath.div_flow _ _ (R i) (.inl z)
    rw [div_old,(entrances i).1,(entrances i).2] at h
    fin_cases i <;> simp +decide [dest,endpointBalance] at h ⊢ <;> first | exact h | exact eq_sub_of_add_eq h
  choose p hp using fun i => exists_directedPath_eq_integerUnitFlow u v (nt i) dag
    (fun e => (R i).flow (.inl e)) (fun e => (R i).flow_nonneg _) (unit i)
  refine ⟨p,fun e => ?_⟩
  simpa only [routingLoad,← hp,ref] using fit (.inl e)

private theorem inner (dag : IsRankedDAG u v) (nt : ∀ i, t i ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (ha : 0 < α) (hp : 0 < β) (le : α ≤ D)
    (lt : β < b) (high : D < α+β) (hx : FractionalMultiflow u v s t ![D,α,β] x) :
    ∃ p : Routing u v s t, ∀ e, Amplify.Fits false true D (x e)
      (routingLoad u v (Amplify.weights D b) p e) := by
  have dinj : Function.Injective (dest t) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dest]
  have dsep (i : Fin 3) : dest t i ≠ .inl s := by
    fin_cases i <;> simp [dest,nt]
  have rule : Amplify.Claim false true D b (α+β-D) :=
    Amplify.downward (hb.trans_le hd) (sub_pos.mpr high) (by linarith)
      (LightPrice.supported LastEvent.three hb hd)
  obtain ⟨R,hR⟩ := rule _ _ _ _ _ _ _ (ranked t dag) dinj dsep (balance ha hp le hx)
  exact project dag nt hb hd lt R hR

end Gate

/-- Weak supported rounding at fixed output weights D,D,b. The input
has only w at the second terminal. The perturbation handles w+b=D. -/
theorem gate {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b w : ℝ}
    (dag : IsRankedDAG u v) (nt : ∀ i, t i ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (hw : 0 < w) (le : w ≤ D) (high : D ≤ w+b)
    (hx : FractionalMultiflow u v s t ![D,w,b] x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧
      ∀ e, |routingLoad u v ![D,D,b] p e - x e| ≤ D := by
  have hD := hb.trans_le hd
  have pos (i : Fin 3) : 0 ≤ (![D,w,b] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp <;> positivity
  obtain ⟨g,hg,he⟩ := hx.exists_pathDecomposition u v dag nt pos
  have base i := (hg i).realSTFlow u v
  let α (ε : ℝ) := (1-ε)*w + ε*D
  let β (ε : ℝ) := (1-ε/2)*b
  let z (ε : ℝ) : Fin 3 → A → ℝ :=
    ![g 0,fun e => α ε/w*g 1 e,fun e => β ε/b*g 2 e]
  let X (ε : ℝ) (e : A) := ∑ i, z ε i e
  have cont (e) : Continuous (fun ε => X ε e) := by
    simp [X,z,α,β,Fin.sum_univ_three]
    fun_prop
  have old (e) : X 0 e = x e := by
    rw [← he e]
    simp [X,z,α,β,Fin.sum_univ_three,div_self hw.ne',div_self hb.ne']
  obtain ⟨δ,hδ,hfit⟩ := Metric.eventually_nhds_iff.mp (Amplify.finite_change X cont D b 0)
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hδ (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨hδε,hε₁⟩ := lt_min_iff.mp hε'
  have dist : dist ε 0 < δ := by simpa [Real.dist_eq,abs_of_pos hε] using hδε
  have hα : 0 < α ε := add_pos (mul_pos (by linarith) hw) (mul_pos hε hD)
  have hβ : 0 < β ε := mul_pos (by linarith) hb
  have hαD : α ε ≤ D := by
    unfold α
    nlinarith [mul_nonneg (sub_nonneg.mpr hε₁.le) (sub_nonneg.mpr le)]
  have hβb : β ε < b := by
    unfold β
    nlinarith
  have upper : D < α ε + β ε := by
    unfold α β
    nlinarith [mul_nonneg (sub_nonneg.mpr hε₁.le) (sub_nonneg.mpr high),mul_pos hε hb]
  have good : FractionalMultiflow u v s t ![D,α ε,β ε] (X ε) := by
    apply realSTFlow_sum u v
    intro i
    fin_cases i
    · exact base 0
    · have h := (base 1).scale u v (z := α ε/w) (by positivity)
      change RealSTFlow u v s (t 1) (α ε/w*w) _ at h
      rw [div_mul_cancel₀ _ hw.ne'] at h
      exact h
    · have h := (base 2).scale u v (z := β ε/b) (by positivity)
      change RealSTFlow u v s (t 2) (β ε/b*b) _ at h
      rw [div_mul_cancel₀ _ hb.ne'] at h
      exact h
  obtain ⟨p,hp⟩ := Gate.inner dag nt hb hd hα hβ hαD hβb upper good
  refine ⟨p,fun i e he' => ?_,fun e => ?_⟩
  · apply lt_of_le_of_ne (hx.1 e)
    intro hz
    have eq := he e
    rw [← hz,Fin.sum_univ_three] at eq
    have h0 := (base 0).1 e
    have h1 := (base 1).1 e
    have h2 := (base 2).1 e
    have zero : X ε e = 0 := by
      simp [X,z,Fin.sum_univ_three,show g 0 e = 0 by linarith,
        show g 1 e = 0 by linarith,show g 2 e = 0 by linarith]
    have hwgt (j : Fin 3) : 0 < Amplify.weights D b j := by
      fin_cases j <;> simp [Amplify.weights] <;> positivity
    have bound : Amplify.weights D b i * ((p i).flow e : ℝ) ≤
        routingLoad u v (Amplify.weights D b) p e := by
      apply single_le_sum (s := univ) _ (mem_univ i)
      intro j _
      exact mul_nonneg (hwgt j).le (by exact_mod_cast (p j).flow_nonneg e)
    rw [he',Int.cast_one,mul_one,(hp e).2.2 rfl zero] at bound
    exact (hwgt i).not_ge bound
  · obtain ⟨f,hf⟩ := Amplify.realized (D := D) (b := b) p e
    change |routingLoad u v (Amplify.weights D b) p e - x e| ≤ D
    rw [← old e,hf]
    exact hfit dist e f (by rw [← hf]; exact (hp e).1)

end Msverify.K3.Price
