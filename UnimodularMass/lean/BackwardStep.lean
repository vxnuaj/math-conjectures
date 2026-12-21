import BiasedForms
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} {B : Finset α} {p : α → ℝ} {X : α → Param n}
  {V : Sq n} {t a b : ℝ} {G : Param n → ℝ}

def potential (V : Sq n) (a b t : ℝ) (x : Param n) :=
  t*(1 - n*len (V⁻¹ *ᵥ x) - 2*n*b) - quad V⁻¹ x - 2*a

structure Certificate (m : ℕ) (V : Sq n) (a b : ℝ) : Prop where
  strong : Strong V
  mass : V.trace ≤ n * (ridge n + m)
  posA : 0 ≤ a
  posB : 0 ≤ b
  entropy : a ≤ 2 * (log V.det - n*log (ridge n))
  variance : 3 * b ≤ 4 * ((n:ℝ)/ridge n - V⁻¹.trace)

theorem extend (hn : 0 < n) (c : Certificate m V a b) (d : Draw B p X) :
    Certificate (m+1) (V + cov B p X) (a + energy B p X V) (b + drift B p X V) := by
  refine ⟨advance c.strong d,?_,add_nonneg c.posA ?_,add_nonneg c.posB ?_,?_,?_⟩
  · rw [trace_add,Nat.cast_succ]
    linarith only [c.mass,traceBound d]
  · exact sum_nonneg fun i _ => mul_nonneg (d.law.nn _) (qnn c.strong.pos.inv.posSemidef _)
  · exact sum_nonneg fun i _ => mul_nonneg (d.law.nn _) (lenNN _)
  · linarith only [c.entropy,energyLog hn c.strong d]
  linarith only [c.variance,driftBound hn c.strong d]

theorem active (c : Certificate m V a b) (ht : 0 ≤ t)
    {x} (hx : 0 < potential V a b t x) : n*len (V⁻¹ *ᵥ x) < 1 := by
  by_contra! e
  have q : 0 ≤ quad V⁻¹ x := qnn c.strong.pos.inv.posSemidef _
  have z : 1 - n*len (V⁻¹ *ᵥ x) - 2*n*b ≤ 0 := sub_nonpos.mpr
    ((sub_nonpos.mpr e).trans (mul_nonneg (by positivity) c.posB))
  unfold potential at hx
  linarith only [hx,mul_nonpos_of_nonneg_of_nonpos ht z,q,c.posA]

theorem combine (s : Strong V) (ht : 0 ≤ t) (d : Draw B p X) (a b : ℝ)
    {x} (hu : n*len ((V + cov B p X)⁻¹ *ᵥ x) < 1) :
    let u := (V + cov B p X)⁻¹ *ᵥ x
    potential (V + cov B p X) (a + energy B p X V) (b + drift B p X V) t x ≤
      (∑ i ∈ B, bias p X u i * potential V a b t (x + X i)) - quad (cov B p X) u := by
  let u := (V + cov B p X)⁻¹ *ᵥ x
  let q := bias p X u
  have norm : ∑ i ∈ B, q i = 1 := (shifted d hu).norm
  let R (i) := len (V⁻¹ *ᵥ (x + X i))
  let E (i) := quad V⁻¹ (x + X i)
  have rewriteSum : (∑ i ∈ B, q i * potential V a b t (x + X i)) =
      (t*(1-2*n*b)-2*a) - t*n*(∑ i ∈ B, q i*R i) - ∑ i ∈ B, q i*E i := by
    rw [sum_congr rfl (g := fun i => q i*(t*(1-2*n*b)-2*a) - t*n*(q i*R i) - q i*E i)
      (fun i _ => by dsimp only [potential,R,E]; ring),sum_sub_distrib,sum_sub_distrib,
      ← sum_mul,norm,one_mul,← mul_sum]
  dsimp only
  rw [rewriteSum]
  have e := decrease (x := x) s d hu rfl
  have l := mul_le_mul_of_nonneg_left (driftStep (x := x) s d hu rfl) (show 0 ≤ t*n by positivity)
  unfold potential
  dsimp only [R,E,q,u]
  linarith only [e,l]

def controls (m : ℕ) (t : ℝ) (G : Param n → ℝ) :=
  (∀ x, 1 ≤ G x) ∧ ∃ V a b, Certificate m V a b ∧ ∀ x, potential V a b t x ≤ log (G x)

theorem step (hn : 0 < n) (ht : 0 ≤ t) (d : Draw B p X) (h : controls m t G) :
    controls (m+1) t (fun x => ∑ i ∈ B, p i * G (x + X i)) := by
  obtain ⟨hg,V,a,b,c,k⟩ := h
  have lower (x : Param n) : 1 ≤ ∑ i ∈ B, p i * G (x + X i) :=
    d.law.norm.ge.trans (sum_le_sum fun i _ => le_mul_of_one_le_right (d.law.nn _) (hg _))
  refine ⟨lower,_,_,_,extend hn c d,fun x => ?_⟩
  by_cases e : 0 < potential (V + cov B p X) (a + energy B p X V) (b + drift B p X V) t x
  · have hu := active (extend hn c d) ht e
    exact (combine c.strong ht d a b hu).trans ((sub_le_sub
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k _) ((shifted d hu).nn i)) le_rfl).trans
      (variational d hu (F := fun i => G (x + X i)) (fun i _ => hg _)))
  exact (not_lt.mp e).trans (log_nonneg (lower x))
end Mass.Bridge
