module
public import PlanarCover.Sharp
import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
/-! Real-valued graph distance and effective resistance. The real infimum
is bounded from below by any uniform rational Dirichlet certificate. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {a b : V}

lemma connected_ball (sc : SimpleConnected G) (a b : V) : ∃ n, a ∈ ball G b n := by
  classical
  let P (x : V) := ∃ n, x ∈ ball G b n
  have h (x y) (e : y ∈ G x) (p : P x) : P y := by
    obtain ⟨n,m⟩ := p
    exact ⟨n+1,absorb G n m e⟩
  have eq := sc.2.2 (fun x => decide (P x)) (fun x y _ _ e =>
    decide_eq_decide.mpr ⟨h x y e,h y x ((sc.2.1 _ _).mp e)⟩) b a trivial trivial
  exact of_decide_eq_true (eq ▸ decide_eq_true (show P b from ⟨0,center G _ _⟩))

def distance (G : V → Finset V) (a b : V) : ℕ := by
  classical
  exact if h : ∃ n, a ∈ ball G b n then Nat.find h else 0

lemma distance_mem (sc : SimpleConnected G) (a b : V) : a ∈ ball G b (distance G a b) := by
  classical
  rw [distance,dif_pos (connected_ball sc a b)]
  exact Nat.find_spec (connected_ball sc a b)

lemma zero_ball (h : a ∈ ball G b 0) : a = b := by simpa [ball] using h

lemma distance_pos (sc : SimpleConnected G) (ne : a ≠ b) : 0 < distance G a b := by
  apply Nat.pos_of_ne_zero
  intro z
  have h := distance_mem sc a b
  rw [z] at h
  exact ne (zero_ball h)

lemma far_iff (sc : SimpleConnected G) {m : ℕ} :
    a ∉ ball G b m ↔ m < distance G a b := by
  classical
  have mono : Monotone (ball G b) := monotone_nat_of_le_succ (larger G b)
  constructor
  · intro h
    exact lt_of_not_ge fun le => h (mono le (distance_mem sc a b))
  · rw [distance,dif_pos (connected_ball sc a b)]
    exact fun lt => Nat.find_min _ lt

def realE (G : V → Finset V) (f : V → ℝ) := ∑ x, ∑ y ∈ G x, (f x - f y)^2

def unitCosts (G : V → Finset V) (a b : V) : Set ℝ :=
  {v | ∃ f : V → ℝ, f a = 1 ∧ f b = 0 ∧ realE G f = v}

def capacity (G : V → Finset V) (a b : V) := sInf (unitCosts G a b) / 2

/-- Unit resistances. Each unoriented edge contributes once to the
Dirichlet energy, hence the division by two in capacity. -/
def resistance (G : V → Finset V) (a b : V) := (capacity G a b)⁻¹

omit [DecidableEq V] in
lemma realE_nn (f : V → ℝ) : 0 ≤ realE G f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
lemma cast_energy (G : V → Finset V) (f : V → ℚ) :
    (E G f : ℝ) = realE G (fun x => (f x : ℝ)) := by
  unfold E realE
  simp only [Rat.cast_sum,Rat.cast_pow,Rat.cast_sub]

omit [DecidableEq V] in
lemma cap_le {f : V → ℚ} (ha : f a = 1) (hb : f b = 0) :
    2*capacity G a b ≤ (E G f : ℝ) := by
  rw [capacity,cast_energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have bd : BddBelow (unitCosts G a b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,_,rfl⟩
    exact realE_nn _
  exact csInf_le bd ⟨_,by simp [ha],by simp [hb],rfl⟩


lemma edge_perturb {a b w z δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1)
    (ha : a ≤ w ∧ w ≤ a+δ) (hb : b ≤ z ∧ z ≤ b+δ) :
    (w-z)^2 ≤ (a-b)^2 + δ*((a-b)^2+2) := by
  set e := w-z-(a-b)
  have l : -δ ≤ e := by unfold e; linarith
  have u : e ≤ δ := by unfold e; linarith
  have h : e^2 ≤ δ^2 := by nlinarith
  have cross : 2*(a-b)*e ≤ δ*((a-b)^2+1) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [sq_nonneg (δ*(a-b)-e),h]
  have eq : w-z = (a-b)+e := by unfold e; ring
  rw [eq]
  linarith only [cross,h,mul_le_mul_of_nonneg_left small pos.le]

omit [DecidableEq V] in
lemma approximate (f : V → ℝ) (ha : f a = 1) (hb : f b = 0)
    {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1) :
    ∃ g : V → ℚ, g a = 1 ∧ g b = 0 ∧
      (E G g : ℝ) ≤ realE G f + δ*(realE G f + ∑ u, ∑ _v ∈ G u, (2:ℝ)) := by
  classical
  have choose_one (x) : ∃ q : ℚ, (x = a → q = 1) ∧ (x = b → q = 0) ∧
      f x ≤ (q:ℝ) ∧ (q:ℝ) ≤ f x+δ := by
    by_cases ea : x = a
    · subst x
      have ne : a ≠ b := by rintro rfl; linarith
      exact ⟨1,by simp [ne,ha,pos.le]⟩
    by_cases eb : x = b
    · subst x
      exact ⟨0,by simp [ea,hb,pos.le]⟩
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show f x < f x + δ by linarith)
    exact ⟨q,fun h => (ea h).elim,fun h => (eb h).elim,h1.le,h2.le⟩
  choose g ga gb h using choose_one
  refine ⟨g,ga _ rfl,gb _ rfl,?_⟩
  rw [cast_energy]
  unfold realE
  simp only [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => edge_perturb pos small (h x) (h y)

omit [DecidableEq V] in
theorem lower_capacity (ne : a ≠ b) {K : ℚ}
    (h : ∀ g : V → ℚ, g a = 1 → g b = 0 → K ≤ E G g) :
    (K:ℝ) ≤ 2*capacity G a b := by
  classical
  have t : (unitCosts G a b).Nonempty := by
    let f (u : V) : ℝ := if u = a then 1 else 0
    exact ⟨_,f,by simp [f],by simp [f,Ne.symm ne],rfl⟩
  rw [capacity,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine le_csInf t ?_
  rintro _ ⟨f,ha,hb,rfl⟩
  by_contra! bad
  let M := realE G f + ∑ u, ∑ _v ∈ G u, (2:ℝ)
  have mn : 0 ≤ M := add_nonneg (realE_nn _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by norm_num)
  let δ := min 1 (((K:ℝ)-realE G f)/(M+1))
  have pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have up : δ*(M+1) ≤ (K:ℝ)-realE G f :=
    (le_div_iff₀ (by linarith : 0 < M+1)).mp (min_le_right _ _)
  obtain ⟨g,ga,gb,c⟩ := approximate (G := G) f ha hb pos (min_le_left _ _)
  change (E G g : ℝ) ≤ realE G f + δ*M at c
  have low : (K:ℝ) ≤ (E G g : ℝ) := by exact_mod_cast h g ga gb
  linarith only [low,c,pos,up]


lemma capacity_pos (sc : SimpleConnected G) (ne : a ≠ b) : 0 < capacity G a b := by
  let d := distance G a b
  have hd : (0:ℚ) < d := by exact_mod_cast distance_pos sc ne
  have h := lower_capacity (G := G) ne (K := 2/d) (by
    intro g ha hb
    have e := distance_upper G sc.2.1 g a b d (distance_mem sc a b)
    rw [ha,hb] at e
    apply (div_le_iff₀ hd).mpr
    linarith)
  have pos : (0:ℝ) < ((2/(d:ℚ):ℚ):ℝ) := by exact_mod_cast (show (0:ℚ) < 2/d by positivity)
  linarith

def Compared (G : V → Finset V) (C : ℝ) :=
  ∀ a b, a ≠ b → (distance G a b : ℝ) ≤ C * resistance G a b

theorem real_of_ratio (sc : SimpleConnected G) {C : ℚ} (h : Ratio G C) :
    Compared G (C:ℝ) := by
  intro a b ne
  have pos := distance_pos sc ne
  have far : a ∉ ball G b (distance G a b - 1) := (far_iff sc).mpr (by omega)
  obtain ⟨f,ha,hb,ef⟩ := h a b _ pos far
  rw [resistance,← div_eq_mul_inv]
  apply (le_div_iff₀ (capacity_pos sc ne)).mpr
  have le : (distance G a b : ℝ) * (E G f : ℝ) ≤ 2*(C:ℝ) := by exact_mod_cast ef
  linarith only [le,mul_le_mul_of_nonneg_left (cap_le (G := G) ha hb)
    (Nat.cast_nonneg (α := ℝ) (distance G a b))]

theorem ratio_of_lt (sc : SimpleConnected G) {C : ℝ} {K : ℚ} (h : Compared G C)
    (lt : C < (K:ℝ)) : Ratio G K := by
  intro a b d hd far
  have ne : a ≠ b := by rintro rfl; exact far (center G _ _)
  have pos := capacity_pos sc ne
  have e := h a b ne
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ pos] at e
  have le : d ≤ distance G a b := by
    have := (far_iff sc).mp far
    omega
  have bound := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) pos.le).trans e
  by_contra! no
  have dq : (0:ℚ) < d := by exact_mod_cast hd
  have t := lower_capacity (G := G) ne (K := 2*K/d) (by
    intro f ha hb
    rw [div_le_iff₀ dq,mul_comm (E _ _)]
    exact (no f ha hb).le)
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  push_cast at t
  linarith only [(div_le_iff₀ dr).mp t,bound,lt]

/-- Sharp comparison for any positive minor parameter, transferred from
the rational theorem and expressed in the real Dirichlet definition. -/
theorem real_sharp {k : ℕ} {L : ℚ} (h : ∀ C : ℚ,
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G k → Ratio G C) ↔ L ≤ C) (C : ℝ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G k → Compared G C) ↔ (L:ℝ) ≤ C := by
  constructor
  · intro p
    by_contra! n
    obtain ⟨q,a,b⟩ := exists_rat_btwn n
    have le := (h q).mp (fun G sc ex => ratio_of_lt sc (p G sc ex) a)
    exact b.not_ge (by exact_mod_cast le)
  · intro le V _ _ G sc ex a b ne
    have e := real_of_ratio sc ((h L).mpr le_rfl G sc ex) a b ne
    exact e.trans (mul_le_mul_of_nonneg_right le (inv_nonneg.mpr (capacity_pos sc ne).le))

theorem five_real (C : ℝ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G 3 →
      ∀ a b, a ≠ b → (distance G a b : ℝ) ≤ C * resistance G a b) ↔ 5 ≤ C := by
  simpa only [Compared,Rat.cast_ofNat] using real_sharp sharp_five C

end Cover.Voltage
end
