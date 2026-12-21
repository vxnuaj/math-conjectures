module
public import PlanarCover.OrderLaw
/-! Real comparison, point resistance and the excluded-minor condition. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Sum
variable {k : ℕ}

theorem quadratic_real (hk : 0 < k) : optimum k ≤ 2*(k:ℝ)^2 := by
  apply (valid_iff hk).mp
  intro V _ _ G sc ex
  have w : Ratio G ((2*k^2:ℕ) : ℚ) := quadratic G sc hk ex
  simpa using real_of_ratio sc w

def separated (F : Family) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
    F.mem G → SimpleConnected G → ∀ a b, a ≠ b → δ ≤ resistance G a b

def comparable (F : Family) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
    F.mem G → SimpleConnected G → Compared G C

def forbidden (F : Family) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
    F.mem G → Excludes G (k+1)

lemma no_collapse {F : Family} (h : comparable F) : separated F := by
  obtain ⟨C,p,w⟩ := h
  refine ⟨1/C,by positivity,?_⟩
  intro V _ _ G i sc a b ne
  rw [div_le_iff₀ p,mul_comm]
  exact le_trans (by exact_mod_cast distance_pos sc ne) (w G i sc a b ne)

lemma pole_bound (n : ℕ) :
    (n:ℝ) ≤ 2*capacity (bip n) (inl true) (inl false) := by
  have t := lower_capacity (G := bip n) (a := inl true) (b := inl false)
    (by simp) (K := n) (fun f ha hb => obstruction n f hb ha)
  simpa using t

lemma exclude_some {F : Family} (cl : Closed F) (h : separated F) : forbidden F := by
  obtain ⟨δ,p,w⟩ := h
  obtain ⟨n,h⟩ := exists_nat_gt (2/δ)
  have g := (div_lt_iff₀ p).mp h
  refine ⟨n+1,by omega,?_⟩
  intro V _ _ G i ex
  let t := n+1+1
  have sc := bip_conn t (by unfold t; omega)
  have i' := cl G (bip t) i sc.1 sc.2.1 ex
  have ne : (inl true : Poles t) ≠ inl false := by simp
  have s := w _ i' sc _ _ ne
  rw [resistance,← one_div,le_div_iff₀ (capacity_pos sc ne)] at s
  have v := mul_le_mul_of_nonneg_left (pole_bound t) p.le
  unfold t at *
  push_cast at *
  linarith only [s,v,g,p]

lemma class_bound {F : Family} (h : forbidden F) : comparable F := by
  obtain ⟨k,hk,m⟩ := h
  refine ⟨optimum k,by linarith only [lower_optimum hk],?_⟩
  exact fun G i sc => attained hk G sc (m G i)

theorem real_classification (F : Family) (cl : Closed F) :
    (separated F ↔ comparable F) ∧ (comparable F ↔ forbidden F) :=
  ⟨⟨fun h => class_bound (exclude_some cl h),no_collapse⟩,
    ⟨fun h => exclude_some cl (no_collapse h),class_bound⟩⟩

theorem order_implies_minor (hn : 66 ≤ k) :
    (k:ℝ)^(4/3:ℝ)/12 - k < optimum k := by
  obtain ⟨V,_,_,G,n,sc,a,b,ne,h⟩ := Bands.order_lower hn
  have ex := excludes_of_thin sc.2.1 (Bands.small (k := k) (by omega))
  have t := attained (by omega : 0 < k) G sc ex a b ne
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ (capacity_pos sc ne)] at t
  exact h.trans_le t

end Cover.Voltage
end

