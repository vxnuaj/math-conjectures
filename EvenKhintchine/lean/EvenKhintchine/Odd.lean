import EvenKhintchine.Shape
import EvenKhintchine.Two

noncomputable section
open Finset Filter Topology
namespace EK
variable {n : ℕ}

theorem moment_moduli {a b : Fin n → ℝ} (h : ∀ i, |a i| = b i) (p : ℝ) :
    moment a p = moment b p := by
  unfold moment
  congr 1
  apply Fintype.sum_equiv (flip (fun i => a i < 0))
  intro s
  suffices value a s = value b (flip (fun i => a i < 0) s) by rw [this]
  apply sum_congr rfl
  intro i _
  rw [← h i]
  by_cases hi : a i < 0
  · cases hb : s i <;> simp [flip, sign, hi, hb, abs_of_neg hi]
  · simp [flip, hi, abs_of_nonneg (le_of_not_gt hi)]

theorem moment_perm (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (p : ℝ) :
    moment (a ∘ e) p = moment a p := by
  unfold moment
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool))
  intro s
  suffices value a s = value (a ∘ e) (s ∘ e) by rw [this]; rfl
  exact (Equiv.sum_comp e (fun i => a i * sign (s i))).symm

theorem moment_zero_cons (a : Fin n → ℝ) (p : ℝ) :
    moment (Fin.cons (0:ℝ) a) p = moment a p := by
  unfold moment value
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp [Fin.sum_univ_succ, Fin.consEquiv,pow_succ]
  ring

namespace Transition
def pad (j : Fin (n+1)) : Fin (n+1) → ℝ :=
  fun i => if i = j then 0 else 1 / Real.sqrt n

def IsPad (a : Fin (n+1) → ℝ) := ∃ j, ∀ i, |a i| = pad j i

theorem pad_value (j : Fin (n+1)) (p : ℝ) :
    moment (pad j) p = moment (flat n) p := by
  have h : pad (n:=n) 0 = Fin.cons 0 (flat n) := by
    funext i
    cases i using Fin.cases <;> simp [pad,flat]
  have he : pad j = pad (n:=n) 0 ∘ Equiv.swap j 0 := by
    funext i
    have hi : Equiv.swap j 0 i = 0 ↔ i = j := by
      rw [← Equiv.eq_symm_apply]; simp
    simp [pad,hi]
  rw [he,h,moment_perm,moment_zero_cons]

theorem padded_eq {a : Fin (n+1) → ℝ} (h : IsPad a) (p : ℝ) :
    moment a p = moment (flat n) p := by
  obtain ⟨j,hj⟩ := h
  rw [moment_moduli hj,pad_value]

def cost (a b : Fin n → ℝ) : ℝ :=
  (∑ i, (a i ^ 2 - b i ^ 2)^2) + (∑ i, (|a i| - b i)^2) / n

def dist (a : Fin (n+1) → ℝ) : ℝ :=
  min (cost a (flat (n+1))) (univ.inf' univ_nonempty fun j => cost a (pad j))

theorem cost_nonneg (a b : Fin n → ℝ) : 0 ≤ cost a b := by
  unfold cost; positivity

theorem dist_nonneg (a : Fin (n+1) → ℝ) : 0 ≤ dist a :=
  le_min (cost_nonneg ..) (le_inf' _ _ fun _ _ => cost_nonneg ..)

theorem cost_zero {a b : Fin (n+1) → ℝ} (h : cost a b = 0) :
    ∀ i, |a i| = b i := by
  have h1 : 0 ≤ ∑ i, (a i ^ 2 - b i ^ 2)^2 := by positivity
  have h2 : 0 ≤ (∑ i, (|a i| - b i)^2) / (↑(n+1:ℕ):ℝ) := by positivity
  unfold cost at h
  have hz := (div_eq_zero_iff.mp (le_antisymm (by linarith : (∑ i, (|a i| - b i)^2) /
    (↑(n+1:ℕ):ℝ) ≤ 0) h2)).resolve_right (by positivity)
  simpa [sub_eq_zero] using (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz

theorem dist_zero {a : Fin (n+1) → ℝ} (h : dist a = 0) : IsFlat a ∨ IsPad a := by
  obtain ⟨j,-,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => cost a (pad j))
  unfold dist at h
  rw [hj] at h
  rcases le_total (cost a (flat (n+1))) (cost a (pad j)) with h'|h'
  · rw [min_eq_left h'] at h
    exact .inl (cost_zero h)
  · rw [min_eq_right h'] at h
    exact .inr ⟨j,cost_zero h⟩

def Best (n : ℕ) (p : ℝ) := max (moment (flat (n+1)) p) (moment (flat n) p)

def Gap (n : ℕ) (c p : ℝ) : Prop :=
  ∀ a : Fin (n+1) → ℝ, ∑ i, a i ^ 2 = 1 →
    moment a p + (p-2)*(c*dist a) ≤ Best n p

structure Crossing (n : ℕ) (q : ℝ) : Prop where
  inside : q ∈ Set.Ioo (2:ℝ) 3
  below : ∀ p : ℝ, 2 < p → p < q → moment (flat (n+1)) p < moment (flat n) p
  tie : moment (flat (n+1)) q = moment (flat n) q
  above : ∀ p : ℝ, q < p → p < 3 → moment (flat n) p < moment (flat (n+1)) p

theorem Crossing.unique {q p : ℝ} (h : Crossing n q) (hp : 2 < p) (hu : p < 3) :
    moment (flat (n+1)) p = moment (flat n) p ↔ p = q := by
  rcases lt_trichotomy p q with hl|rfl|hl
  · simp [(h.below _ hp hl).ne,hl.ne]
  · simp [h.tie]
  · simp [(h.above _ hl hu).ne',hl.ne']

def Classification (n : ℕ) (q p : ℝ) : Prop :=
  ∀ a : Fin (n+1) → ℝ, ∑ i, a i ^ 2 = 1 →
    moment a p ≤ Best n p ∧ (moment a p = Best n p ↔
      (q ≤ p ∧ IsFlat a) ∨ (p ≤ q ∧ IsPad a))

def LogClaim (n : ℕ) (c : ℝ) : Prop :=
  ∀ a : Fin (n+1) → ℝ, ∑ i, a i ^ 2 = 1 →
    entropy a + c*dist a ≤ entropy (flat n) ∧ (entropy a = entropy (flat n) ↔ IsPad a)

def UniformOdd : Prop :=
  ∃ (K : ℕ) (c : ℝ) (q : ℕ → ℝ), 0 < c ∧
    Tendsto (fun k => (3-q k)*Real.log ((2*k+3:ℕ):ℝ)) atTop (𝓝 (2*Real.log 2)) ∧
    ∀ k ≥ K, let m := 2*k+2
             Crossing m (q k) ∧ LogClaim m c ∧
               ∀ p : ℝ, 2 < p → p < 3 → Gap m c p ∧ Classification m (q k) p

theorem classify {q p c : ℝ} (h : Crossing n q) (hc : 0 < c) (hp : 2 < p) (hu : p < 3)
    (g : Gap n c p) : Classification n q p := by
  intro a ha
  have hg := g a ha
  have hd := dist_nonneg a
  have hpos := sub_pos.mpr hp
  have hb : moment (flat (n+1)) p = Best n p ↔ q ≤ p := by
    unfold Best
    rw [eq_comm,max_eq_left_iff]
    rcases lt_trichotomy p q with hl|rfl|hl
    · simp [not_le.mpr (h.below _ hp hl), not_le.mpr hl]
    · simp [h.tie]
    · simp [(h.above _ hl hu).le, hl.le]
  have ht : moment (flat n) p = Best n p ↔ p ≤ q := by
    unfold Best
    rw [eq_comm,max_eq_right_iff]
    rcases lt_trichotomy p q with hl|rfl|hl
    · simp [(h.below _ hp hl).le, hl.le]
    · simp [h.tie]
    · simp [not_le.mpr (h.above _ hl hu), not_le.mpr hl]
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans hg,?_,?_⟩
  · intro he
    have hz : dist a = 0 := by
      by_contra hne
      have h' := lt_of_le_of_ne hd (Ne.symm hne)
      linarith [mul_pos hpos (mul_pos hc h')]
    rcases dist_zero hz with hh|hh
    · exact .inl ⟨hb.mp ((flat_eq hh p).symm.trans he),hh⟩
    · exact .inr ⟨ht.mp ((padded_eq hh p).symm.trans he),hh⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact (flat_eq h2 p).trans (hb.mpr h1)
    · exact (padded_eq h2 p).trans (ht.mpr h1)

theorem log_classify {q c : ℝ} (hn : 0 < n) (h : Crossing n q) (hc : 0 < c)
    (g : ∀ p : ℝ, 2 < p → p < 3 → Gap n c p)
    (hs : entropy (flat (n+1)) < entropy (flat n)) : LogClaim n c := by
  intro a ha
  have hd := (deriv_moment a).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const (c*dist a))
  rw [one_mul] at hd
  have hg : entropy a + c*dist a ≤ entropy (flat n) := by
    apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right
      (deriv_moment (flat n)).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr h.inside.1))] with t ht hu
    change 0 < t at ht
    change t < q-2 at hu
    have hh := g (2+t) (by linarith) (by linarith [h.inside.2]) a ha
    rw [Best,max_eq_right (h.below _ (by linarith) (by linarith)).le] at hh
    simp only [smul_eq_mul, Pi.add_apply, sub_self, zero_mul, add_zero, second, ha, flat_unit hn]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) (by positivity)
  refine ⟨hg,?_,?_⟩
  · intro he
    have hz : dist a = 0 := by
      by_contra hne
      linarith [mul_pos hc (lt_of_le_of_ne (dist_nonneg a) (Ne.symm hne))]
    rcases dist_zero hz with hh|hh
    · have hd' := deriv_moment a
      rw [show moment a = moment (flat (n+1)) by funext p; exact flat_eq hh p] at hd'
      linarith [hd'.unique (deriv_moment _)]
    exact hh
  · intro hh
    have hd' := deriv_moment a
    rw [show moment a = moment (flat n) by funext p; exact padded_eq hh p] at hd'
    exact hd'.unique (deriv_moment _)
end Transition
end EK
