import SmallCaps.WidthTheorem

/-! Sharp gap for a prescribed radius and quantitative recovery of the
original width. The strict test for recovery avoids any attainment assumption. -/
noncomputable section
namespace SmallCaps
open Real Finset
variable {m j n : ℕ} {ε Λ b θ t h : ℝ} {a : Vec n} {s : Finset (Fin n)} {f : Cube n → ℝ}

/-- The greatest uniform deficit on the outside class may be an infimum. -/
theorem sharp_gap {S : Set ℝ} {p q : ℝ} (hl : IsLUB S (max p q)) (u δ : ℝ) :
    (∀ v ∈ S, δ ≤ u - v) ↔ δ ≤ min (u-p) (u-q) := by
  constructor
  · intro h
    have hu : max p q ≤ u - δ := hl.2 (fun v hv => by linarith only [h v hv])
    obtain ⟨hp,hq⟩ := max_le_iff.mp hu
    exact le_min (by linarith only [hp]) (by linarith only [hq])
  intro h v hv
  obtain ⟨hp,hq⟩ := le_min_iff.mp h
  have hu := (hl.1 hv).trans (max_le (by linarith only [hp] : p ≤ u-δ)
    (by linarith only [hq]))
  linarith only [hu]

theorem block_majority (s : Finset (Fin n)) (a : Vec n) (ho : Odd s.card) :
    majority s.card (fun x => sg (block s a x)) := by
  let d : Vec n := fun i => if i ∈ s then sg (a i)/√(s.card:ℝ) else 0
  have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr ho.pos
  have hr := sqrt_pos_of_pos hp
  have hd : ∀ i, |d i| = if i ∈ s then 1/√(s.card:ℝ) else 0 := by
    intro i
    by_cases hi : i ∈ s
    · have hu : |sg (a i)| = 1 := by unfold sg; split <;> simp
      simp only [d,if_pos hi,abs_div,hu,abs_of_pos hr]
    simp [d,hi]
  refine ⟨d,⟨s,rfl,hd⟩,?_⟩
  intro x
  rw [lin_flat hp hd]
  apply congrArg sg
  apply sum_congr rfl
  intro i hi
  have e : sg (d i) = sg (a i) := by
    by_cases hi' : 0 ≤ a i
    · simp [d,hi,sg,hi']
    have hh : (-1:ℝ)/√(s.card:ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hr
    simp [d,hi,sg,hi',hh.not_ge]
  rw [e]

theorem Near.root_lower (ha : normSq a = 1) (hn : Near a s h) :
    1 ≤ 2*√(s.card:ℝ)*h := by
  have hk : 1 ≤ (s.card:ℝ) := by exact_mod_cast hn.odd.pos
  have hh := hn.pos
  apply (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ 2 * √(s.card:ℝ) * h)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  linarith only [hn.small, residual_energy ha hn,
    mul_le_mul_of_nonneg_right hk (sq_nonneg h)]

theorem Near.distance_K (ha : normSq a = 1) (hn : Near a s h) :
    flatDistanceSq a s ≤ 4*(M s.card - moment a)/M s.card := by
  have hp := M_pos hn.odd.pos
  have hh := hn.pos
  have hz : 0 ≤ E (fun x => |sg (lin a x) - sg (block s a x)|) := by unfold E; positivity
  have hs := joint_loss ha hn (f := fun x => sg (lin a x)) (fun _ => sg_bound _)
  simp only [sg_mul] at hs
  rw [le_div_iff₀ hp]
  unfold moment
  linarith only [hs,mul_nonneg hh.le hz]

theorem Near.distance_F (hw : 0 < W f) (hn : Near (direction f) s h) (hf : bounded f) :
    E (fun x => |f x - sg (block s (direction f) x)|) ≤ 4*(V s.card - W f)/u s.card := by
  obtain ⟨ha,he⟩ := normalize hw
  have hp := M_pos hn.odd.pos
  have hh := hn.pos
  have hu := u_pos hn.odd.pos
  let D := E (fun x => |f x - sg (block s (direction f) x)|)
  have hz : 0 ≤ D := by unfold D E; positivity
  have hc : u s.card ≤ 2*M s.card*h := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right (hn.root_lower ha) hu.le]
  have hl : √(W f) + h/2*D ≤ M s.card := by
    obtain ⟨h₁,h₂⟩ := finite_stability ha hn hf
    rw [he] at h₁
    have hx : 0 ≤ normSq (remainder (direction f) s h) := by unfold normSq; positivity
    unfold D
    linarith only [h₁,h₂,mul_nonneg hp.le hx]
  have hle : √(W f) ≤ M s.card := by linarith only [hl,mul_nonneg hh.le hz]
  change D ≤ _
  rw [le_div_iff₀ hu,V]
  linarith only [mul_le_mul_of_nonneg_right hc hz,mul_le_mul_of_nonneg_right hl hp.le,
    mul_le_mul_of_nonneg_right hle (sqrt_nonneg (W f)),sq_sqrt hw.le]

namespace WidthData
variable (d : WidthData m (m+4) ε Λ)
include d

theorem select (ha : normSq a = 1) (hc : cap a (u m / M (m+4)))
    (hf : bounded f) (hp : M (m+4) < E (fun x => f x * lin a x)) (hn : Near a s h) :
    s.card = m+2 ∨ (s.card = m ∧ bandCut m (m+4) ≤ mass s a) := by
  rcases d.band.near_size ha hc hn with he|he
  · right
    have l := tested (near_test ha hn) hf
    rw [he] at l
    have hz : 0 ≤ E (fun x => |f x - sg (block s a x)|) := by unfold E; positivity
    refine ⟨he,(div_le_iff₀ (u_pos d.band.left.pos)).mpr ?_⟩
    linarith only [l,hp,mul_nonneg hn.pos.le hz]
  left
  have hlt : s.card < m+4 := by
    by_contra! hge
    exact hp.ne' (near_equal ha hf hn d.band.right hge hp.le).2.2
  obtain ⟨i,hi⟩ := hn.odd
  obtain ⟨l,hl⟩ := d.band.left
  omega

theorem recover_K (hb : Kinterval m b) (hc : unitCap a b)
    (hp : max (M (m+4)) (G m b) < moment a) :
    ∃ s : Finset (Fin n), s.card = m+2 ∧
      flatDistanceSq a s ≤ 4*(M (m+2)-moment a)/M (m+2) := by
  obtain ⟨hp',hg⟩ := max_lt_iff.mp hp
  have hcap := d.cap_K hb hc
  obtain ⟨s,h,hn⟩ := d.localize a hc.1 hcap hp'.le
  have e : E (fun x => sg (lin a x) * lin a x) = moment a := by simp only [sg_mul,moment]
  rcases d.select hc.1 hcap (f := fun x => sg (lin a x)) (fun _ => sg_bound _)
      (hp'.trans_eq e.symm) hn with he|⟨hs,hlo⟩
  · exact ⟨s,he,by simpa only [he] using hn.distance_K hc.1⟩
  exact (hg.not_ge (d.band.short_K d.window d.stop hb hc hs hlo).le).elim

theorem recover_F (hb : Finterval m θ) (ht : slope m θ t) (hf : bounded f)
    (hc : cap (coeff f) θ) (hp : max (V (m+4)) (J m θ t) < W f) :
    ∃ g : Cube n → ℝ, majority (m+2) g ∧
      E (fun x => |f x - g x|) ≤ 4*(V (m+2)-W f)/u (m+2) := by
  obtain ⟨hp',hg⟩ := max_lt_iff.mp hp
  have hw := lt_trans (sq_pos_of_pos (M_pos d.band.right.pos)) hp'
  have hw' : M (m+4) < √(W f) := (Real.lt_sqrt (M_pos d.band.right.pos).le).mpr hp'
  have hcap := d.cap_F hb hc hw'.le
  obtain ⟨ha,he⟩ := normalize hw
  obtain ⟨s,h,hn⟩ := d.localize _ ha hcap (hw'.le.trans (project hf hw))
  rcases d.select ha hcap hf (hw'.trans_eq he.symm) hn with e|⟨hs,hlo⟩
  · refine ⟨fun x => sg (block s (direction f) x),?_,?_⟩
    · simpa only [e] using block_majority s (direction f) hn.odd
    simpa only [e] using hn.distance_F hw hf
  exact (hg.not_ge (d.band.short_F d.window d.stop ht hb hf hc hw hw'.le hs hlo).le).elim

end WidthData

/-- Sanity check at r = 0. Excluding no widths leaves the original value sets. -/
theorem no_exclusions (m : ℕ) (b θ : ℝ) :
    outsideKset m (m+2) b = Kset b ∧ outsideFset m (m+2) θ = Fset θ := by
  have hk : ∀ {n : ℕ} (a : Vec n), outsideK m (m+2) a := by
    intro n a s hs
    exact (hs.2.1.not_ge hs.1).elim
  have hf : ∀ {n : ℕ} (f : Cube n → ℝ), outsideF m (m+2) f := by
    intro n f s hs
    exact (hs.2.1.not_ge hs.1).elim
  simp only [Kset,Fset,outsideKset,outsideFset,hk,hf,true_and,and_self]

/-- For one omitted width, the sharp boundary for a strict deficit test,
attainment of the boundary, and a quantitative estimate above the outside supremum. -/
def ExactWidth : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m →
    let N := m+2
    let j := m+4
    (∀ b : ℝ, Kinterval m b →
      IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
      (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
      (∀ δ : ℝ, (∀ v ∈ outsideKset m j b, δ ≤ M N - v) ↔
        δ ≤ min (M N - M j) (M N - G m b)) ∧
      ∀ {n : ℕ} (a : Vec n), unitCap a b → max (M j) (G m b) < moment a →
        ∃ s : Finset (Fin n), s.card = N ∧ flatDistanceSq a s ≤ 4*(M N-moment a)/M N) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      ∀ t : ℝ, slope m θ t →
      IsLUB (outsideFset m j θ) (max (V j) (J m θ t)) ∧
      (max (V j) (J m θ t) ∈ outsideFset m j θ ↔ J m θ t ≤ V j) ∧
      (∀ δ : ℝ, (∀ v ∈ outsideFset m j θ, δ ≤ V N - v) ↔
        δ ≤ min (V N - V j) (V N - J m θ t)) ∧
      ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
        max (V j) (J m θ t) < W f → ∃ g : Cube n → ℝ, majority N g ∧
          E (fun x => |f x - g x|) ≤ 4*(V N-W f)/u N)

theorem exact_width_reduction (hsum : YuComparison) (hr : BandRigidity) : ExactWidth := by
  obtain ⟨α,hα,m₀,hw⟩ := eventual_width_data hsum hr
  obtain ⟨l,hl⟩ := exists_nat_gt (1/α)
  refine ⟨max m₀ l,?_⟩
  intro m hm ho
  obtain ⟨hm₀,hm₁⟩ := max_le_iff.mp hm
  have h : ((1:ℕ):ℝ) ≤ α*m := by
    rw [Nat.cast_one,mul_comm]
    exact (div_le_iff₀ hα).mp (hl.le.trans (Nat.cast_le.mpr hm₁))
  obtain ⟨ε,Λ,d⟩ := hw m hm₀ ho 1 h
  change WidthData m (m+4) ε Λ at d
  constructor
  · intro b hb
    obtain ⟨hs,ha,_⟩ := d.outside_K hb
    exact ⟨hs,ha,sharp_gap hs _,fun _ hc => d.recover_K hb hc⟩
  intro θ hb
  refine ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hb.1) hb.2,?_⟩
  intro t ht
  obtain ⟨hs,ha,_⟩ := d.outside_F hb ht
  exact ⟨hs,ha,sharp_gap hs _,fun _ hf hc => d.recover_F hb ht hf hc⟩

theorem exact_width_from_endpoint (hsum : YuComparison) (hep : PositiveEndpoint) : ExactWidth :=
  exact_width_reduction hsum (band_rigidity_of_endpoint hep)

end SmallCaps
