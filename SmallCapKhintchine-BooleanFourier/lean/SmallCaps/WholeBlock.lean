import SmallCaps.FourierSaturation
import SmallCaps.WidthRecovery
import SmallCaps.SwitchRootK
import SmallCaps.MajorMean

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {Λ : ℝ}
theorem WidthData.whole_K (D : WidthData m (m+4) ε Λ) (hb : Kinterval m b) (hc : unitCap d b)
    (hp : max (M (m+4)) (G m b) < moment d) :
    ∃ (s : Finset (Fin n)) (h : ℝ), s.card = m+2 ∧ Near d s h := by
  obtain ⟨hp',hg⟩ := max_lt_iff.mp hp
  have hcap := D.cap_K hb hc
  obtain ⟨s,h,hn⟩ := D.localize d hc.1 hcap hp'.le
  have e : E (fun x => sg (lin d x) * lin d x) = moment d := by simp only [sg_mul,moment]
  rcases D.select hc.1 hcap (f := fun x => sg (lin d x)) (fun _ => sg_bound _)
      (hp'.trans_eq e.symm) hn with he|⟨hs,hlo⟩
  · exact ⟨s,h,he,hn⟩
  exact (hg.not_ge (D.band.short_K D.window D.stop hb hc hs hlo).le).elim

theorem WidthData.whole_F (D : WidthData m (m+4) ε Λ) (hb : Finterval m θ) (ht : slope m θ t) (hf : bounded f)
    (hc : cap (coeff f) θ) (hp : max (V (m+4)) (J m θ t) < W f) :
    0 < W f ∧ ∃ (s : Finset (Fin n)) (h : ℝ), s.card = m+2 ∧ Near (direction f) s h := by
  obtain ⟨hp',hg⟩ := max_lt_iff.mp hp
  have hw := lt_trans (sq_pos_of_pos (M_pos D.band.right.pos)) hp'
  have hw' : M (m+4) < √(W f) := (Real.lt_sqrt (M_pos D.band.right.pos).le).mpr hp'
  have hcap := D.cap_F hb hc hw'.le
  obtain ⟨ha,he⟩ := normalize hw
  obtain ⟨s,h,hn⟩ := D.localize _ ha hcap (hw'.le.trans (project hf hw))
  rcases D.select ha hcap hf (hw'.trans_eq he.symm) hn with e|⟨hs,hlo⟩
  · exact ⟨hw,s,h,e,hn⟩
  exact (hg.not_ge (D.band.short_F D.window D.stop ht hb hf hc hw hw'.le hs hlo).le).elim


def voteRow (s : Finset (Fin n)) (d : Vec n) : Vec n :=
  fun i => if i ∈ s then sg (d i) else 0

theorem vote_lin (s : Finset (Fin n)) (d : Vec n) (x : Cube n) :
    lin (voteRow s d) x = block s d x := by
  simp [lin,voteRow,block,ite_mul]

theorem vote_sq (s : Finset (Fin n)) (d : Vec n) (i : Fin n) :
    voteRow s d i ^ 2 = if i ∈ s then (1:ℝ) else 0 := by
  unfold voteRow sg
  split_ifs <;> norm_num

theorem vote_norm (s : Finset (Fin n)) (d : Vec n) : normSq (voteRow s d) = s.card := by
  simp [normSq,vote_sq]

theorem vote_coeff (ho : Odd s.card) (d : Vec n) (i : Fin n) :
    coeff (fun x => sg (block s d x)) i = u s.card * voteRow s d i := by
  rw [majority_coeff d rfl ho]
  simp [voteRow,mul_comm]

def voteCost (f : Cube n → ℝ) (s : Finset (Fin n)) (d : Vec n) :=
  E fun x => |block s d x| * |f x - sg (block s d x)|

theorem voteCost_nonneg (f : Cube n → ℝ) (s : Finset (Fin n)) (d : Vec n) : 0 ≤ voteCost f s d :=
  by unfold voteCost E; positivity

theorem voteCost_l1 (ho : Odd s.card) (f : Cube n → ℝ) (d : Vec n) :
    E (fun x => |f x - sg (block s d x)|) ≤ voteCost f s d :=
  E_le fun x => le_mul_of_one_le_left (abs_nonneg _) (block_gap ho d x)

theorem voteCost_point (hx : |x| ≤ 1) (y : ℝ) :
    |y| * |x - sg y| = (sg y - x)*y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  unfold sg
  split
  · next h => rw [abs_of_nonneg h,abs_of_nonpos (sub_nonpos.mpr h₂)]; ring
  next h => rw [abs_of_neg (lt_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr h₁)]; ring

theorem voteCost_dot (ho : Odd s.card) (hf : bounded f) (d : Vec n) :
    voteCost f s d = s.card * u s.card - ∑ i, voteRow s d i * coeff f i := by
  unfold voteCost
  simp_rw [voteCost_point (hf _),sub_mul]
  rw [E_sub,← funext (vote_lin s d),support_identity,support_identity]
  have he (i : Fin n) : voteRow s d i * coeff (fun x => sg (block s d x)) i =
      voteRow s d i ^ 2 * u s.card := by rw [vote_coeff ho]; ring
  rw [show (fun x => sg (lin (voteRow s d) x))=(fun x => sg (block s d x)) by
    simp only [vote_lin]]
  simp_rw [he]
  rw [← sum_mul,← normSq,vote_norm]


theorem voteCost_identity (ho : Odd s.card) (hf : bounded f) (d : Vec n) :
    V s.card - W f = 2*u s.card*voteCost f s d -
      W (fun x => f x - sg (block s d x)) := by
  have he (i : Fin n) :
      coeff (fun x => f x - sg (block s d x)) i ^ 2 =
      coeff f i ^ 2 + u s.card^2 * voteRow s d i ^ 2 -
        2*u s.card*(voteRow s d i*coeff f i) := by
    rw [show coeff (fun x => f x - sg (block s d x)) i =
        coeff f i - coeff (fun x => sg (block s d x)) i by simp [coeff,sub_mul,E_sub],
      vote_coeff ho]
    ring
  rw [V_formula,voteCost_dot ho hf,W,W,normSq,normSq]
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← normSq,← normSq,vote_norm]
  ring

theorem voteCost_project (ho : Odd s.card) (hw : 0 < W f) (hf : bounded f) :
    u s.card*voteCost f s (direction f) =
      V s.card - √(W f) * (mass s (direction f) * u s.card) := by
  have he (i : Fin n) :
      voteRow s (direction f) i*coeff f i =
        √(W f)*(if i ∈ s then |direction f i| else 0) := by
    by_cases hi : i ∈ s
    · rw [voteRow,if_pos hi,if_pos hi,← sg_mul,mul_left_comm]
      unfold direction
      field_simp
    simp [voteRow,hi]
  rw [voteCost_dot ho hf,V_formula]
  simp_rw [he]
  rw [← mul_sum,sum_ite_mem,univ_inter,mass]
  ring

theorem Near.voteCost_bound (hw : 0 < W f) (hn : Near (direction f) s h) (hf : bounded f) :
    2*u s.card*voteCost f s (direction f) ≤ 3*(V s.card-W f) := by
  obtain ⟨ha,he⟩ := normalize hw
  have h₁ := (finite_stability ha hn hf).1
  rw [he] at h₁
  have hz : 0 ≤ E (fun x => |f x - sg (block s (direction f) x)|) := by unfold E; positivity
  have h₂ : 2*√(W f) ≤ M s.card + mass s (direction f) * u s.card := by
    linarith only [h₁,mul_nonneg hn.pos.le hz]
  rw [mul_assoc,voteCost_project hn.odd hw hf,V]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (W f)),sq_nonneg (M s.card-√(W f)),
    sq_sqrt hw.le]

theorem V_next_loss (ho : Odd k) : V k - V (k+2) = (k:ℝ)*u k^2/((k:ℝ)+1)^2 := by
  rw [eq_div_iff (by positivity),← V_formula]
  linarith only [V_step ho]

theorem V_next_bound (ho : Odd k) : (k:ℝ)*(V k - V (k+2)) < u k^2 := by
  rw [V_next_loss ho,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have hu := sq_pos_of_pos (u_pos ho.pos)
  linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hu.le]

end SmallCaps

