import SmallCaps.RowUpper
import SmallCaps.OddEndpoint

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Switch

theorem base_projection (ho : Odd k) :
    (k:ℝ)*beta k (base k)*u k = M (k+2) := by
  have he : den k (base k) = (k:ℝ)+1 := end_scale k
  rw [M,beta,he]
  change _ = base k*u (k+2)
  field_simp
  linarith only [congrArg (fun z => base k*z) (u_step ho)]

theorem base_premium (ho : Odd k) :
    Kval k (base k) - M (k+2) = gain k (base k)/((k:ℝ)+1) := by
  have he : den k (base k) = (k:ℝ)+1 := end_scale k
  rw [← base_projection ho,Kval,gain,beta,he]
  ring

theorem base_gap (ho : Odd k) :
    M k - M (k+2) ≤ u k/(2*((k:ℝ)+1)*base k) := by
  have hu := u_pos ho.pos
  have hb := base_pos k
  have he : M (k+2)*((k:ℝ)+1) = base k*(k*u k) := by
    rw [M,mul_assoc,u_step ho,mul_comm (u k)]
    rfl
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hu
  have h₁ := V_step ho
  rw [V,V_formula k] at h₁
  have h₂ : M k^2 = k*u k^2 := V_formula k
  have h₃ : ((k:ℝ)+1)^2*(M k-M (k+2))*(2*M (k+2)) ≤ k*u k^2 := by
    linarith only [h₁,congrArg (fun x => x*((k:ℝ)+1)^2) h₂,
      mul_nonneg (sq_nonneg ((k:ℝ)+1)) (sq_nonneg (M k-M (k+2)))]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ho.pos : (0:ℝ)<k)
  linarith only [h₃, congrArg (fun z => z*((k:ℝ)+1)*(M k-M (k+2))) he]

def fraction (k : ℕ) := k/((k:ℝ)+1)*(base k^2/(base k^2+3))

theorem fraction_top : Tendsto fraction atTop (𝓝 1) := by
  have h := (fraction_one (tendsto_natCast_atTop_atTop (R:=ℝ)) 1).mul
    (fraction_one (square_infty base_top) 3)
  rw [one_mul] at h
  exact h

theorem premium_floor (ho : Odd k) :
    8*fraction k*rate k*(M k-M (k+2)) ≤ Kval k (base k)-M (k+2) := by
  have hp := ho.pos
  have hu := u_pos hp
  have hb := base_pos k
  have hφ := φ_pos (base k)
  have hf : 0 < fraction k := by unfold fraction; positivity
  have hr := rate_pos k
  apply (mul_le_mul_of_nonneg_left (base_gap ho) (by positivity :
    0 ≤ 8*fraction k*rate k)).trans
  rw [base_premium ho]
  apply le_trans _ (div_le_div_of_nonneg_right (gain_squeeze ho hb).1
    (by positivity : 0 ≤ (k:ℝ)+1))
  unfold fraction rate
  field_simp
  linarith only [u_step ho]

theorem lower_test (ho : Odd k) (hr : ε ≤ 1) (hk : 16-ε < 16*fraction k) :
    rowRate k (-ε)*(M k-Kval k (base k)) < 2*(M k-M (k+2)) := by
  have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk (rate_pos k))
    (sub_pos.mpr (M_step ho))
  have hb : M (k+2) < Kval k (base k) := K_end ho
  have hn : 0 < (16-ε)*rate k := mul_pos (by linarith) (rate_pos k)
  unfold rowRate
  linarith only [premium_floor ho,h,mul_lt_mul_of_pos_left hb hn]

theorem hybrid_distance (ho : Odd k) (hc : cap d (beta k (base k)))
    (hs : s.card=k) :
    2*(M k-M (k+2)) ≤ M k*flatDistanceSq d s := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
  have hu := u_pos ho.pos
  have hm : mass s d ≤ k*beta k (base k) := by
    have h := sum_le_sum (s:=s) (fun i _ => hc i)
    simpa only [mass,sum_const,nsmul_eq_mul,hs] using h
  have h : M k*(mass s d/√(k:ℝ)) = mass s d*u k := by rw [M]; field_simp
  rw [flatDistanceSq,hs,← base_projection ho]
  linarith only [h,mul_le_mul_of_nonneg_right hm hu.le]


/-- The prescribed hybrid works for all sufficiently long tails. -/
theorem row_family_at (ho : Odd k) (hr : ε ≤ 1)
    (hk : 16-ε < 16*fraction k) :
    let b := beta k (base k)
    ∀ᶠ n : ℕ in atTop,
      let d := hybrid k n b (√(1-k*b^2))
      unitCap d (1/√(k:ℝ)) ∧ M (k+2)<moment d ∧ moment d < M k ∧
        ∀ s : Finset (Fin (k+n)), s.card=k →
          rowRate k (-ε)*(M k-moment d) < M k*flatDistanceSq d s := by
  intro b
  have hb : 0 < b := beta_pos k (base_pos k)
  have hbh : b < 1/√(k:ℝ) := beta_high ho (base_pos k)
  have hb1 : (k:ℝ)*b^2 < 1 := by
    have h : 0 < 1-k*b^2 := by
      unfold b
      rw [beta_noise]
      exact one_div_pos.mpr (sq_pos_of_pos (den_pos _ _))
    linarith
  let a := fun n => hybrid k n b (√(1-k*b^2))
  have hlim : Tendsto (fun n => moment (a n)) atTop (𝓝 (Kval k (base k))) := by
    rw [← G_beta k (base_pos k)]
    exact hybrid_limit k b _
  have ht := (hlim.const_sub (M k)).const_mul (rowRate k (-ε))
  filter_upwards [hybrid_feasible hb hb1,
    hlim.eventually_const_lt (show M (k+2)<Kval k (base k) from K_end ho),
    ht.eventually_lt_const (lower_test ho hr hk)] with n hc hx hq
  have hunit : unitCap (a n) (1/√(k:ℝ)) := ⟨hc.1,fun i => (hc.2 i).trans hbh.le⟩
  refine ⟨hunit,hx,?_,fun s hs => hq.trans_le (hybrid_distance ho hc.2 hs)⟩
  by_contra! h
  obtain ⟨s,hs,he⟩ := ((odd_block_upper ho hunit).2 h).1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by rw [hs]; exact ho.pos)
  exact hbh.not_ge (((he i).trans (if_pos hi)).symm.le.trans (hc.2 i))

theorem row_example_at (ho : Odd k) (hr : ε ≤ 1)
    (hk : 16-ε < 16*fraction k) :
    ∃ (n : ℕ) (d : Vec n), unitCap d (1/√(k:ℝ)) ∧ M (k+2)<moment d ∧ moment d < M k ∧
      ∀ s : Finset (Fin n), s.card=k → rowRate k (-ε)*(M k-moment d) < M k*flatDistanceSq d s := by
  obtain ⟨n,hn⟩ := (row_family_at ho hr hk).exists
  exact ⟨k+n,_,hn⟩

theorem sharp_width_K_lower (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Odd m → Kinterval m (1/√(↑(m+2:ℕ):ℝ)) ∧
    ∃ (n : ℕ) (d : Vec n), unitCap d (1/√(↑(m+2:ℕ):ℝ)) ∧
      max (M (m+4)) (G m (1/√(↑(m+2:ℕ):ℝ))) < moment d ∧ moment d < M (m+2) ∧
      ∀ s : Finset (Fin n), s.card=m+2 →
        rowRate (m+2) (-ε)*(M (m+2)-moment d)<M (m+2)*flatDistanceSq d s := by
  let η := min ε 1
  have hη : 0 < η := lt_min he one_pos
  have hl : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m+2 by omega) tendsto_id
  have hh := (fraction_top.comp hl).const_mul 16
  rw [mul_one] at hh
  filter_upwards [hh.eventually_const_lt (sub_lt_self _ hη),eventually_ge_atTop 56000]
    with m hf hm ho
  obtain ⟨n,d,hc,hx,hy,hr⟩ := row_example_at (odd_shift ho 1) (min_le_right ε 1) hf
  rw [max_eq_left (outside_lower_K ho hm).le]
  refine ⟨lower_Kinterval ho,n,d,hc,hx,hy,fun s hs =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hy.le)) (hr s hs)⟩
  unfold rowRate
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (neg_le_neg (min_le_left ε 1))) (rate_pos _).le)

end SmallCaps.RowSharp

