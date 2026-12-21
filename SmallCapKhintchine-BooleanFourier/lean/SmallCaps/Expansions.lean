import SmallCaps.Envelope

noncomputable section
namespace SmallCaps
open Real Finset
variable {n m : ℕ} {b θ : ℝ}

theorem moment_band (ho : Odd m) (hl : Locate m) (a : Vec n)
    (ha : normSq a = 1) (hc : cap a (u m / M (m+2))) : moment a ≤ M m := by
  rcases le_total (moment a) (M (m+2)) with h|h
  · exact h.trans (M_step ho).le
  obtain ⟨s,k,r,ht,hk⟩ := hl a ha hc h
  have he := tested ht (f := fun x => sg (lin a x)) (fun _ => sg_bound _)
  simp only [sg_mul] at he
  have hz : 0 ≤ E (fun x => |sg (lin a x) - sg (block s a x)|) := by unfold E; positivity
  have hm : mass s a ≤ √(k:ℝ) := by
    rw [← ht.card]
    exact Real.le_sqrt_of_sq_le (active_norm s ha)
  have hu : mass s a * u k ≤ M k := mul_le_mul_of_nonneg_right hm (u_pos ht.odd.pos).le
  have hd : M k ≤ M m := by
    rcases hk with rfl|hk
    · exact le_rfl
    exact (M_strict ho ht.odd (by omega)).le
  unfold moment
  linarith only [he,mul_nonneg ht.hh.le hz,hu,hd]

theorem K_band (ho : Odd m) (hl : Locate m) (hb : Kinterval m b) :
    M (m+2) ≤ sSup (Kset b) ∧ sSup (Kset b) ≤ M m := by
  have hu : M m ∈ upperBounds (Kset b) := by
    rintro _ ⟨n,a,ha,rfl⟩
    exact moment_band ho hl a ha.1 (fun i => (ha.2 i).trans (common_cap ho hb))
  have hp := flatExists ho hb
  exact ⟨le_csSup ⟨_,hu⟩ hp,csSup_le ⟨_,hp⟩ hu⟩

theorem F_band (ho : Odd m) (hl : Locate m) (hb : Finterval m θ) :
    V (m+2) ≤ sSup (Fset θ) ∧ sSup (Fset θ) ≤ V m := by
  have hu : V m ∈ upperBounds (Fset θ) := by
    rintro _ ⟨n,f,hf,hc,rfl⟩
    have hn := M_pos (show 0 < m+2 by omega)
    rcases le_total (W f) (V (m+2)) with h|h
    · exact h.trans ((sq_le_sq₀ hn.le (M_pos ho.pos).le).mpr (M_step ho).le)
    have hw : 0 < W f := lt_of_lt_of_le (sq_pos_of_pos hn) h
    have hc' : cap (direction f) (u m / M (m+2)) := by
      intro i
      rw [direction,abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact (div_le_div_of_nonneg_right ((hc i).trans hb.2.le) (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (u_pos ho.pos).le hn (le_sqrt_of_sq_le h))
    have he := (project (fun x => (hf x).le) hw).trans (moment_band ho hl _ (normalize hw).1 hc')
    exact (sqrt_le_iff.mp he).2
  have hp := majorExists ho hb
  exact ⟨le_csSup ⟨_,hu⟩ hp,csSup_le ⟨_,hp⟩ hu⟩

def c₀ := √(2/Real.pi)

theorem c_bounds : 1/2 ≤ c₀^2 ∧ c₀ ≤ 1 ∧ 0 < c₀ := by
  have hp := Real.pi_pos
  refine ⟨?_,?_,by unfold c₀; positivity⟩
  · rw [c₀,sq_sqrt (by positivity)]
    exact (le_div_iff₀ hp).mpr (by linarith [Real.pi_le_four])
  · rw [c₀,sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith [Real.two_le_pi])⟩

theorem reciprocal_gap (ho : Odd m) :
    let p := 1/(m:ℝ)
    let q := 1/((m:ℝ)+2)
    q ≤ p ∧ p ≤ 3*q ∧ p-q ≤ 2*p^2 ∧ q^2 ≤ p^2 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast ho.pos
  have h : 1/((m:ℝ)+2) ≤ 1/(m:ℝ) := by gcongr; linarith
  exact ⟨h,by field_simp; linarith,by field_simp; linarith,
    pow_le_pow_left₀ (by positivity) h _⟩

theorem V_enclosure (ho : Odd m) :
    let p := 1/(m:ℝ)
    c₀^2*(1+p/2) ≤ V m ∧ V m ≤ c₀^2*(1+p/2+p^2) ∧
      c₀^2*p ≤ u m^2 ∧ u m^2 ≤ c₀^2*(p+2*p^2) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast ho.pos
  let p := 1/(m:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by unfold p; exact (div_le_iff₀ hm).mpr (by linarith)
  have hc := c_bounds.2.2
  have h1 : c₀*(1+p/4) ≤ M m := by
    have h := (walk_enclosure ho).1
    unfold lowWalk at h
    rwa [show 1/4/(m:ℝ) = p/4 by unfold p; ring] at h
  have h2 : M m ≤ c₀*(1+p/4+p^2/16) := by
    have h := (walk_enclosure ho).2
    unfold highWalk at h
    rwa [show 1/4/(m:ℝ) = p/4 by unfold p; ring,
      show 1/16/(m:ℝ)^2 = p^2/16 by unfold p; ring] at h
  have hl : c₀^2*(1+p/2) ≤ V m := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h1 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p]) (sq_nonneg _)
  have hu : V m ≤ c₀^2*(1+p/2+p^2) := by
    apply le_trans (pow_le_pow_left₀ (M_pos ho.pos).le h2 2)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h3 : p^3 ≤ p^2 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hp' (sq_nonneg p)
    have h4 : p^4 ≤ p^3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hp' (pow_nonneg hp 3)
    linarith only [h3,h4,sq_nonneg p]
  have he : u m ^ 2 = V m*p := by rw [V_formula]; unfold p; field_simp
  refine ⟨hl,hu,?_⟩
  rw [he]
  constructor
  · exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (sq_nonneg _) (show 1 ≤ 1+p/2 by linarith)).trans hl) hp
  apply le_trans (mul_le_mul_of_nonneg_right hu hp)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hp' (sq_nonneg p),sq_nonneg p]

theorem F_error (ho : Odd m) (hl : Locate m) (hb : Finterval m θ) :
    |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4 := by
  obtain ⟨hL,hU⟩ := F_band ho hl hb
  obtain ⟨_,hv,_,hu⟩ := V_enclosure ho
  obtain ⟨hv',_,hu',_⟩ := V_enclosure (odd_two ho)
  push_cast at hv' hu'
  obtain ⟨_,hm,hg,hs⟩ := reciprocal_gap ho
  have hth := hu'.trans (pow_le_pow_left₀ (u_pos (by omega : 0 < m+2)).le hb.1 2)
  have hth' := (pow_le_pow_left₀ ((u_pos (by omega : 0 < m+2)).le.trans hb.1) hb.2.le 2).trans hu
  let p := 1/(m:ℝ)
  let q := 1/((m:ℝ)+2)
  have h1 : c₀^2*p^2 ≤ 18*θ^4 := by
    have h2 := pow_le_pow_left₀ (by positivity) hth 2
    have h3 := pow_le_pow_left₀ (by positivity) hm 2
    have h4 := mul_le_mul_of_nonneg_right c_bounds.1 (show 0 ≤ c₀^2*q^2 by positivity)
    unfold p
    unfold q at h4
    linarith only [h2,h4,mul_le_mul_of_nonneg_left h3 (sq_nonneg c₀)]
  unfold p at h1
  rw [← sq_sqrt (by positivity : 0 ≤ 2/Real.pi),← c₀,abs_le]
  have hgap := mul_le_mul_of_nonneg_left hg (sq_nonneg c₀)
  constructor
  · linarith only [hgap,hv',hL,hth',h1]
  linarith only [hgap,hv,hU,hth,h1]

theorem K_error (ho : Odd m) (hl : Locate m) (hb : Kinterval m b) :
    |sSup (Kset b) - c₀*(1+b^2/4)| ≤ 9*b^4 := by
  obtain ⟨hL,hU⟩ := K_band ho hl hb
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hv := (walk_enclosure ho).2
  have hv' := (walk_enclosure (odd_two ho)).1
  unfold highWalk at hv
  unfold lowWalk at hv'
  push_cast at hv'
  obtain ⟨_,hp,hg,_⟩ := reciprocal_gap ho
  have hth := pow_le_pow_left₀ (by positivity) hb.1 2
  have hth' := pow_le_pow_left₀ ((by positivity : 0 ≤ 1/√((m+2:ℕ):ℝ)).trans hb.1) hb.2.le 2
  rw [div_pow,one_pow,sq_sqrt (by positivity)] at hth hth'
  push_cast at hth
  have h1 := pow_le_pow_left₀ (by positivity) (hp.trans (mul_le_mul_of_nonneg_left hth (by norm_num))) 2
  have h2 := mul_le_mul_of_nonneg_right c_bounds.2.1 (sq_nonneg (1/(m:ℝ)))
  have h3 := mul_le_mul_of_nonneg_left hg c_bounds.2.2.le
  rw [show 1/4/(m:ℝ) = 1/(m:ℝ)/4 by ring,show 1/16/(m:ℝ)^2 = (1/(m:ℝ))^2/16 by ring,← c₀] at hv
  rw [show 1/4/((m:ℝ)+2) = 1/((m:ℝ)+2)/4 by ring,← c₀] at hv'
  rw [abs_le]
  constructor
  · linarith only [hL,hv',h1,h2,h3,mul_le_mul_of_nonneg_left hth' c_bounds.2.2.le,sq_nonneg (1/(m:ℝ))]
  linarith only [hU,hv,h1,h2,h3,mul_le_mul_of_nonneg_left hth c_bounds.2.2.le,sq_nonneg (1/(m:ℝ))]

/-- The local rigidity input alone gives both fourth-order error bounds. -/
theorem expansions_of_rigidity (hr : Rigidity) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m →
      (∀ b, Kinterval m b →
        |sSup (Kset b) - √(2/Real.pi)*(1+b^2/4)| ≤ 9*b^4) ∧
      (∀ θ, Finterval m θ →
        |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) := by
  obtain ⟨m₀,h⟩ := locate_of_rigidity hr
  exact ⟨m₀,fun m hm ho => ⟨fun _ => K_error ho (h m hm ho), fun _ => F_error ho (h m hm ho)⟩⟩

/-- Explicit errors over both intervals. This does not use YuComparison. -/
theorem expansions (hep : PositiveEndpoint) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m →
      (∀ b, Kinterval m b →
        |sSup (Kset b) - √(2/Real.pi)*(1+b^2/4)| ≤ 9*b^4) ∧
      (∀ θ, Finterval m θ →
        |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) :=
  expansions_of_rigidity (rigidity_of_endpoint hep)

end SmallCaps
