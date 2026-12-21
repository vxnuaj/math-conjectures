import SmallCaps.HighScore

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

def threeEnd := (8*M 3+3)/13
def side (b : ℝ) := √(1-b^2)

theorem start_lo (hb : Kinterval 1 b) : 1/2 ≤ b := by
  apply le_trans _ hb.1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity)]
  norm_num

theorem side_pos (hb : Kinterval 1 b) : 0 < side b := by
  have hl := start_lo hb
  have hu : b < 1 := by simpa using hb.2
  exact sqrt_pos_of_pos (by nlinarith)

theorem side_sq (hb : Kinterval 1 b) : b^2+side b^2=1 := by
  have hp : 0 < √(1-b^2) := side_pos hb
  rw [side,sq_sqrt (sqrt_pos.mp hp).le];ring

theorem three_end_bounds : 1/√2 < threeEnd ∧ threeEnd < M 3 := by
  have hl : 17/20 < M 3 := by
    apply lt_of_pow_lt_pow_left₀ 2 three_pos.le
    rw [three_mass]
    norm_num
  have hs : 1/√2 < (3:ℝ)/4 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity),div_pow,sq_sqrt (by norm_num)]
    norm_num
  unfold threeEnd
  constructor <;> linarith

theorem plateau_poly (hb : Kinterval 1 b) (he : b ≤ threeEnd) :
    13*b^2+3 ≤ 16*b*M 3 := by
  have ht : M 3 < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [three_mass]
    norm_num
  unfold threeEnd at he
  linarith only [three_mass,mul_nonneg (show 0 ≤ 8*M 3+3-13*b by linarith only [he])
    (show 0 ≤ 13*b-8*M 3+3 by linarith only [ht,start_lo hb])]

theorem plateau_K (hb : Kinterval 1 b) (he : b ≤ threeEnd) :
    IsGreatest (Kset b) (M 3) ∧ ∀ {n : ℕ} (d : Vec n), unitCap d b →
      (moment d=M 3 ↔ flat 3 d) := by
  have hl : 0 < b := by linarith only [start_lo hb]
  have hh {l : ℕ} {a : Vec l} (ha : unitCap a b) (hv : M 3 ≤ moment a) : flat 3 a := by
    by_contra hn
    have hc := (surface ha hl (side_pos hb) (side_sq hb) hv
      (he.trans_lt (three_end_bounds.2.trans_le hv)) hn).1
    linarith only [hc,plateau_poly hb he,mul_le_mul_of_nonneg_left hv hl.le]
  refine ⟨⟨flatExists (by decide : Odd 1) hb,?_⟩,
    fun _ hd => ⟨fun h => hh hd h.ge,flatValue (by decide) _⟩⟩
  rintro _ ⟨l,a,ha,rfl⟩
  exact le_of_not_gt fun ht => ht.ne (flatValue (by decide) _ (hh ha ht.le)).symm

def pinned (b r : ℝ) (w : Vec n) : Vec (n+1) :=
  Fin.append (fun i => r*w i) (fun _ => b)

theorem pinned_lin (b r : ℝ) (w : Vec n) (x : Cube n) (y : Cube 1) :
    lin (pinned b r w) (Fin.append x y) = r*lin w x+b*X y 0 := by
  rw [lin,Fin.sum_univ_add]
  simp only [pinned,X,lin,Fin.append_left,Fin.append_right,Fin.sum_univ_one,mul_sum,mul_assoc]

theorem pinned_moment (hb : 0 ≤ b) (hr : 0 ≤ t) (w : Vec n) :
    moment (pinned b t w)=envelope b t w := by
  rw [moment,split_cube,envelope]
  congr 1
  funext x
  simp_rw [pinned_lin]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [E_pair 0]
  have he (y : Cube 1) : |t*lin w x+b*X y 0| + |t*lin w x+b*X (flip 0 y) 0| =
      2*max b (t* |lin w x|) := by
    rw [X_flip,show t* |lin w x| =|t*lin w x| by rw [abs_mul,abs_of_nonneg hr]]
    rcases show X y 0=1 ∨ X y 0= -1 by unfold X;split <;> simp with h|h
    all_goals
      rw [h]
      simp only [abs_eq_max_neg,max_def]
      split_ifs <;> linarith
  simp_rw [he,E_const]

theorem feasible_pin (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) (hn : normSq w=1) :
    unitCap (pinned b (side b) w) b := by
  have ht := side_pos hb
  have hp : 0 < b := by linarith only [start_lo hb]
  have hv : side b ≤ b := by
    have hh := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow,sq_sqrt (by norm_num)] at hh
    exact le_of_sq_le_sq (by linarith only [hh,side_sq hb]) hp.le
  constructor
  · rw [normSq,Fin.sum_univ_add]
    simp only [pinned,Fin.append_left,Fin.append_right,Fin.sum_univ_one,mul_pow,← mul_sum]
    rw [← normSq,hn,mul_one,add_comm,side_sq hb]
  intro i
  induction i using Fin.addCases with
  | left j =>
    rw [pinned,Fin.append_left,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le (Grid.unit_coord hn.le j)).trans hv
  | right j => simp [pinned,abs_of_pos hp]


def firstSet (b : ℝ) : Set ℝ :=
  insert (M 3) {v | ∃ (n : ℕ) (w : Vec n), normSq w=1 ∧ v=envelope b (side b) w}

theorem first_subset (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) : firstSet b ⊆ Kset b := by
  rintro y (rfl | ⟨n,w,hn,rfl⟩)
  · exact flatExists (by decide : Odd 1) hb
  exact ⟨_,_,feasible_pin hb hl hn,pinned_moment
    (by linarith only [start_lo hb]) (side_pos hb).le w⟩

theorem first_upper (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) :
    upperBounds (Kset b) = upperBounds (firstSet b) := by
  have hp : 0 < b := by linarith only [start_lo hb]
  refine Set.Subset.antisymm ?_ ?_
  · intro y hx v hy
    exact hx (first_subset hb hl hy)
  intro z hz
  have hw : b ≤ z := by
    obtain ⟨w,hn,_⟩ := canonical (by decide : Odd 1)
    have hx : b ≤ envelope b (side b) w := by
      exact (E_const 1 b).symm.le.trans (E_le fun _ => le_max_left _ _)
    exact hx.trans (hz (Or.inr ⟨_,w,hn,rfl⟩))
  have hv : M 3 ≤ z := hz (Or.inl rfl)
  rintro _ ⟨n,d,hc,rfl⟩
  by_contra! hy
  have hne : ¬ flat 3 d := fun h => hy.not_ge ((flatValue (by decide) d h).le.trans hv)
  obtain ⟨w,hn,he,_⟩ := (surface hc hp (side_pos hb) (side_sq hb)
    (hv.trans hy.le) (hw.trans_lt hy) hne).2
  exact hy.not_ge (he.trans (hz (Or.inr ⟨_,w,hn,rfl⟩)))

theorem first_optimizer (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) (hc : unitCap d b)
    (hx : moment d ∈ upperBounds (Kset b)) :
    moment d ∈ firstSet b ∧ (flat 3 d ∨ ∃ i, |d i| = b) := by
  have hp : 0 < b := by linarith only [start_lo hb]
  have h₁ : M 3 ≤ moment d := hx (flatExists (by decide : Odd 1) hb)
  obtain ⟨z,hz,hmin⟩ := lower_K (by decide : Odd 1) hb (signed_gain hp (by simpa using hb.2))
  by_cases hh : flat 3 d
  · exact ⟨Or.inl (flatValue (by decide) d hh),Or.inl hh⟩
  obtain ⟨w,hn,he,ha⟩ := (surface hc hp (side_pos hb) (side_sq hb)
    h₁ (hmin.trans_le (hx hz)) hh).2
  have hm : envelope b (side b) w ∈ firstSet b := Or.inr ⟨_,w,hn,rfl⟩
  have heq := he.antisymm (hx (first_subset hb hl hm))
  exact ⟨heq.symm ▸ hm,Or.inr (ha heq)⟩

theorem first_signed (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) (z : ℝ) :
    (IsLUB (Kset b) z ↔ IsLUB (firstSet b) z) ∧
    (IsGreatest (Kset b) z ↔ IsGreatest (firstSet b) z) := by
  have he := first_upper hb hl
  constructor
  · unfold IsLUB
    rw [he]
  constructor
  · rintro ⟨⟨n,d,hc,rfl⟩,hz⟩
    exact ⟨(first_optimizer hb hl hc hz).1,he ▸ hz⟩
  rintro ⟨hz,hu⟩
  exact ⟨first_subset hb hl hz,he.symm ▸ hu⟩

end SmallCaps.Large

