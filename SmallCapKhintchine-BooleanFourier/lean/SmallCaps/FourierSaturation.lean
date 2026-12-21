import SmallCaps.CapLimit

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

theorem find_Finterval (ho : Odd m) (ht : 0 < θ) (hm : θ < u m) :
    ∃ j, m ≤ j ∧ Odd j ∧ Finterval j θ := by
  by_contra hf
  have hi (l : ℕ) : θ < u (m+2*l) := by
    induction l with
    | zero => simpa only [mul_zero,add_zero] using hm
    | succ l ih =>
      rw [show m+2*l.succ=m+2*l+2 by omega]
      by_contra! h
      exact hf ⟨_,by omega,odd_shift ho l,h,ih⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (1/θ^2)
  let k := m+2*l
  have hk := odd_shift ho l
  have hl' : 1/θ^2 < (k:ℝ) := hl.trans_le (Nat.cast_le.mpr (show l ≤ k by unfold k; omega))
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<θ^2)] at hl'
  have hM : M k ≤ 1 := (M_antitone_odd odd_one hk hk.pos).trans (by norm_num [M,u])
  have hh := pow_le_pow_left₀ (M_pos hk.pos).le hM 2
  rw [M,mul_pow,sq_sqrt (by positivity)] at hh
  have hu : θ < u k := hi l
  linarith only [hh,hl',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu.le 2)
    (Nat.cast_nonneg (α:=ℝ) k)]

theorem F_uniform_error (ht : 0 < θ) (hl : θ < u 28001) :
    |sSup (Fset θ)-(c₀^2+θ^2/2)| ≤ 36*θ^4 := by
  obtain ⟨j,hj,ho,hh⟩ := find_Finterval (m:=28001) ⟨14000,rfl⟩ ht hl
  rw [c₀,sq_sqrt (by positivity)]
  exact (explicit_errors ho (by omega)).2 _ hh

theorem F_limit (ht : Tendsto θₙ F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < θₙ i) :
    Tendsto (fun i => (sSup (Fset (θₙ i))-c₀^2)/θₙ i^2) F (𝓝 (1/2)) := by
  have hl := (ht.pow 2).const_mul 36
  rw [zero_pow (by decide : 2≠0),mul_zero] at hl
  have hb : ∀ᶠ i in F,
      |(sSup (Fset (θₙ i))-c₀^2)/θₙ i^2-1/2| ≤ 36*θₙ i^2 := by
    filter_upwards [hp,ht.eventually (gt_mem_nhds (u_pos (k:=28001) (by decide)))] with i hi hh
    have hx := abs_le.mp (F_uniform_error hi hh)
    apply abs_le.mpr
    constructor <;> field_simp <;> linarith only [hx.1,hx.2]
  have h1 := hl.const_sub (1/2)
  have h2 := hl.const_add (1/2)
  rw [sub_zero] at h1
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (hb.mono fun _ h => by linarith only [(abs_le.mp h).1])
    (hb.mono fun _ h => by linarith only [(abs_le.mp h).2])

theorem F_near_limit (ht : Tendsto θₙ F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < θₙ i)
    (he : Tendsto (fun i => (sSup (Fset (θₙ i))-yₙ i)/θₙ i^2) F (𝓝 0)) :
    Tendsto yₙ F (𝓝 (c₀^2)) ∧
    Tendsto (fun i => normalizedError (√(yₙ i))/(θₙ i/√(yₙ i))^2) F (𝓝 1) := by
  have hu : Tendsto (fun i => (yₙ i-c₀^2)/θₙ i^2) F (𝓝 (1/2)) := by
    have hh := (F_limit ht hp).sub he
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with i
    ring
  have hy : Tendsto yₙ F (𝓝 (c₀^2)) := by
    have hh := (hu.mul (ht.pow 2)).add_const (c₀^2)
    rw [zero_pow (by decide : 2≠0),mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards [hp] with i hi
    rw [div_mul_cancel₀ _ (by positivity : θₙ i^2≠0),sub_add_cancel]
  have hc := c_bounds.2.2
  refine ⟨hy,?_⟩
  have hr := hy.sqrt
  rw [sqrt_sq hc.le] at hr
  have hz := (((hu.const_mul 4).mul hy).div ((hr.add_const c₀).const_mul c₀) (by positivity))
  rw [show 4*(1/2)*c₀^2/(c₀*(c₀+c₀))=1 by field_simp; ring] at hz
  apply hz.congr'
  filter_upwards [hp,hy.eventually (lt_mem_nhds (by positivity : 0 < c₀^2))] with i hi hh
  simp only [Pi.div_apply]
  change _=4*(√(yₙ i)/c₀-1)/(θₙ i/√(yₙ i))^2
  rw [div_pow,sq_sqrt hh.le]
  field_simp
  linarith only [sq_sqrt hh.le]


/-- The coefficient cap is imposed before projecting to a unit row.
The conclusion allows unbounded finite dimensions and non-Boolean f. -/
theorem majority_stability (ht : Tendsto θₙ F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < θₙ i)
    (hf : ∀ᶠ i in F, bounded (fₙ i) ∧ cap (coeff (fₙ i)) (θₙ i))
    (he : Tendsto (fun i => (sSup (Fset (θₙ i))-W (fₙ i))/θₙ i^2) F (𝓝 0)) :
    ∃ (k : ι → ℕ) (g : (i : ι) → Cube (N i) → ℝ),
      (∀ᶠ i in F, Odd (k i) ∧ majority (k i) (g i)) ∧
      Tendsto (fun i => k i*θₙ i^2) F (𝓝 (c₀^2)) ∧
      Tendsto (fun i => E (fun x => |fₙ i x-g i x|)/θₙ i) F (𝓝 0) := by
  obtain ⟨hw,hs⟩ := F_near_limit (yₙ:=fun i => W (fₙ i)) ht hp he
  have hc := c_bounds.2.2
  have hw' : ∀ᶠ i in F, 0 < W (fₙ i) :=
    hw.eventually (lt_mem_nhds (by positivity : 0 < c₀^2))
  let d := fun i => direction (fₙ i)
  let b := fun i => θₙ i/√(W (fₙ i))
  have hr := hw.sqrt
  rw [sqrt_sq hc.le] at hr
  have hb : Tendsto b F (𝓝 0) := by
    have hh := ht.div hr hc.ne'
    rw [zero_div] at hh
    exact hh
  have ha : ∀ᶠ i in F, unitCap (d i) (b i) ∧ bounded (fₙ i) := by
    filter_upwards [hf,hw'] with i hi hh
    refine ⟨⟨(normalize hh).1,fun j => ?_⟩,hi.1⟩
    rw [show d i j=coeff (fₙ i) j/√(W (fₙ i)) from rfl,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hi.2 j) (sqrt_nonneg _)
  have hz : Tendsto (fun i => normalizedError (E fun x => fₙ i x*lin (d i) x)/b i^2)
      F (𝓝 1) := by
    apply hs.congr'
    filter_upwards [hw'] with i hi
    unfold d
    rw [(normalize hi).2]
  obtain ⟨hl,hd⟩ := linear_test_limit hb ha hz
  refine ⟨fun i => (capBlock (d i) (b i)).card, fun i => capVote (d i) (b i),?_,?_,?_⟩
  · filter_upwards [hl.localize] with i hi
    exact ⟨hi.1,block_majority _ _ hi.1⟩
  · have hh := hl.size.mul hw
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [hw'] with i hi
    simp only [b,div_pow,sq_sqrt hi.le]
    field_simp
  have hh := hd.div hr hc.ne'
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [hw',hp] with i hi hh'
  simp only [Pi.div_apply,b]
  field_simp

end SmallCaps

