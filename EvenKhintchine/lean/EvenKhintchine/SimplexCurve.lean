import EvenKhintchine.SimplexSign

noncomputable section
namespace EK.Simplex
open Real Finset Set Cube
variable {n : ℕ} {i j : Fin n} {p t w : ℝ} {a : Fin n → ℝ}

def raw (i j : Fin n) (t : ℝ) :=
  triple i j (-(1+alpha n*t)) (1-alpha n*t) ((1-alpha n)*t)

def curve (i j : Fin n) (t : ℝ) (k : Fin n) :=
  raw i j t k/√(den (alpha n) t)

theorem raw_sum (hn : 3 ≤ n) (hij : i ≠ j) (t : ℝ) : ∑ k,raw i j t k = 0 := by
  rw [raw,triple_sum hij _ _ _ (fun x => x)]
  linarith only [congrArg (fun z => z*t) (alpha_rel hn)]

theorem raw_energy (hn : 3 ≤ n) (hij : i ≠ j) (t : ℝ) :
    energy (raw i j t) = den (alpha n) t := by
  rw [energy,raw,triple_sum hij _ _ _ (fun x => x^2),den]
  linarith only [congrArg (fun z => z*(1-alpha n)*t^2) (alpha_rel hn)]

theorem curve_unit (hn : 3 ≤ n) (hij : i ≠ j) (t : ℝ) : Feasible (curve i j t) := by
  have hd := den_pos (alpha_mem hn).1.le t
  unfold curve
  constructor
  · rw [← sum_div,raw_sum hn hij,zero_div]
  · rw [energy]
    simp only [div_pow,sq_sqrt hd.le,← sum_div]
    exact (div_eq_iff hd.ne').mpr (by rw [one_mul];exact raw_energy hn hij t)

theorem curve_power (hn : 3 ≤ n) (hij : i ≠ j)
    (ht : t ∈ Icc (0:ℝ) 1) : powerSum p (curve i j t) = path (alpha n) p t := by
  have ha := alpha_mem hn
  have hd := den_pos ha.1.le t
  have h0 := sub_pos.mpr ha.2
  have ht' := ht.1
  have h1 := ha.1
  have he : (√(den (alpha n) t))^p = den (alpha n) t ^ (p/2) := by
    rw [sqrt_eq_rpow,← rpow_mul hd.le,show (1:ℝ)/2*p=p/2 by ring]
  simp only [curve,powerSum,abs_div,abs_of_nonneg (sqrt_nonneg _),
    div_rpow (abs_nonneg _) (sqrt_nonneg _),← sum_div,he,path]
  congr 1
  rw [raw,triple_sum hij _ _ _ (fun x => |x|^p),abs_neg,abs_of_pos (by positivity : 0 < 1+alpha n*t),
    abs_of_pos (right_pos ha ht.2),abs_of_nonneg (by positivity : 0 ≤ (1-alpha n)*t),
    mul_rpow h0.le ht',top]
  have hh : (1-alpha n)^p = (1-alpha n)*(1-alpha n)^(p-1) := by
    rw [rpow_sub_one h0.ne',mul_div_cancel₀ _ h0.ne']
  rw [hh,← mul_assoc,← mul_assoc,alpha_rel hn]

theorem Form.sum (h : Form a i j w) (hf : Feasible a) :
    a i+a j+((n:ℝ)-2)*w=0 := by
  have hh := hf.1
  rw [h.triple_eq,triple_sum h.distinct _ _ _ (fun x => x)] at hh
  exact hh

theorem Form.curve_eq (hn : 3 ≤ n) (h : Form a i j w) (ha : Feasible a) (hw : 0 ≤ w) :
    ∃ t ∈ Icc (0:ℝ) 1, a = curve i j t := by
  let z := (a j-a i)/2
  let t := (n:ℝ)*w/(2*z)
  have hz : 0 < z := half_pos (sub_pos.mpr h.1)
  have hn' : (0:ℝ) < n := by positivity
  have h1 := h.sum ha
  have h2 : t ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2*z)).mpr
    unfold z;linarith [h.2.2.1]
  have h3 : z * (alpha n*t) = ((n:ℝ)-2)*w/2 := by
    unfold alpha t
    field_simp
  have h4 : z*t = (n:ℝ)*w/2 := by unfold t;field_simp
  have hh (k : Fin n) : a k = z * raw i j t k := by
    have h5 : 2*z=a j-a i := by unfold z;ring
    unfold raw triple
    split
    · next hk => rw [hk];linarith only [h1,h3,h5]
    split
    · next hk => rw [hk];linarith only [h1,h3,h5]
    · next hi hj => rw [h.2.2.2 k hi hj];linarith only [h3,h4]
  have he : z^2 * den (alpha n) t = 1 := by
    rw [← raw_energy hn h.distinct,energy,mul_sum,← ha.2,energy]
    exact sum_congr rfl fun k _ => by rw [hh k,mul_pow]
  have he' : z * √(den (alpha n) t) = 1 := by
    rw [← sqrt_sq hz.le,← sqrt_mul (sq_nonneg z),he,sqrt_one]
  refine ⟨t,⟨by unfold t;positivity,h2⟩,?_⟩
  funext k
  have hd := den_pos (alpha_mem hn).1.le t
  rw [curve,eq_div_iff (by positivity),hh k]
  linarith only [congrArg (fun x => x*raw i j t k) he']

theorem Opt.curve_extreme (hn : 3 ≤ n) (hp : 2 < p) (ha : Opt p a) :
    (n=3 ∧ p=4) ∨
    ∃ i j : Fin n, i ≠ j ∧ ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ (a = curve i j t ∨ a = -curve i j t) := by
  obtain ⟨b,hb,i,j,w,hw,h⟩ := orient hn hp ha
  have hs : Opt p b := hb.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.neg)
  obtain ⟨t,ht,he⟩ := h.curve_eq hn hs.1 hw
  have hm (x) (hx : x ∈ Icc (0:ℝ) 1) : path (alpha n) p x ≤ path (alpha n) p t := by
    rw [← curve_power hn h.distinct hx,← curve_power hn h.distinct ht,← he]
    exact hs.2 _ (curve_unit hn h.distinct x)
  by_cases h0 : n=3 ∧ p=4
  · exact .inl h0
  refine .inr ⟨i,j,h.distinct,t,?_,?_⟩
  · exact (or_assoc.symm.mp (path_endpoint hn hp ht hm)).resolve_right h0
  · rw [← he];rcases hb with rfl|rfl <;> simp
end EK.Simplex
