import SmallCaps.Numerical

noncomputable section
namespace SmallCaps
open Finset Real

variable {n k : ℕ} {a : Vec n} {f : Cube n → ℝ}

/-! Endpoint comparison for all odd k, independent of the small-cap regime. -/

theorem contact_phase (ha : majorMean a ≤ moment a) (x : Cube n) :
    cos (lin a x * π) = -1 := by
  have h : ∀ x, 0 ≤ oddMajor (lin a x) - |lin a x| :=
    fun x => sub_nonneg.mpr (oddMajor_ge _)
  have he : E (fun x => oddMajor (lin a x) - |lin a x|) = 0 := by
    refine le_antisymm ?_ ((E_const n 0).symm.le.trans (E_le h))
    rw [E_sub]
    exact sub_nonpos.mpr ha
  have hh := oddMajor_bound (lin a x)
  rw [E_zero h he] at hh
  rw [mul_comm]
  by_contra hn
  have hp : 0 < 1 + cos (π * lin a x) := by
    linarith only [(neg_one_le_cos _).lt_of_ne (Ne.symm hn)]
  exact hh.not_gt (by positivity)

theorem contact_entries (hc : cap a 1) (ha : majorMean a ≤ moment a) (i : Fin n) :
    |a i| = 0 ∨ |a i| = 1 := by
  have h : cubeCos a π = -1 := by
    unfold cubeCos
    simp only [contact_phase ha,E_const]
  rw [cubeCos_prod] at h
  have hh := congrArg (fun x : ℝ => |x|) h
  simp only [abs_prod,abs_neg,abs_one] at hh
  rw [← mul_prod_erase _ _ (mem_univ i)] at hh
  have h₁ : 1 ≤ |cos (|a i| * π)| :=
    hh.ge.trans (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)))
  by_contra! hn
  have hp : 0 < |a i| * π := mul_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn.1)) pi_pos
  have hl := mul_lt_mul_of_pos_right ((hc i).lt_of_ne hn.2) pi_pos
  rw [one_mul] at hl
  apply h₁.not_gt
  rw [abs_lt]
  constructor
  · simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hl
  simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hl.le hp

theorem contact_flat {B : ℝ} (hb : 0 < B) (hc : cap a B)
    (hs : normSq (capScale a B) = k)
    (hg : majorMean (capScale a B) ≤ moment (capScale a B)) :
    ∃ s : Finset (Fin n), s.card = k ∧ ∀ i, |a i| = if i ∈ s then B else 0 := by
  let s := univ.filter (fun i => a i ≠ 0)
  have he : ∀ i, |capScale a B i| = if i ∈ s then 1 else 0 := by
    intro i
    split
    · rename_i hi
      exact (contact_entries (capScale_cap hc hb) hg i).resolve_left
        (abs_ne_zero.mpr (div_ne_zero (mem_filter.mp hi).2 hb.ne'))
    rename_i hi
    simp only [s,mem_filter,mem_univ,true_and,not_not] at hi
    simp [capScale,hi]
  refine ⟨s,?_,fun i => ?_⟩
  · unfold normSq at hs
    simp_rw [← sq_abs (capScale a B _),he] at hs
    simpa [ite_pow,sum_ite_mem] using hs
  have h := he i
  rw [capScale,abs_div,abs_of_pos hb,div_eq_iff hb.ne'] at h
  rw [h,ite_mul,one_mul,zero_mul]

theorem odd_block_upper (ho : Odd k) (hc : unitCap a (1/√(k:ℝ))) :
    moment a ≤ M k ∧ (M k ≤ moment a →
      flat k a ∧ ∀ x, lin a x ≠ 0) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
  let B := 1/√(k:ℝ)
  have hb : 0 < B := by unfold B; positivity
  have hs : normSq (capScale a B) = k := by
    unfold B
    rw [capScale_sq hc.1,div_pow,Real.sq_sqrt hk.le]
    field_simp
  have h := majorMean_compare (capScale_cap hc.2 hb) ho hs.le
  rw [hs,sub_self,zero_div,zero_mul,sub_zero] at h
  have hm : moment (capScale a B) ≤ majorMean (capScale a B) :=
    E_le fun _ => oddMajor_ge _
  have hv : B * ((k:ℝ)*u k) = M k := by
    unfold B M
    field_simp
    rw [Real.sq_sqrt hk.le]
  constructor
  · have hw := hm.trans h
    rw [capScale_moment _ hb, div_le_iff₀ hb,mul_comm,hv] at hw
    exact hw
  intro hge
  have hg : majorMean (capScale a B) ≤ moment (capScale a B) := by
    rw [capScale_moment _ hb,le_div_iff₀ hb,mul_comm]
    exact ((mul_le_mul_of_nonneg_left h hb.le).trans hv.le).trans hge
  refine ⟨contact_flat hb hc.2 hs hg, fun x hx => ?_⟩
  have he := contact_phase hg x
  have hz : lin (capScale a B) x = lin a x / B := by
    simp only [lin,capScale,div_mul_eq_mul_div,← sum_div]
  norm_num [hz,hx] at he

theorem odd_K (ho : Odd k) :
    IsGreatest (Kset (1/√(k:ℝ))) (M k) ∧
    ∀ {n : ℕ} (a : Vec n), unitCap a (1/√(k:ℝ)) → (moment a = M k ↔ flat k a) := by
  obtain ⟨a,ha,he,hc⟩ := canonical ho
  refine ⟨⟨⟨_,a,⟨ha,hc⟩,flatValue ho _ he⟩,?_⟩,fun a hu =>
    ⟨fun h => ((odd_block_upper ho hu).2 h.ge).1,flatValue ho a⟩⟩
  rintro _ ⟨n,a,ha,rfl⟩
  exact (odd_block_upper ho ha).1

theorem project_contact (hf : bounded f) (hw : 0 < W f)
    (he : moment (direction f) = √(W f)) (hn : ∀ x, lin (direction f) x ≠ 0) (x : Cube n) :
    f x = sg (lin (direction f) x) := by
  have h : ∀ y, 0 ≤ |lin (direction f) y| - f y * lin (direction f) y := by
    intro y
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf y)
  have hh := E_zero h (by rw [E_sub,(normalize hw).2]; exact sub_eq_zero.mpr he) x
  apply mul_right_cancel₀ (hn x)
  exact (sub_eq_zero.mp hh).symm.trans (sg_mul _).symm

theorem odd_weight (ho : Odd k) (hf : bounded f) (hc : cap (coeff f) (u k)) :
    W f ≤ V k ∧ (W f = V k ↔ majority k f) := by
  rcases lt_or_ge (W f) (V k) with h|h
  · exact ⟨h.le,⟨fun he => (h.ne he).elim,majorValue ho f⟩⟩
  have hk := M_pos ho.pos
  have hw : 0 < W f := (sq_pos_of_pos hk).trans_le h
  have hm : M k ≤ √(W f) := by
    rw [← sqrt_sq hk.le]
    exact sqrt_le_sqrt h
  have hcap : unitCap (direction f) (1/√(k:ℝ)) := by
    refine ⟨(normalize hw).1,fun i => ?_⟩
    rw [direction,abs_div,abs_of_pos (sqrt_pos.mpr hw)]
    apply (div_le_div_of_nonneg_right (hc i) (sqrt_nonneg (W f))).trans
    apply (div_le_div_of_nonneg_left (u_pos ho.pos).le hk hm).trans
    unfold M
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr ho.pos
    have hu := u_pos ho.pos
    exact le_of_eq (by field_simp)
  obtain ⟨hup,hlow⟩ := odd_block_upper ho hcap
  have hl := project hf hw
  have he := (hl.trans hup).antisymm hm
  have hv : W f = V k := by rw [V,← he,sq_sqrt hw.le]
  obtain ⟨hflat,hn⟩ := hlow (hm.trans hl)
  exact ⟨hv.le,⟨fun _ => ⟨direction f,hflat,
    project_contact hf hw ((hup.trans hm).antisymm hl) hn⟩,majorValue ho f⟩⟩

theorem odd_F (ho : Odd k) (S : Set ℝ) (hG : GoodSet (u k) ⊆ S) (hS : S ⊆ RelaxSet (u k)) :
    IsGreatest S (V k) := by
  refine ⟨hG (good_flat ho le_rfl),fun v hv => ?_⟩
  obtain ⟨n,f,hf,hc,rfl⟩ := hS hv
  exact (odd_weight ho hf hc).1

end SmallCaps
