import EvenKhintchine.DelLimit
import EvenKhintchine.Crossing

noncomputable section
namespace EK.Transition
open Filter Topology Set Real MeasureTheory
variable {m k : ℕ} {p q b : ℝ} {g : ℝ → ℝ}

def lengthE (k : ℕ) := 2*k+2
def lengthO (k : ℕ) := lengthE k+1
def Hbase (m : ℕ) := (dropped m 1).H
def Tbase (m : ℕ) (p : ℝ) := -(dropped m 1).tail 0 p
def candidate (m : ℕ) (p : ℝ) := Hbase m p - rate (m+1) p * Tbase m p
def ratio (k : ℕ) (p : ℝ) := log (Hbase (lengthE k) p) - log (Tbase (lengthE k) p)

theorem lengthE_top : Tendsto lengthE atTop atTop :=
  tendsto_atTop_mono (fun k : ℕ => show k ≤ 2*k+2 by omega) tendsto_id

theorem lengthO_top : Tendsto lengthO atTop atTop := add_top lengthE_top _

theorem even_E (k) : Even (lengthE k) := ⟨k+1,by unfold lengthE;omega⟩
theorem odd_O (k) : Odd (lengthO k) := ⟨k+1,by unfold lengthO lengthE;omega⟩

theorem Hbase_lip (hm : 4096 ≤ m) : Lip (Hbase m) (8000*major) :=
  drop_lip hm (by decide)

theorem Tbase_lip (hm : 4096 ≤ m) : Lip (Tbase m) (2*budget) := by
  intro p hp q hq
  unfold Tbase
  rw [neg_sub_neg,abs_sub_comm]
  exact drop_tail_lip hm (by decide : 1 ≤ 2) p hp q hq

theorem candidate_eq (hm : 0 < m) (hp : 2 < p) (hq : p < 3) :
    candidate m p = (↑(m+1:ℕ):ℝ)^2 * constant p *
      (moment (flat (m+1)) p - moment (flat m) p) := by
  rw [candidate,Hbase,Tbase,mul_neg,sub_neg_eq_add]
  exact Pattern.signed_score _ (by omega) (dropped_model hm 1) hp hq

theorem candidate_endpoint (hm : 4096 ≤ m) :
    candidate m 2 = (↑(m+1:ℕ):ℝ)^2 * ((entropy (flat (m+1)) - entropy (flat m))/2) := by
  have hh := (Hbase_lip hm).cont
  have ht := (Tbase_lip hm).cont
  have hr : Continuous (rate (m+1)) := by
    unfold rate;fun_prop (disch := positivity)
  have he : ContinuousOn (candidate m) (Icc (2:ℝ) 3) :=
    hh.sub (hr.continuousOn.mul ht)
  have hs := signed_endpoint (a:=flat (m+1)) (b:=flat m) (flat_unit (by omega)) (flat_unit (by omega))
  have hd : Tendsto (candidate m) (𝓝[>] 2) (𝓝 (candidate m 2)) := by
    apply (he 2 (by norm_num)).tendsto.mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (2:ℝ) < 3 by norm_num))] with p hp hq using ⟨le_of_lt hp,le_of_lt hq⟩
  apply tendsto_nhds_unique hd
  refine (hs.const_mul ((↑(m+1:ℕ):ℝ)^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (2:ℝ) < 3 by norm_num))] with p hp hq
  rw [candidate_eq (by omega) hp hq,(signed_integral (flat_unit (by omega)) (flat_unit (by omega))
    hp hq).2,mul_assoc]

theorem agrees_candidate (hm : 4096 ≤ m) (hp : p ∈ Ico (2:ℝ) 3) :
    ∃ t : ℝ, 0 < t ∧ difference m p = t * candidate m p := by
  by_cases h : p = 2
  · subst p
    refine ⟨2/(↑(m+1:ℕ):ℝ)^2,by positivity,?_⟩
    rw [difference,if_pos rfl,candidate_endpoint hm]
    field_simp
  have h2 := lt_of_le_of_ne hp.1 (Ne.symm h)
  have h3 := constant_pos h2 hp.2
  refine ⟨1/((↑(m+1:ℕ):ℝ)^2*constant p),by positivity,?_⟩
  rw [difference,if_neg h,candidate_eq (by omega) h2 hp.2,← mul_assoc,one_div,
    inv_mul_cancel₀ (by positivity),one_mul]

theorem log_lip {x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |log x - log y| ≤ |x-y| / b := by
  have hx' := hb.trans_le hx
  have hy' := hb.trans_le hy
  obtain ⟨t,ht,he⟩ := exp_between (log x) (log y)
  rw [exp_log hx',exp_log hy'] at he
  have ht' : b ≤ exp t := (log_le_iff_le_exp hb).mp
    ((le_min (log_le_log hb hx) (log_le_log hb hy)).trans ht.1)
  rw [he,abs_mul,abs_of_pos (exp_pos _),le_div_iff₀ hb]
  exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)

theorem Lip.log {C : ℝ} (h : Lip g C) (hb : 0 < b)
    (hl : ∀ p ∈ Icc (2:ℝ) 3, b ≤ g p) :
    Lip (fun p => Real.log (g p)) (C/b) := by
  intro p hp q hq
  rw [div_mul_eq_mul_div]
  exact (log_lip hb (hl p hp) (hl q hq)).trans (div_le_div_of_nonneg_right (h p hp q hq) hb.le)

theorem agrees_ratio (hk : 4096 ≤ lengthE k) (hp : p ∈ Ico (2:ℝ) 3)
    (hH : 0 < Hbase (lengthE k) p) (hT : 0 < Tbase (lengthE k) p) :
    ∃ c : ℝ, 0 < c ∧ difference (lengthE k) p = c * tilt k (ratio k) p := by
  have hr : 0 < rate (lengthO k) p := by unfold rate lengthO;positivity
  obtain ⟨z,-,he⟩ := exp_between (log (Hbase (lengthE k) p))
    (log (rate (lengthO k) p*Tbase (lengthE k) p))
  rw [exp_log hH,exp_log (mul_pos hr hT),log_mul hr.ne' hT.ne',rate_log
    (show 0 < lengthO k by unfold lengthO;omega)] at he
  obtain ⟨t,ht,hd⟩ := agrees_candidate hk hp
  refine ⟨t*exp z,by positivity,?_⟩
  rw [hd,tilt,ratio,level]
  change t * (Hbase (lengthE k) p-rate (lengthO k) p*Tbase (lengthE k) p) =
    t * exp z * (_ - (3-p)*log (lengthO k)/2)
  rw [he]
  ring
end EK.Transition
