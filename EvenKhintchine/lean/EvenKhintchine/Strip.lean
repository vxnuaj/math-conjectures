import EvenKhintchine.StripScale
import EvenKhintchine.Optimal

noncomputable section
namespace EK.Strip
open Real Set Finset Cube
variable {n : ℕ} {p : ℝ}

private theorem boosted_max (hn : 0 < n) (hp : 2 < p) :
    ∃ a : Fin n → ℝ, (∑ i,a i^2) = 1 ∧ (∀ i, 0 ≤ a i) ∧
      ∀ b : Fin n → ℝ, ∑ i,b i^2 = 1 → boosted b p ≤ boosted a p := by
  let S := {a : Fin n → ℝ | ∑ i, a i^2 = 1}
  have hs : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ : Fin n => 1)).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    intro a ha
    have h (i) : a i ^ 2 ≤ 1 :=
      (single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq ha
    exact ⟨fun i => by change -1 ≤ a i;nlinarith [h i],
      fun i => by change a i ≤ 1;nlinarith [h i]⟩
  have hc : Continuous (fun a : Fin n → ℝ => boosted a p) := by
    unfold boosted moment value fourth
    fun_prop (disch := first | linarith | right;linarith)
  obtain ⟨a,ha,h⟩ := hs.exists_isMaxOn ⟨flat n,flat_unit hn⟩ hc.continuousOn
  change ∑ i, a i^2 = 1 at ha
  refine ⟨fun i => |a i|,by simpa only [sq_abs] using ha,fun _ => abs_nonneg _,fun b hb => ?_⟩
  have he : boosted (fun i => |a i|) p = boosted a p := by
    simp only [boosted,← moment_moduli (a:=a) (b:=fun i => |a i|) (fun _ => rfl),fourth,
      Even.pow_abs (by decide : Even 4)]
  rw [he]
  exact h hb

private theorem max_flat (hn : 0 < n) (hb : Band n p)
    {a : Fin n → ℝ} (ha : ∑ i,a i ^ 2 = 1) (h : ∀ i, 0 ≤ a i)
    (hm : ∀ b : Fin n → ℝ, ∑ i,b i^2 = 1 → boosted b p ≤ boosted a p) :
    IsFlat a := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ a univ_nonempty
  have ht (j : Fin n) : a j = a i := by
    apply le_antisymm (hi j (mem_univ _))
    by_contra! hl
    have hij : i ≠ j := by rintro rfl;exact (lt_irrefl _ hl)
    have hx (k) : |removeTwo a i j k| ≤ a i := by
      rw [removeTwo]
      split
      · rw [abs_zero];exact h i
      · rw [abs_of_nonneg (h k)];exact hi _ (mem_univ _)
    have he := slots_restore a hij
    obtain ⟨b,hb',hh⟩ := step_strict hb hij (remove_left a i j)
      (remove_right a i j) (h j) hl (by rw [he,ha]) hx
    rw [he] at hh
    exact hh.not_ge (hm b hb')
  have h0 : (n:ℝ)*a i^2 = 1 := by
    simpa only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ha
  have h1 : a i^2 = 1/(n:ℝ) := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [← defect_zero]
  simp [defect,ht,h1]

/-- An explicit subcubic interval valid in every dimension, including its cubic endpoint. -/
theorem stability (hn : 0 < n) (hb : Band n p)
    (a : Fin n → ℝ) (ha : ∑ i,a i^2 = 1) :
    moment a p + defect a/100000 ≤ moment (flat n) p := by
  obtain ⟨b,hb',hn',hm⟩ := boosted_max hn hb.1
  have hf := max_flat hn hb hb' hn' hm
  have he := (defect_zero b).mpr hf
  rw [fourth_defect hn b hb'] at he
  have hh := hm a ha
  rw [boosted,boosted,flat_eq hf] at hh
  rw [fourth_defect hn _ ha]
  linarith only [he,hh]

theorem sharp (hn : 0 < n) (hb : Band n p) : Sharp n p := by
  intro a ha
  have h := stability hn hb a ha
  have hd : 0 ≤ defect a := by unfold defect;positivity
  exact ⟨by linarith,fun he => (defect_zero a).mp (by linarith),fun hf => flat_eq hf p⟩

theorem hilbert (hn : 0 < n) (hb : Band n p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin n → H) (hv : Hilbert.unit v) :
    Hilbert.momentH v p + Hilbert.deficit v/100000 ≤ moment (flat n) p ∧
    (Hilbert.momentH v p = moment (flat n) p ↔ Hilbert.OnLine v ∧ IsFlat (Hilbert.lengths v)) := by
  obtain ⟨l,M,h⟩ := Hilbert.represent hn v hv
  have hp := hb.1
  have hu := hb.2.1
  have hr : 0 ≤ log ((6*n+1:ℕ):ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ 6*n+1 by omega))
  have hp' : 5/2 ≤ p := by
    have h1 := hb.2.2
    unfold height at h1
    linarith only [h1,mul_nonneg (sub_nonneg.mpr hu) hr]
  have hs := M.mean_mono (fun j => stability hn hb (M.a j) (M.unit j))
  simp only [div_eq_mul_inv,M.mean_add,M.mean_mul',M.mean_const] at hs
  have hh : Hilbert.momentH v p + Hilbert.deficit v/100000 ≤ moment (flat n) p := by
    rw [h.decomposition hn hv]
    linarith only [h.basic hp (by linarith),hs,M.var_nn,mul_le_mul_of_nonneg_right hp' M.var_nn]
  refine ⟨hh,fun he => (Hilbert.deficit_zero hv).mp
    (by linarith [Hilbert.deficit_nn hv]),?_⟩
  rintro ⟨h1,h2⟩
  exact (h1.mass_eq p).trans (flat_eq h2 p)

end EK.Strip
