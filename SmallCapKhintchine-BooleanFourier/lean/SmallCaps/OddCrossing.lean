import SmallCaps.OddWeights

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v c : ℝ} {w : ℕ → ℝ}

theorem chain {i : ℕ} (h : i ≤ j) (hh : ∀ n, i ≤ n → n < j → w n ≤ w (n+1)) :
    w i ≤ w j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (ih (fun p hp hp' => hh p hp (by omega))).trans (hh n hn (by omega))

theorem Law.fill (hw : Law l w) {i : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hi : c ≤ w i) (hk : c ≤ w k) : c ≤ w j := by
  rcases hjk.eq_or_lt with rfl|h
  · exact hk
  have hj : j < l := h.trans_le hkl
  rcases le_total 0 (edge w j) with h1|h1
  · apply hi.trans (chain hij ?_)
    intro n hn hn'
    have h2 := h1.trans (hw.shape (hn'.trans hj) hj hn'.le)
    unfold edge at h2
    rw [le_div_iff₀ (sub_pos.mpr (node_mono (Nat.lt_succ_self n))),zero_mul,sub_nonneg] at h2
    exact (log_le_log_iff (hw.pos n (by omega)) (hw.pos _ (by omega))).mp h2
  apply hk.trans
  have he : -w j ≤ -w k := by
    apply chain (w := fun n => -w n) hjk
    intro n hn hn'
    have h2 := (hw.shape hj (hn'.trans_le hkl) hn).trans h1
    unfold edge at h2
    rw [div_le_iff₀ (sub_pos.mpr (node_mono (Nat.lt_succ_self n))),zero_mul,sub_nonpos] at h2
    exact neg_le_neg ((log_le_log_iff (hw.pos _ (by omega)) (hw.pos n (by omega))).mp h2)
  exact neg_le_neg_iff.mp he

theorem Law.interval (hw : Law l w) (c : ℝ) :
    ∃ i k, i ≤ k ∧ k ≤ l ∧
    ∀ j, j ≤ l → (node j-node i)*(node j-node k)*(w j-c) ≤ 0 := by
  let S := (range (l+1)).filter (fun j => c ≤ w j)
  have he (j : ℕ) : j ∈ S ↔ j ≤ l ∧ c ≤ w j := by simp [S]
  by_cases h : S.Nonempty
  · let i := S.min' h
    let k := S.max' h
    have hi : i ∈ S := S.min'_mem h
    have hk : k ∈ S := S.max'_mem h
    have hl := ((he _).mp hk).1
    refine ⟨i,k,S.le_max' _ hi,hl,?_⟩
    intro j hj
    by_cases hh : i ≤ j ∧ j ≤ k
    · have hf := hw.fill hh.1 hh.2 hl ((he _).mp hi).2 ((he _).mp hk).2
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (node_mono.monotone hh.1))
          (sub_nonpos.mpr (node_mono.monotone hh.2))) (sub_nonneg.mpr hf)
    have hc : w j ≤ c := by
      by_contra! h'
      have hj' := (he _).mpr ⟨hj,h'.le⟩
      exact hh ⟨S.min'_le _ hj',S.le_max' _ hj'⟩
    apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hc)
    have h1 : i ≤ k := S.le_max' _ hi
    rcases le_total j i with h2|h2
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (node_mono.monotone h2))
        (sub_nonpos.mpr (node_mono.monotone (h2.trans h1)))
    exact mul_nonneg (sub_nonneg.mpr (node_mono.monotone h2))
      (sub_nonneg.mpr (node_mono.monotone (by omega : k ≤ j)))
  refine ⟨0,0,le_rfl,Nat.zero_le _,?_⟩
  intro j hj
  rw [← sq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr
    (le_of_not_ge fun he' => h ⟨j,(he _).mpr ⟨hj,he'⟩⟩))

end SmallCaps.OddLaw

