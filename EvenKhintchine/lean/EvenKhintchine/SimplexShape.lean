import EvenKhintchine.SimplexVariation

noncomputable section
namespace EK.Simplex
open Real Finset Set Cube
variable {n : ℕ} {p A u v : ℝ} {a : Fin n → ℝ} {i j k : Fin n}

private theorem dh_lt (hp : 2 < p) (h : |u| < |v|) : dh p A u < dh p A v :=
  sub_lt_sub_right (mul_lt_mul_of_pos_left
    (rpow_lt_rpow (abs_nonneg _) h (sub_pos.mpr hp)) (by linarith)) _

private theorem root_between (hp : 2 < p) (h1 : u < v) (h2 : h p A u = h p A v) :
    ∃ z ∈ Ioo u v, dh p A z = 0 :=
  exists_hasDerivAt_eq_zero (f:=h p A) h1
    (fun t _ => (h_deriv hp A t).continuousAt.continuousWithinAt) h2
    (fun t _ => h_deriv hp A t)

private theorem root_unique (hp : 2 < p) (he : h p A u = h p A v)
    (hu : dh p A u ≤ 0) (hv : dh p A v ≤ 0) : u = v := by
  suffices ∀ u v, h p A u = h p A v → dh p A u ≤ 0 → dh p A v ≤ 0 → ¬ u < v from
    le_antisymm (le_of_not_gt (this v u he.symm hv hu)) (le_of_not_gt (this u v he hu hv))
  intro u v he hu hv hlt
  obtain ⟨z,⟨hl,hr⟩,hz⟩ := root_between hp hlt he
  rcases le_total z 0 with h|h
  · have hh : |z| < |u| := by rw [abs_of_nonpos h,abs_of_neg (hl.trans_le h)];linarith
    linarith only [dh_lt (A:=A) hp hh,hz,hu]
  · have hh : |z| < |v| := by rw [abs_of_nonneg h,abs_of_pos (h.trans_lt hr)];linarith
    linarith only [dh_lt (A:=A) hp hh,hz,hv]

private theorem middle (hp : 2 < p) (ha : Opt p a)
    (hl : a i ≤ a k) (hr : a k ≤ a j) (hki : k ≠ i) (hkj : k ≠ j) :
    dh p (powerSum p a) (a k) ≤ 0 := by
  rcases lt_or_eq_of_le hl with hl|he
  · rcases lt_or_eq_of_le hr with hr|he
    · rcases le_total (a k) 0 with hu|hu
      · obtain ⟨z,⟨_,hz⟩,he⟩ := root_between hp hl (stationary hp ha i k)
        apply le_of_lt
        rw [← he]
        apply dh_lt hp
        rw [abs_of_nonpos hu,abs_of_neg (hz.trans_le hu)];linarith
      · obtain ⟨z,⟨hz,_⟩,he⟩ := root_between hp hr (stationary hp ha k j)
        apply le_of_lt
        rw [← he]
        apply dh_lt hp
        rw [abs_of_nonneg hu,abs_of_pos (hu.trans_lt hz)];linarith
    · exact repeated hp ha hkj he
  · exact repeated hp ha hki he.symm

theorem minmax (ha : Feasible a) (hn : 0 < n) :
    ∃ i j, a i < a j ∧ ∀ k, a i ≤ a k ∧ a k ≤ a j := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ a univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ a univ_nonempty
  refine ⟨i,j,?_,fun k => ⟨hi k (mem_univ _),hj k (mem_univ _)⟩⟩
  by_contra! h
  have h0 (k) : a k = a i := le_antisymm ((hj k (mem_univ _)).trans h) (hi k (mem_univ _))
  have h1 := ha.1
  simp only [h0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hh := ha.2
  simp [energy,h0,h2] at hh

def Form (a : Fin n → ℝ) (i j : Fin n) (w : ℝ) :=
  a i < a j ∧ a i ≤ w ∧ w ≤ a j ∧ ∀ k, k ≠ i → k ≠ j → a k = w

theorem short_list (hn : 3 ≤ n) (hp : 2 < p) (ha : Opt p a) :
    ∃ i j w, Form a i j w := by
  obtain ⟨i,j,hij,ht⟩ := minmax ha.1 (by omega)
  obtain ⟨k,hki,hkj⟩ := third_index hn i j
  refine ⟨i,j,a k,hij,(ht k).1,(ht k).2,fun l hli hlj => ?_⟩
  exact root_unique hp (stationary hp ha l k) (middle hp ha (ht l).1 (ht l).2 hli hlj)
    (middle hp ha (ht k).1 (ht k).2 hki hkj)

theorem orient (hn : 3 ≤ n) (hp : 2 < p) (ha : Opt p a) :
    ∃ b : Fin n → ℝ, (b = a ∨ b = -a) ∧ ∃ i j w, 0 ≤ w ∧ Form b i j w := by
  obtain ⟨i,j,w,h⟩ := short_list hn hp ha
  rcases le_total 0 w with hw|hw
  · exact ⟨a,.inl rfl,i,j,w,hw,h⟩
  exact ⟨-a,.inr rfl,j,i,-w,neg_nonneg.mpr hw,neg_lt_neg h.1,
    neg_le_neg h.2.2.1,neg_le_neg h.2.1,fun k h1 h2 => congrArg Neg.neg (h.2.2.2 k h2 h1)⟩

theorem Form.distinct {w} (h : Form a i j w) : i ≠ j := by
  rintro rfl;exact (lt_irrefl _ h.1)

theorem Form.triple_eq {w} (h : Form a i j w) : a = triple i j (a i) (a j) w := by
  funext k
  by_cases hi : k=i
  · simp [hi,triple]
  by_cases hj : k=j
  · simp [hj,triple,h.distinct.symm]
  simp [triple,hi,hj,h.2.2.2 k hi hj]
end EK.Simplex
