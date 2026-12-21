import SmallCaps.BoundaryBounds

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem Pattern.first_odd (hp : Pattern β w) (hb : h^2 ≤ 4608) :
    8+h^2/288 ≤ tariff true β w h := by
  by_cases hh : H β < 36
  · apply le_trans _ (hp.odd_le (hh.trans (by norm_num)) _)
    have hn := hp.pos
    rcases hp.gap₂ with he|he
    · rw [he]; exact le_of_eq (by ring)
    have ht : 0 ≤ (H β-12)*(192*H β-h^2) :=
      mul_nonneg (by linarith only [he]) (by linarith only [he,hb])
    field_simp
    linarith only [ht]
  simp only [tariff,if_true]
  exact le_add_of_le_of_nonneg (by linarith only [hh,hb]) (by positivity)

theorem Pattern.first_even (hp : Pattern β w) (ha : -480 ≤ h) (hb : h ≤ 352) :
    16+|144-h|/6 ≤ tariff false β w h := by
  apply le_trans _ (hp.even_le _)
  rcases hp.gap₂ with he|he
  · rw [he]; exact le_of_eq (by norm_num; ring)
  have ht : 80-h/12 ≤ 4/3*H β+2*(H β^2-h)/H β := by
    have hn := hp.pos
    have hz : 0 ≤ (H β-24)*(40*H β+h) :=
      mul_nonneg (by linarith only [he]) (by linarith only [he,ha])
    field_simp
    linarith only [hz]
  have hx : 16+|144-h|/6 ≤ 80-h/12 := by
    rcases le_total 0 (144-h) with hc|hc
    · rw [abs_of_nonneg hc]; linarith only [ha]
    rw [abs_of_nonpos hc]; linarith only [hb]
  exact (hx.trans ht).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hp.pos.le))

theorem boundary_odd_iff (h : ℝ) :
    boundary true h=8+h^2/288 ↔ h^2 ≤ 4608 := by
  constructor
  · intro he
    have hh := boundary_pair (j:=2) le_rfl true h
    norm_num [charge,leverage] at hh
    linarith only [hh,he]
  intro hb
  apply le_antisymm
  · have hh := boundary_spike (j:=2) le_rfl true h
    norm_num [charge,leverage] at hh
    linarith only [hh]
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,_,_,hp,rfl⟩
  exact hp.first_odd hb

theorem boundary_even_iff (h : ℝ) :
    boundary false h=16+|144-h|/6 ↔ -480 ≤ h ∧ h ≤ 352 := by
  constructor
  · intro he
    have hh := boundary_pair (j:=2) le_rfl false h
    norm_num [charge,leverage] at hh
    rcases le_total h 576 with hc|hc
    · rw [abs_of_nonneg (by linarith only [hc] : 0 ≤ 576-h)] at hh
      constructor
      · linarith only [he,hh,le_abs_self (144-h)]
      linarith only [he,hh,neg_le_abs (144-h)]
    rw [abs_of_nonpos (by linarith only [hc] : 576-h ≤ 0)] at hh
    exfalso
    linarith only [he,hh,hc,neg_le_abs (144-h)]
  intro hb
  apply le_antisymm
  · have hh := boundary_spike (j:=2) le_rfl false h
    norm_num [charge,leverage] at hh
    linarith only [hh]
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,_,_,hp,rfl⟩
  exact hp.first_even hb.1 hb.2

end SmallCaps.Grid

