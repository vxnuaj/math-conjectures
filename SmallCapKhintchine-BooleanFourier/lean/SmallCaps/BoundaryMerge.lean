import SmallCaps.BoundaryBreaks

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-- Excess and squared leverage add across entries. The comparison
is stable under a common background of any additional leverage. -/
def quoteOdd (h B a u : ℝ) := 2/3*a+h^2/(8*(B+u))

structure Merge (a u b v c t : ℝ) : Prop where
  left : 0 < u
  right : 0 < v
  nn : 0 ≤ b
  jump : u+v ≤ t
  slope : (c-a)*t*v ≤ b*(t-u)*(u+v)

theorem Merge.cost (he : Merge a u b v c t) (h : ℝ) (hb : 0 ≤ B) :
    quoteOdd h B a u ≤ quoteOdd h B (a+b) (u+v) ∨
    quoteOdd h B c t ≤ quoteOdd h B (a+b) (u+v) := by
  have hu := he.left
  have hv := he.right
  have ht : 0 < t := (add_pos hu hv).trans_le he.jump
  have hj : (c-a)*v ≤ b*(t-u) := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [he.slope,mul_le_mul_of_nonneg_left he.jump
      (mul_nonneg he.nn (show 0 ≤ t-u by linarith only [he.jump,hv]))]
  have hs : (c-a)*(B+t)*v ≤ b*(t-u)*(B+(u+v)) := by
    linarith only [he.slope,mul_le_mul_of_nonneg_left hj hb]
  by_contra! hn
  obtain ⟨h1,h2⟩ := hn
  unfold quoteOdd at h1 h2
  let s := h^2/(8*(B+(u+v)))
  have hh : h^2 = 8*s*(B+(u+v)) := by unfold s; field_simp
  change 2/3*(a+b)+s < _ at h1 h2
  rw [hh] at h1 h2
  have hl : 2/3*b*(B+u) < s*v := by
    field_simp at h1
    linarith only [h1]
  have hr : s*(t-(u+v)) < 2/3*(c-(a+b))*(B+t) := by
    field_simp at h2
    linarith only [h2]
  linarith only [mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr he.jump),
    mul_lt_mul_of_pos_right hr hv,hs]

def response (j : ℕ) := leverage j^2
def indexSq (j : ℕ) := (j:ℝ)^2-1

theorem response_formula (j : ℕ) :
    response j=((indexSq j)+1)*(indexSq j)^2 ∧
    charge j=((indexSq j)+1)*indexSq j ∧ response j=charge j*indexSq j := by
  unfold response leverage charge indexSq
  exact ⟨by ring,by ring,by ring⟩

theorem response_pos (hj : 2 ≤ j) : 0 < response j := by
  have hp : 0 < leverage j := by linarith only [(lever_bounds hj).2]
  exact pow_pos hp _

theorem indexSq_ge (hj : 2 ≤ j) : 3 ≤ indexSq j := by
  have he : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [indexSq]
  linarith only [pow_le_pow_left₀ (by norm_num) he 2]

theorem merge_ratio (ha : 24 ≤ a) (ht : a ≤ t) (hb : 2*t ≤ 3*a) :
    6*(t+1)*t^2*(a+t+1) ≤ 11*a^2*(t^2+a*t+a^2+a+t) := by
  let D := t^2+a*t+a^2+a+t
  have hp : 0 < a := by linarith only [ha]
  have hq : 0 < t := hp.trans_le ht
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : 4*t^2 ≤ 9*a^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hb 2]
  have hc : 27*(a^2-t-1) ≥ 5*D := by
    unfold D
    linarith only [hh,mul_le_mul_of_nonneg_left hb hp.le,hb,ha,
      mul_le_mul_of_nonneg_left ha hp.le]
  have hy : 27*((t+1)*(a+t+1)) ≤ 22*D := by
    unfold D at *
    linarith only [hc]
  change _ ≤ 11*a^2*D
  linarith only [mul_le_mul_of_nonneg_right hh hd,mul_le_mul_of_nonneg_right hy (sq_nonneg t)]

theorem merge_cubic (ha : 0 ≤ a) (hr : 0 ≤ r) :
    11*a^2*r ≤ 6*((a+1)*a^2+(r+1)*r^2) := by
  have ht : 0 ≤ (r-11/14*a)^2*(r+11/7*a) := by positivity
  linarith only [ht,sq_nonneg a,sq_nonneg r,pow_nonneg ha 3,mul_nonneg (sq_nonneg a) hr]


theorem jump_index (hn : 5 ≤ n) :
    ∃ k, n ≤ k ∧ 9*n ≤ 8*k ∧ 2*indexSq k ≤ 3*indexSq n := by
  let k := (9*n+7)/8
  have he : 8*k ≤ 9*n+7 := by unfold k; omega
  refine ⟨k,by unfold k; omega,by unfold k; omega,?_⟩
  rcases lt_or_ge n 9 with h|h
  · unfold k
    interval_cases n <;> norm_num [indexSq]
  have hi : (8:ℝ)*k ≤ 9*n+7 := by exact_mod_cast he
  have hu : (9:ℝ) ≤ n := by exact_mod_cast h
  unfold indexSq
  linarith only [pow_le_pow_left₀ (by positivity) hi 2,sq_nonneg ((n:ℝ)-9),hu]

theorem jump_lower (hn : 5 ≤ n) (hk : 9*n ≤ 8*k) :
    2*response n ≤ response k := by
  have hu : 9*(n:ℝ) ≤ 8*k := by exact_mod_cast hk
  have ht : 81*indexSq n ≤ 64*indexSq k := by
    unfold indexSq
    linarith only [pow_le_pow_left₀ (by positivity) hu 2]
  have hl : 0 ≤ indexSq n := le_trans (by norm_num) (indexSq_ge (by omega))
  have h1 := pow_le_pow_left₀ (by positivity) ht 2
  rw [(response_formula n).1,(response_formula k).1]
  have he : 81*(indexSq n+1) ≤ 64*(indexSq k+1) := by
    unfold indexSq
    linarith only [pow_le_pow_left₀ (by positivity) hu 2]
  linarith only [mul_le_mul he h1 (by positivity) (by linarith only [hl,he]),
    mul_nonneg (add_nonneg hl zero_le_one) (sq_nonneg (indexSq n))]

theorem merge_large (hn : 5 ≤ n) (hm : 2 ≤ m) (hnm : m ≤ n) :
    ∃ k, n ≤ k ∧ Merge (charge n) (response n) (charge m) (response m)
      (charge k) (response k) := by
  obtain ⟨k,hk,hl,hb⟩ := jump_index hn
  have ha : 24 ≤ indexSq n := by
    have h : (5:ℝ) ≤ n := by exact_mod_cast hn
    unfold indexSq
    linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  have hr : 0 ≤ indexSq m := le_trans (by norm_num) (indexSq_ge hm)
  have hs (i j : ℕ) (h : i ≤ j) : indexSq i ≤ indexSq j := by
    unfold indexSq
    gcongr
  have ht := hs n k hk
  refine ⟨k,hk,response_pos (by omega),response_pos hm,charge_nn _,?_,?_⟩
  · apply le_trans _ (jump_lower hn hl)
    have h : response m ≤ response n := by
      rw [(response_formula m).1,(response_formula n).1]
      have hy := hs m n hnm
      gcongr
    linarith only [h]
  let D := indexSq k^2+indexSq n*indexSq k+indexSq n^2+indexSq n+indexSq k
  have hd : 0 ≤ D := by
    have h : 0 ≤ indexSq n := by linarith only [ha]
    have h' := h.trans ht
    unfold D; positivity
  have hy := merge_ratio ha ht hb
  have hh := merge_cubic (show 0 ≤ indexSq n by linarith only [ha]) hr
  have hs' : (charge k-charge n)*response k*indexSq m ≤
      (response k-response n)*(response n+response m) := by
    rw [(response_formula k).1,(response_formula n).1,(response_formula m).1,
      (response_formula k).2.1,(response_formula n).2.1]
    have hz : 6*(indexSq k+1)*indexSq k^2*(indexSq n+indexSq k+1)*indexSq m ≤
        6*((indexSq n+1)*indexSq n^2+(indexSq m+1)*indexSq m^2)*D := by
      unfold D
      unfold D at hd
      linarith only [mul_le_mul_of_nonneg_right hy hr,mul_le_mul_of_nonneg_right hh hd]
    have hz' := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht)
    unfold D at hz'
    linarith only [hz']
  linarith only [mul_le_mul_of_nonneg_left hs' (charge_nn m),
    show (charge k-charge n)*response k*response m =
      (charge k-charge n)*response k*(charge m*indexSq m) by rw [(response_formula m).2.2]]

end SmallCaps.Grid

