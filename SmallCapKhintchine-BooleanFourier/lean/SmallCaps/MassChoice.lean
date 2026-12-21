import SmallCaps.MassMatching

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

def evenLaw (x : ℝ) (k : ℕ) := min (nearLaw false x k) (nearLaw false x (k+2))

theorem near_select
    (hk : ∀ᶠ i in F, |gain false (xₙ i)*(xₙ i-kₙ i)| ≤ B) (lₙ : ι → ℕ)
    (hl : Tendsto (fun i => nearLaw false (xₙ i) (lₙ i)) F atTop) :
    ∀ᶠ i in F, nearLaw false (xₙ i) (kₙ i) ≤ nearLaw false (xₙ i) (lₙ i) := by
  filter_upwards [hk,hl.eventually (eventually_ge_atTop (16+(144+B)/6))] with i hi hu
  apply le_trans _ hu
  apply min_le_of_right_le
  apply (boundary_spike (j:=2) le_rfl false _).trans
  norm_num [charge,leverage]
  have hh := abs_sub (144:ℝ) (gain false (xₙ i)*(xₙ i-kₙ i))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 144)] at hh
  linarith only [hi,hh]

theorem far_near (ht : Tendsto xₙ F atTop)
    (hu : ∀ᶠ i in F, 0 ≤ yₙ i ∧ yₙ i ≤ 2) (hm : Tendsto (fun i => xₙ i*yₙ i) F atTop)
    (hd : (∀ᶠ i in F, xₙ i-kₙ i=yₙ i) ∨ (∀ᶠ i in F, xₙ i-kₙ i= -yₙ i)) :
    Tendsto (fun i => nearLaw false (xₙ i) (kₙ i)) F atTop := by
  have ha := even_offset ht hm hu
  rcases hd with hd|hd
  · apply tendsto_atTop_mono' F (ha.front_match hd).lower
    exact ((tendsto_pow_atTop (by decide : 4≠0)).comp ha.grow).const_mul_atTop (by norm_num)
  apply tendsto_atTop_mono' F (ha.back_match hd).lower
  exact ((tendsto_pow_atTop (by decide : 5≠0)).comp ha.grow).const_mul_atTop evenCost_pos

theorem complement_top (ht : Tendsto xₙ F atTop)
    (hm : ∀ᶠ i in F, xₙ i*yₙ i ≤ B) :
    Tendsto (fun i => xₙ i*(2-yₙ i)) F atTop := by
  rw [tendsto_atTop]
  intro z
  filter_upwards [hm,ht.eventually (eventually_ge_atTop ((B+z)/2))] with i hi hh
  linarith only [hi,hh]

theorem near_left [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Even (kₙ i) ∧ 0 ≤ xₙ i-kₙ i ∧ xₙ i-kₙ i ≤ 2)
    (hb : ∀ᶠ i in F, xₙ i*(xₙ i-kₙ i) ≤ B)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, Estimate false (xₙ i) (evenLaw (xₙ i) (kₙ i)) c := by
  have hh : ∀ᶠ i in F, |gain false (xₙ i)*(xₙ i-kₙ i)| ≤ B := by
    filter_upwards [ht.eventually (eventually_ge_atTop 0),hk,hb] with i hi he hf
    rw [gain,if_neg Bool.false_ne_true,abs_of_nonneg (mul_nonneg hi he.2.1)]
    exact hf
  have he := fixed_near (o:=false) (kₙ:=kₙ) ht (hk.mono fun _ h => h.1) hh hc hu
  have hf := far_near ht (hk.mono fun _ h => ⟨sub_nonneg.mpr h.2.2,sub_le_self _ h.2.1⟩)
    (complement_top ht hb) (kₙ:=fun i => kₙ i+2)
    (Or.inr (Eventually.of_forall fun i => by push_cast; ring))
  filter_upwards [he,near_select hh _ hf] with i hi hl
  rw [evenLaw,min_eq_left hl]
  exact hi

theorem near_right [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Even (kₙ i) ∧ 0 ≤ xₙ i-kₙ i ∧ xₙ i-kₙ i ≤ 2)
    (hb : ∀ᶠ i in F, xₙ i*(2-(xₙ i-kₙ i)) ≤ B)
    (hm : Tendsto (fun i => xₙ i*(xₙ i-kₙ i)) F atTop)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, Estimate false (xₙ i) (evenLaw (xₙ i) (kₙ i)) c := by
  have hh : ∀ᶠ i in F, |gain false (xₙ i)*(xₙ i-((kₙ i+2:ℕ):ℝ))| ≤ B := by
    filter_upwards [ht.eventually (eventually_ge_atTop 0),hk,hb] with i hi he hf
    push_cast
    rw [gain,if_neg Bool.false_ne_true,
      show xₙ i-(kₙ i+2)= -(2-(xₙ i-kₙ i)) by ring,mul_neg,abs_neg,
      abs_of_nonneg (mul_nonneg hi (sub_nonneg.mpr he.2.2))]
    exact hf
  have he := fixed_near (o:=false) ht (kₙ:=fun i => kₙ i+2)
    (hk.mono fun _ h => h.1.add (by decide : Even 2)) hh hc hu
  have hf := far_near ht (hk.mono fun _ h => h.2) hm (kₙ:=kₙ)
    (Or.inl (Eventually.of_forall fun _ => rfl))
  filter_upwards [he,near_select (kₙ:=fun i => kₙ i+2) hh _ hf] with i hi hl
  rw [evenLaw,min_eq_right hl]
  exact hi

end SmallCaps.Grid

