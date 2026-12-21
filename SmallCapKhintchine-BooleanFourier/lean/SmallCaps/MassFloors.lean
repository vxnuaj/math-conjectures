import SmallCaps.MassScales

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

theorem all_floors (o : Bool) (xₙ tₙ : ι → ℝ) (F : Filter ι)
    [F.IsCountablyGenerated]
    (h : ∀ (G : Filter ι) [G.IsCountablyGenerated] [G.NeBot], G ≤ F →
      ∀ (N : ι → ℕ) (D : (i : ι) → Vec (N i)), (∀ᶠ i in G, Row (xₙ i) (D i)) →
        (∀ᶠ i in G, xₙ i*loss o (D i)<tₙ i) → False) :
    ∀ᶠ i in F, ∀ z ∈ costsAt o (xₙ i), tₙ i ≤ z := by
  classical
  let bad (i : ι) := ∃ n : ℕ, ∃ A : Vec n, Row (xₙ i) A ∧ xₙ i*loss o A<tₙ i
  by_contra hh
  have hb : ∃ᶠ i in F, bad i := by
    apply (not_eventually.mp hh).mono
    intro i hi
    simp only [not_forall,not_le] at hi
    obtain ⟨_,⟨n,A,hr,rfl⟩,ht⟩ := hi
    exact ⟨n,A,hr,ht⟩
  let G := F ⊓ 𝓟 {i | bad i}
  haveI : G.NeBot := frequently_iff_neBot.mp hb
  have hc : ∀ᶠ i in G, bad i :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
  have ht (i : ι) : ∃ n : ℕ, ∃ A : Vec n, bad i → Row (xₙ i) A ∧ xₙ i*loss o A<tₙ i := by
    by_cases hi : bad i
    · obtain ⟨n,A,ha⟩ := hi
      exact ⟨n,A,fun _ => ha⟩
    exact ⟨0,fun _ => 0,fun hb => (hi hb).elim⟩
  choose n A ha using ht
  exact h G inf_le_left n A (hc.mono fun i hi => (ha i hi).1) (hc.mono fun i hi => (ha i hi).2)

theorem oddCost_small : oddCost ≤ 10 := by
  rw [← pow_le_pow_iff_left₀ oddCost_pos.le (by norm_num) (show (5:ℕ) ≠ 0 by decide),
    oddCost_pow]
  norm_num
theorem evenCost_small : evenCost ≤ 10 := by
  rw [← pow_le_pow_iff_left₀ evenCost_pos.le (by norm_num) (show (8:ℕ) ≠ 0 by decide),
    evenCost_pow]
  norm_num

theorem odd_floor [F.IsCountablyGenerated] (hd : Offset true xₙ yₙ sₙ F)
    (hk : ∀ᶠ i in F, QI.parity true (kₙ i) ∧ |xₙ i-kₙ i|=yₙ i ∧ yₙ i ≤ 1)
    (hc : 0 < c) :
    ∀ᶠ i in F, ∀ z ∈ costsAt true (xₙ i), (1-c)*(oddCost*sₙ i^4) ≤ z := by
  apply all_floors
  intro G _ _ hg N D hr hl
  have hd' := hd.mono hg
  have h1 := oddCost_pos
  have hu : ∀ᶠ i in G, xₙ i*loss true (D i) ≤ 10*sₙ i^4 := by
    filter_upwards [hl] with i hi
    apply hi.le.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left h1.le (by linarith)).trans oddCost_small) (by positivity)
  obtain ⟨p,a,w,hp⟩ := seek hd'.top (hd'.small (by decide : 4 < 8)) hr hu
  have hz := hd'.zones hp hu
  have hh := hp.budget (Bₙ:=fun i => sₙ i^4) hu
  have hw := hp.pay (Bₙ:=fun i => sₙ i^4) hu (show 0 < c*oddCost/2 by positivity)
  have hm := hd'.allowance hp (show 1-c/2 < 1 by linarith)
  obtain ⟨i,hz',hh',hk',hi,hm',hw',hl',he⟩ :=
    (hz.and (hh.and ((hk.filter_mono hg).and (hp.par.and
      (hm.and (hw.and (hl.and hd'.equation))))))).exists
  have ha := odd_grid hi hk'.1 hk'.2.1 hk'.2.2
  have hb := hz'.odd he hh'.1 ha (by linarith) hm'
  linarith only [hb,hw',hl']


def evenTarget (s t : ℝ) := min (4/3*s^4) (evenCost*t^5)

theorem even_floor [F.IsCountablyGenerated] (hd : Offset false xₙ yₙ sₙ F)
    (hb : Offset false xₙ uₙ vₙ F)
    (hk : ∀ᶠ i in F, QI.parity false (kₙ i) ∧ xₙ i-kₙ i=yₙ i ∧ uₙ i=2-yₙ i)
    (hc : 0 < c) (hc' : c ≤ 1) :
    ∀ᶠ i in F, ∀ z ∈ costsAt false (xₙ i), (1-c)*evenTarget (sₙ i) (vₙ i) ≤ z := by
  apply all_floors
  intro G _ _ hg N D hr hl
  have hd' := hd.mono hg
  have hb' := hb.mono hg
  have h1 := evenCost_pos
  have hf : ∀ᶠ i in G, xₙ i*loss false (D i) < (1-c)*(4/3*sₙ i^4) := by
    filter_upwards [hl] with i hi
    exact hi.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hc'))
  have ht : ∀ᶠ i in G, xₙ i*loss false (D i) < (1-c)*(evenCost*vₙ i^5) := by
    filter_upwards [hl] with i hi
    exact hi.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hc'))
  have hu : ∀ᶠ i in G, xₙ i*loss false (D i) ≤ 10*sₙ i^4 := by
    filter_upwards [hf] with i hi
    apply hi.le.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
  have hv : ∀ᶠ i in G, xₙ i*loss false (D i) ≤ 10*vₙ i^5 := by
    filter_upwards [ht,hb'.grow.eventually (eventually_ge_atTop 0)] with i hi hp
    apply hi.le.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left h1.le (by linarith)).trans evenCost_small) (by positivity)
  obtain ⟨p,a,w,hp⟩ := seek hd'.top (hd'.small (by decide : 4 < 8)) hr hu
  have hz := hd'.zones hp (by
    filter_upwards [hu,hd'.grow.eventually (eventually_ge_atTop 1)] with i hi hs
    exact hi.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by decide : 4 ≤ 5)) (by norm_num)))
  have hh := hp.budget (Bₙ:=fun i => sₙ i^4) hu
  have hw := hp.pay (Bₙ:=fun i => sₙ i^4) hu (show 0 < c*(4/3)/2 by positivity)
  have hm := hd'.allowance hp (show 1-c/2 < 1 by linarith)
  have hx := hb'.zones hp hv
  have hy := hp.pay (Bₙ:=fun i => vₙ i^5) hv (show 0 < c*evenCost/2 by positivity)
  have hn := hb'.allowance hp (show 1-c/2 < 1 by linarith)
  have hk' := hk.filter_mono hg
  suffices h : ∀ᶠ _ in G, False from h.exists.choose_spec
  filter_upwards [hz,hh,hk',hp.par,hm,hw,hf,hd'.equation,hx,hy,hn,ht,hb'.equation]
    with i hz' hh' hki hi hm' hw' hf' he hx' hy' hn' ht' he'
  rcases even_grid hi hki.1 hki.2.1 hki.2.2 with ha|ha
  · have ha' := hz'.front he hh'.1 hh'.2 ha (by linarith) hm'
    linarith only [ha',hw',hf']
  have ha' := hx'.back he' ha (by linarith) hn'
  linarith only [ha',hy',ht']

end SmallCaps.Grid

