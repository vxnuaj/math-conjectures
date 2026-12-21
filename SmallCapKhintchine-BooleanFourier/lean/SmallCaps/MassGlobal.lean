import SmallCaps.MassChoice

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

theorem global_odd [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Odd (kₙ i) ∧ |xₙ i-kₙ i| ≤ 1)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, Estimate true (xₙ i) (nearLaw true (xₙ i) (kₙ i)) c := by
  apply split_scale (fun i => |gain true (xₙ i)*(xₙ i-kₙ i)|)
  · intro G _ hg B hh
    exact fixed_near (o:=true) (kₙ:=kₙ) (ht.mono_left hg)
      ((hk.filter_mono hg).mono fun _ h => h.1) hh hc hu
  intro G _ hg hh
  have he : Tendsto (fun i => xₙ i*|xₙ i-kₙ i|^2) G atTop := by
    apply ((tendsto_pow_atTop (by decide : 2≠0)).comp hh).congr'
    filter_upwards [(ht.mono_left hg).eventually (eventually_ge_atTop 0)] with i hi
    simp only [Function.comp_apply,gain,if_true,sq_abs,mul_pow,sq_sqrt hi]
  have hk' := hk.filter_mono hg
  have ha : Anchor true xₙ (fun i => |xₙ i-kₙ i|)
      (fun i => (xₙ i*|xₙ i-kₙ i|^2)^((10:ℝ)⁻¹)) kₙ G :=
    ⟨odd_offset (ht.mono_left hg) he (hk'.mono fun _ h => ⟨abs_nonneg _,h.2⟩),
      hk'.mono fun _ h => h.1,Eventually.of_forall fun _ => rfl⟩
  exact (ha.odd_profile (hk'.mono fun _ h => h.2)).matched ha.odd_match hc hu

theorem global_even [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Even (kₙ i) ∧ 0 ≤ xₙ i-kₙ i ∧ xₙ i-kₙ i ≤ 2)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, Estimate false (xₙ i) (evenLaw (xₙ i) (kₙ i)) c := by
  apply split_scale (fun i => xₙ i*(xₙ i-kₙ i))
  · intro G _ hg B hb
    exact near_left (ht.mono_left hg) (hk.filter_mono hg) hb hc hu
  intro G _ hg hm
  apply split_scale (fun i => xₙ i*(2-(xₙ i-kₙ i)))
  · intro T _ ht' B hb
    exact near_right (ht.mono_left (ht'.trans hg)) (hk.filter_mono (ht'.trans hg)) hb
      (hm.mono_left ht') hc hu
  intro T _ ht' hn
  have ht'' := ht.mono_left (ht'.trans hg)
  have hk' := hk.filter_mono (ht'.trans hg)
  have hf := even_offset ht'' (hm.mono_left ht') (hk'.mono fun _ h => h.2)
  have hb := even_offset ht'' hn (hk'.mono fun _ h => ⟨sub_nonneg.mpr h.2.2,sub_le_self _ h.2.1⟩)
  have ha := even_profile hf hb (kₙ:=kₙ) (hk'.mono fun _ h => ⟨h.1,rfl,rfl⟩)
  have hl := hf.front_match (kₙ:=kₙ) (Eventually.of_forall fun _ => rfl)
  have hr := hb.back_match (kₙ:=fun i => kₙ i+2) (Eventually.of_forall fun i => by push_cast; ring)
  exact ha.matched (hl.meet hr) hc hu

def baseEven (x : ℝ) := 2*⌊x/2⌋₊

def massLaw (o : Bool) (x : ℝ) :=
  if o then nearLaw true x (baseEven x+1) else evenLaw x (baseEven x)

theorem baseEven_cell (hx : 0 ≤ x) :
    (Even (baseEven x) ∧ 0 ≤ x-baseEven x ∧ x-baseEven x ≤ 2) ∧
    (Odd (baseEven x+1) ∧ |x-((baseEven x+1:ℕ):ℝ)| ≤ 1) := by
  have hp : Even (baseEven x) := even_two_mul _
  have hh : 0 ≤ x-baseEven x ∧ x-baseEven x ≤ 2 := by
    unfold baseEven
    push_cast
    constructor <;> linarith only [Nat.floor_le (show 0 ≤ x/2 by positivity),
      Nat.lt_floor_add_one (x/2)]
  refine ⟨⟨hp,hh⟩,hp.add_odd odd_one,abs_le.mpr ?_⟩
  push_cast
  constructor <;> linarith only [hh.1,hh.2]

/-- All sufficiently small prescribed fourth masses. Bounds are relative,
uniform over positions in the cell and include every exact zero.
The lower bound holds for every finite row and the upper bound is attained
as an inequality by a finite row, with no constraint on its dimension. -/
theorem uniform_mass (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ o : Bool, Estimate o x (massLaw o x) c := by
  have ht : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hh := (eventually_ge_atTop (0:ℝ)).mono fun _ h => baseEven_cell h
  filter_upwards [global_odd ht (kₙ:=fun x => baseEven x+1) (hh.mono fun _ h => h.2) hc hu,
    global_even ht (kₙ:=baseEven) (hh.mono fun _ h => h.1) hc hu] with x ho he
  rintro (_|_)
  · exact he
  exact ho

theorem uniform_values (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ o : Bool,
      (1-c)*massLaw o x ≤ optimum o x ∧ optimum o x ≤ (1+c)*massLaw o x :=
  (uniform_mass hc hu).mono fun _ h o => (h o).value

end SmallCaps.Grid

