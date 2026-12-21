import SmallCaps.BoundaryPad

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

def rawDir (β : Fin n → ℕ) (w : Vec n) (m : ℕ) :=
  pad w (-pairing β w/m) m
def cleanDir (β : Fin n → ℕ) (w : Vec n) (m : ℕ) : Vec (n+m) :=
  fun i => (1/√(normSq (rawDir β w m)))*rawDir β w m i

theorem raw_norm (β : Fin n → ℕ) (hw : normSq w=1) (hm : 0 < m) :
    normSq (rawDir β w m)=1+(pairing β w)^2/m := by
  rw [rawDir,pad_norm,hw]
  field_simp

theorem clean_unit (β : Fin n → ℕ) (hw : normSq w=1) (hm : 0 < m) :
    normSq (cleanDir β w m)=1 := by
  have ht : 0 < normSq (rawDir β w m) := by rw [raw_norm β hw hm]; positivity
  unfold cleanDir
  rw [QI.scaled_norm,div_pow,sq_sqrt ht.le]
  field_simp

theorem clean_orth (β : Fin n → ℕ) (w : Vec n) (hm : 0 < m) :
    QI.orth (coeffs (pad β 1 m)) (cleanDir β w m) := by
  apply QI.scaled_orth
  change pairing (pad β 1 m) (rawDir β w m)=0
  rw [rawDir,pad_pair,mul_div_cancel₀ _ (by positivity),add_neg_cancel]

theorem raw_lim (β : Fin n → ℕ) (hw : normSq w=1) :
    Tendsto (fun m => 1/√(normSq (rawDir β w m))) atTop (𝓝 1) := by
  have hh := ((tendsto_natCast_atTop_atTop.const_div_atTop ((pairing β w)^2)).const_add 1).sqrt
  rw [add_zero,sqrt_one] at hh
  have ht := hh.inv₀ one_ne_zero
  rw [inv_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [raw_norm β hw hm,one_div]

theorem clean_linear (β : Fin n → ℕ) (hw : normSq w=1) :
    Tendsto (fun m => linearTerm (pad β 1 m) (cleanDir β w m)) atTop (𝓝 (linearTerm β w)) := by
  have ht := (raw_lim β hw).mul_const (linearTerm β w)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards with m
  have he (d : Vec (n+m)) (x : ℝ) : linearTerm (pad β 1 m) (fun i => x*d i) =
      x*linearTerm (pad β 1 m) d := by
    unfold linearTerm; rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold cleanDir
  rw [he,rawDir,pad_linear]

theorem clean_moment (β : Fin n → ℕ) (hw : normSq w=1) :
    Tendsto (fun m => moment (cleanDir β w m)) atTop (𝓝 (moment w)) := by
  have hh : Tendsto (fun m => moment (rawDir β w m)) atTop (𝓝 (moment w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have he := (tendsto_natCast_atTop_atTop.const_div_atTop ((pairing β w)^2)).sqrt
    rw [sqrt_zero] at he
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hh := moment_diff (rawDir β w m) (pad w 0 m)
    rw [pad_moment,rawDir,pad_difference] at hh
    rw [Real.dist_eq,rawDir]
    convert hh using 2
    field_simp
  have ht := (raw_lim β hw).abs.mul hh
  rw [abs_one,one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun m => (moment_mul _ _).symm)

structure Extension (o : Bool) (kₙ : ι → ℕ)
    (bq : (i : ι) → Fin (N i) → ℕ) (W : (i : ι) → Vec (N i)) (B l M : ℝ)
    (F : Filter ι) : Prop where
  parity : ∀ᶠ i in F, phaseParity o (lift (bq i))
  width : ∀ᶠ i in F, (size (bq i):ℝ)=kₙ i+B
  toll : ∀ᶠ i in F, H (bq i)=B
  orth : ∀ᶠ i in F, QI.orth (coeffs (bq i)) (W i)
  unit : ∀ᶠ i in F, normSq (W i)=1
  linear : Tendsto (fun i => linearTerm (bq i) (W i)) F (𝓝 l)
  first : Tendsto (fun i => moment (W i)) F (𝓝 M)

theorem Pattern.extend (hp : Pattern β w) (ha : AtWalk o xₙ kₙ F) :
    ∃ (N : ι → ℕ) (bq : (i : ι) → Fin (N i) → ℕ) (W : (i : ι) → Vec (N i)),
      Extension o kₙ bq W (H β) (linearTerm β w) (moment w) F := by
  obtain ⟨j,hj⟩ := charge_even β
  have hn : 0 ≤ (j:ℝ) := by linarith only [hj,hp.pos]
  have hz : (0:ℤ) ≤ j := by exact_mod_cast hn
  have he : H β=2*(j.toNat:ℝ) := by rw [hj,← Int.cast_natCast,Int.toNat_of_nonneg hz]
  let m := fun i => kₙ i+2*j.toNat-size β
  have hm : Tendsto m F atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [ha.grow.eventually (eventually_ge_atTop (size β+r))] with i hi
    unfold m
    omega
  have hs : ∀ᶠ i in F, size (pad β 1 (m i))=kₙ i+2*j.toNat := by
    filter_upwards [ha.grow.eventually (eventually_ge_atTop (size β))] with i hi
    rw [(pad_unit _ _).1]
    unfold m
    omega
  refine ⟨fun i => n+m i,fun i => pad β 1 (m i),fun i => cleanDir β w (m i),
    ?_,?_,Eventually.of_forall (fun _ => (pad_unit _ _).2),?_,?_,
    (clean_linear β hp.unit).comp hm,(clean_moment β hp.unit).comp hm⟩
  · filter_upwards [ha.parity,hs] with i hi hh
    apply parity_size
    rw [hh]
    cases o
    · exact Even.add hi (even_two_mul _)
    exact Odd.add_even hi (even_two_mul _)
  · filter_upwards [hs] with i hi
    rw [hi,he]; push_cast; rfl
  · exact (hm.eventually (eventually_gt_atTop 0)).mono fun _ hi => clean_orth β w hi
  exact (hm.eventually (eventually_gt_atTop 0)).mono fun _ hi => clean_unit β hp.unit hi

end SmallCaps.Grid

