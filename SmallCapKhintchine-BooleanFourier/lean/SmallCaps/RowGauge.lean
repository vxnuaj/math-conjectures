import SmallCaps.SpillUniform

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Slice

theorem spill_id (t b y : ℝ) :
    |t*b-y|-sg b*(t*b-y) = spill t b y := by
  unfold spill sg
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h,if_pos h,one_mul,one_mul]
    rw [abs_eq_max_neg]
    grind
  rcases h.eq_or_lt with h|h
  · subst b; norm_num [abs_eq_max_neg]; grind
  rw [abs_of_neg h,if_neg h.not_ge,abs_eq_max_neg]
  ring_nf
  grind

theorem moment_split (hn : Near d s h) (hv : 0 < v) :
    let w : Vec n := fun i => -1/v*remainder d s h i
    moment d = mass s d*u s.card +
      v * E (fun x => spill (h/v) (plain s x) (lin w x)) := by
  intro w
  have h₁ (x : Cube n) : lin d (reflect d x) = v*(h/v*plain s x - lin w x) := by
    unfold w
    rw [tilt_lin,← residual_lin]
    field_simp
    ring
  have h₂ (x : Cube n) :
      |lin d (reflect d x)|-sg (block s d (reflect d x))*lin d (reflect d x) =
        v*spill (h/v) (plain s x) (lin w x) := by
    rw [h₁,block_reflect,abs_mul,abs_of_pos hv,← spill_id]
    ring
  rw [← block_correlation d (s:=s) rfl hn.odd,← sub_eq_iff_eq_add',
      moment,← E_sub,← E_mul,E,E,← Equiv.sum_comp (reflect d)]
  simp_rw [h₂]

/-- Scalar data of a nonflat near row above the next walk. The residual
length is v and the head-to-residual ratio is t. -/
structure Gauge (k : ℕ) (c v t p z : ℝ) : Prop where
  odd : Odd k
  cos : 1/2 ≤ c
  rad : 0 < v
  circle : c^2+v^2=1
  slope : c=√(k:ℝ)*(v*t)
  excess : 0 ≤ p
  value : z=M k*c+v*p
  near : z ≤ M k*(1+c)/2
  outside : M (k+2)<z

theorem near_geometry (hn : Near d s h) (hd : normSq d = 1) :
    let c := √(s.card:ℝ)*h
    flatDistanceSq d s = 2*(1-c) ∧
    mass s d * u s.card=M s.card*c ∧
    c^2+normSq (remainder d s h) = 1 := by
  have hk := hn.odd.pos
  intro c
  unfold c
  refine ⟨?_,?_,?_⟩
  · rw [flatDistanceSq,hn.mean]
    field_simp
    linarith only [congrArg (fun z => z*h) (sq_sqrt (Nat.cast_nonneg (α:=ℝ) s.card))]
  · rw [hn.mean,M]
    linarith only [congrArg (fun z => z*h*u s.card) (sq_sqrt (Nat.cast_nonneg (α:=ℝ) s.card))]
  rw [mul_pow,sq_sqrt (by positivity),add_comm]
  exact residual_energy hd hn

theorem extract (hn : Near d s h) (hd : normSq d = 1) (hp : M (s.card+2) < moment d)
    (hne : flatDistanceSq d s ≠ 0) :
    ∃ (c v t : ℝ) (w : Vec n), normSq w = 1 ∧ flatDistanceSq d s = 2*(1-c) ∧
      Gauge s.card c v t (E (fun x => spill t (plain s x) (lin w x))) (moment d) := by
  let c := √(s.card:ℝ)*h
  let v := √(normSq (remainder d s h))
  let w : Vec n := fun i => -1/v*remainder d s h i
  obtain ⟨hdist,hcorr,hcircle⟩ := near_geometry hn hd
  have hr : 1/2 ≤ c := by unfold c; linarith only [hn.root_lower hd]
  have hu : 0 ≤ normSq (remainder d s h) := by unfold normSq; positivity
  have hx : c ≠ 1 := by intro hc; unfold c at hc; rw [hdist,hc] at hne; norm_num at hne
  have hv : 0 < v := sqrt_pos_of_pos (hu.lt_of_ne (by
    intro h
    have h₂ : c^2 = 1 := by linarith only [hcircle,h]
    exact hx ((sq_eq_sq₀ (by linarith : 0 ≤ c) zero_le_one).mp (by simpa using h₂))))
  have hs : v^2 = normSq (remainder d s h) := sq_sqrt hu
  have hs' := joint_loss hd hn (f:=fun x => sg (lin d x)) (fun _ => sg_bound _)
  simp only [sg_mul,hdist] at hs'
  have h₁ : 0 ≤ E (fun x => |sg (lin d x)-sg (block s d x)|) := by unfold E; positivity
  refine ⟨c,v,h/v,w,?_,hdist,hn.odd,hr,hv,?_,?_,?_,?_,?_,hp⟩
  · unfold w
    rw [tilt_norm,← hs]
    field_simp
  · rw [hs];exact hcircle
  · rw [mul_div_cancel₀ _ hv.ne']
  · unfold E spill; positivity
  · rw [← hcorr]
    exact moment_split hn hv
  unfold moment c
  linarith only [hs',mul_nonneg hn.pos.le h₁]

end SmallCaps.RowSharp

