import SmallCaps.GridUnique

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

def costs (o : Bool) (A : Vec n) :=
  {v : ℝ | ∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧ phaseCost o A r p=v}
def best (o : Bool) (A : Vec n) := sInf (costs o A)

theorem cost_set_nn (h : x ∈ costs o A) : 0 ≤ x := by
  obtain ⟨r,_,p,_,rfl⟩ := h
  exact cost_nn _ _ _ _

theorem best_nn (o : Bool) (A : Vec n) : 0 ≤ best o A := by
  by_cases hs : (costs o A).Nonempty
  · exact le_csInf hs (fun _ h => cost_set_nn h)
  rw [best,Set.not_nonempty_iff_eq_empty.mp hs,Real.sInf_empty]

theorem best_le (A : Vec n) (hr : 0 < r) (hp : phaseParity o p) :
    best o A ≤ phaseCost o A r p :=
  csInf_le (s := costs o A) ⟨0,fun _ h => cost_set_nn h⟩ ⟨r,hr,p,hp,rfl⟩

theorem Form.budget_mem (Hf : Form A β a w) (hp : phaseParity o (lift β)) (hb : 0 < b) :
    budget o (size β) a (anchored A β a) b ∈ costs o A := by
  have hr := Hf.radius_pos
  refine ⟨radius β a/b,div_pos hr hb,lift β,hp,?_⟩
  rw [Hf.cost _ (by positivity),div_div_eq_mul_div,mul_div_cancel_left₀ _ hr.ne']

theorem Form.budget_le (Hf : Form A β a w) (hp : phaseParity o (lift β)) (hb : 0 < b) :
    best o A ≤ budget o (size β) a (anchored A β a) b :=
  csInf_le ⟨0,fun _ h => cost_set_nn h⟩ (Hf.budget_mem hp hb)

theorem budget_one (o : Bool) (k : ℕ) (ha : 0 ≤ a) (x : ℝ) :
    budget o k a x 1=|x-1|+QI.power o a := by
  rw [budget,one_pow,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one,
    zero_add,one_mul,sqrt_sq ha]

theorem budget_cont (o : Bool) (k : ℕ) (a x : ℝ) : Continuous (budget o k a x) := by
  unfold budget QI.power
  cases o <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop

theorem Form.minimum (Hf : Form A β a w) (hp : phaseParity o (lift β))
    (ht : theta β ≤ 1) (ha : a ≤ 1/100)
    (hc : |anchored A β a-1|+QI.power o a ≤ 1/100) :
    ∃ b ∈ Set.Icc (1/2:ℝ) 2, best o A=budget o (size β) a (anchored A β a) b ∧
      IsLeast (costs o A) (best o A) ∧
      ∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseCost o A r p ≤ best o A → p=lift β := by
  have h1 : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMinOn ⟨1,h1⟩
    (budget_cont o (size β) a (anchored A β a)).continuousOn
  have hle := (hm h1).trans ((budget_one o (size β) Hf.nn _).le.trans hc)
  have hh : |anchored A β a-1| ≤ 1/100 :=
    (le_add_of_nonneg_right (QI.power_nn _ Hf.nn)).trans hc
  have hl : IsLeast (costs o A) (budget o (size β) a (anchored A β a) b) := by
    refine ⟨Hf.budget_mem hp ((by norm_num : (0:ℝ)<1/2).trans_le hb.1),?_⟩
    rintro y ⟨r,hr,p,_,rfl⟩
    rcases le_total (1/100) (phaseCost o A r p) with h|h
    · exact hle.trans h
    obtain ⟨rfl',hs⟩ := Hf.unique ht ha hh hr h
    rw [rfl',Hf.cost o hr]
    exact hm hs
  have he : best o A=budget o (size β) a (anchored A β a) b := hl.csInf_eq
  exact ⟨b,hb,he,he.symm ▸ hl,fun r hr p hu =>
    (Hf.unique ht ha hh hr (hu.trans (he.le.trans hle))).1⟩

theorem Chart.fourth (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => SmallCaps.fourth (D i)) F (𝓝 0) := by
  apply Hc.fourth_lim.congr'
  filter_upwards [Hc.eq] with i hi
  rw [hi,reflect_four]

theorem Chart.anchor_lim (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => anchored (D i) (bq i) (aₙ i)) F (𝓝 1) := by
  have h := Hc.unitQ_lim.add (Hc.fourth.mul (Hc.small.pow 2))
  rw [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [Hc.form] with i hi
  exact hi.anchor_eq.symm


theorem Chart.anchor_err (Hc : Chart o D bq aₙ W F) (o' : Bool) :
    (fun i => anchored (D i) (bq i) (aₙ i)-1-theta (bq i))
      =o[F] (fun i => scale o' (bq i) (aₙ i)) := by
  have hs : ∀ᶠ i in F, |aₙ i^2| ≤ 1*scale o' (bq i) (aₙ i) := by
    filter_upwards [Hc.nn,Hc.small.eventually_le_const zero_lt_one] with i ha hb
    rw [abs_of_nonneg (sq_nonneg _),one_mul]
    exact scale_sq _ _ ha hb
  apply ((Hc.q_change o').add (small_times Hc.fourth hs)).congr' _ EventuallyEq.rfl
  filter_upwards [Hc.form] with i hi
  rw [hi.anchor_eq]
  ring

theorem Chart.one_lim (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => |anchored (D i) (bq i) (aₙ i)-1|+QI.power o (aₙ i)) F (𝓝 0) := by
  have hh := (Hc.anchor_lim.sub_const 1).abs.add (Hc.tiny.sub Hc.light)
  rw [sub_self,abs_zero,sub_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards with i
  rw [scale,add_sub_cancel_left]

theorem Chart.best_lim (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => best o (D i)) F (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => best_nn _ _) _ Hc.one_lim
  filter_upwards [Hc.form,Hc.parity] with i hi hp
  exact (hi.budget_le hp zero_lt_one).trans (budget_one _ _ hi.nn _).le

theorem Chart.minimum (Hc : Chart o D bq aₙ W F) :
    ∀ᶠ i in F, ∃ b ∈ Set.Icc (1/2:ℝ) 2,
      best o (D i)=budget o (size (bq i)) (aₙ i) (anchored (D i) (bq i) (aₙ i)) b ∧
      IsLeast (costs o (D i)) (best o (D i)) ∧
      ∀ r : ℝ, 0 < r → ∀ p : Fin (N i) → ℤ, phaseCost o (D i) r p ≤ best o (D i) →
        p=lift (bq i) := by
  filter_upwards [Hc.form,Hc.parity,Hc.load,Hc.small.eventually_le_const
    (by norm_num : (0:ℝ)<1/100),Hc.one_lim.eventually_le_const
      (by norm_num : (0:ℝ)<1/100)] with i hi hp ht ha hc
  exact hi.minimum hp ht ha hc

end SmallCaps.Grid

