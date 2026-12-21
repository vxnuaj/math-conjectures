/- A positive-support family with independently perturbed ceilings. -/
import Msverify.K3.Live.DirectFailure

namespace Msverify.K3.Direct.Failure.Family

open Q2.JointFractional ExternalInputs

structure Params where
  D : ℝ
  B : ℝ
  r : ℝ
  zeta : ℝ
  pos : 0 < B
  hr : 0 ≤ r
  hz : 0 ≤ zeta
  gap : 2*B + r + zeta < D

noncomputable section
variable (p : Params)

def I : K3Instance tail head where
  source := K.source
  terminal := K.terminal
  demand i := if i = 2 then p.B else p.D
  dag := K.dag
  terminal_ne_source := K.terminal_ne_source
  demand_pos i := by split <;> linarith [p.pos,p.gap,p.hr,p.hz]
  demand_order₁₂ := le_rfl
  demand_order₂₃ := by
    change p.B ≤ p.D
    linarith [p.pos,p.gap,p.hr,p.hz]

def alt : Routing tail head K.source K.terminal := triple (second 0) (first 1) (barred 2)

def share (i : Fin 3) := if i = 0 then p.B + p.zeta else if i = 1 then p.B + p.r else p.B

def Y : K3FractionalFlow tail head (I p) where
  commodity i a := share p i * (barred i).flow a +
    ((I p).demand i - share p i) * (alt i).flow a
  nonneg i a := by
    have h : 0 ≤ share p i ∧ share p i ≤ (I p).demand i := by
      fin_cases i <;> simp +decide [share,I] <;>
        (try constructor) <;> linarith [p.pos,p.gap,p.hr,p.hz]
    exact add_nonneg (mul_nonneg h.1 (by exact_mod_cast (barred i).flow_nonneg a))
      (mul_nonneg (sub_nonneg.mpr h.2) (by exact_mod_cast (alt i).flow_nonneg a))
  divergence i v := by
    have hadd (f g : A → ℝ) : div tail head (fun a => f a + g a) v =
        div tail head f v + div tail head g v := by
      simp only [div,Finset.sum_add_distrib]
      ring
    rw [hadd,(barred i).real_div_smul,(alt i).real_div_smul]
    change _ = realEndpointBalance K.source (K.terminal i) ((I p).demand i) v
    unfold realEndpointBalance
    split_ifs <;> ring

def load (a : A) : ℝ :=
  if a = 0 then 2*p.D - p.r else
  if a = 1 then p.B + p.r else
  if a = 2 then 2*p.D - p.B - p.r - p.zeta else
  if a = 3 then p.B + p.zeta else
  if a = 4 then p.D - p.zeta else
  if a = 5 then p.D - p.B - p.r else
  if a = 6 then p.D - p.B - p.zeta else p.B

theorem data (a : A) : (Y p).aggregate a = load p a := by
  have tab : ∀ e : A, (barred 0).flow e = (if e = 0 ∨ e = 3 then 1 else 0) ∧
      (barred 1).flow e = (if e = 1 then 1 else 0) ∧
      (barred 2).flow e = (if e = 0 ∨ e = 2 ∨ e = 4 ∨ e = 7 then 1 else 0) ∧
      (alt 0).flow e = (if e = 0 ∨ e = 2 ∨ e = 4 ∨ e = 6 then 1 else 0) ∧
      (alt 1).flow e = (if e = 0 ∨ e = 2 ∨ e = 5 then 1 else 0) := by decide +kernel
  obtain ⟨h0,h1,h2,k0,k1⟩ := tab a
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  simp only [Y,share,I,h0,h1,h2,k0,k1]
  fin_cases a <;> simp +decide [load] <;> ring

theorem positive (a : A) : 0 < (Y p).aggregate a := by
  rw [data]
  unfold load
  split_ifs <;> linarith [p.pos,p.gap,p.hr,p.hz]

theorem band : (I p).d1 + (I p).d3 < (Y p).aggregate 2 ∧
    (Y p).aggregate 2 < 2*(I p).d2 := by
  rw [data]
  change p.D + p.B < 2*p.D - p.B - p.r - p.zeta ∧
    2*p.D - p.B - p.r - p.zeta < 2*p.D
  constructor <;> linarith [p.pos,p.gap,p.hr,p.hz]

theorem impossible : ¬ ∃ N, Rounded (Y p) N ∧
    STCutCondition tail head (I p).source ((I p).terminal 2) 1 (available (Y p) N) := by
  rintro ⟨N,h,test⟩
  have hs : N 0 ≤ 2 := by
    apply (h.thresholds 0).2.1
    rw [data]
    change 2*p.D - p.r ≤ 2*p.D
    linarith [p.hr]
  have hu : N 4 ≤ 1 := by
    apply (h.thresholds 4).1
    rw [data]
    change p.D - p.zeta ≤ p.D
    linarith [p.hz]
  have hb := bottleneck h.divs hs hu
  have hh := test {0,1,4,5} (show K.source ∈ ({0,1,4,5} : Finset V) by decide)
    (show K.terminal 2 ∉ ({0,1,4,5} : Finset V) by decide)
  rw [show outCut tail head {0,1,4,5} = {2} by decide +kernel,
      Finset.sum_singleton,available] at hh
  split at hh
  · omega
  · exact ‹¬ Forbidden (Y p) N 2› ⟨by omega,(band p).1⟩

theorem strict_rows (hr : 0 < p.r) (hz : 0 < p.zeta) (a : A) :
    (0 < (Y p).aggregate a ∧ (Y p).aggregate a < p.D) ∨
    (p.D < (Y p).aggregate a ∧ (Y p).aggregate a < 2*p.D) := by
  rw [data]
  unfold load
  split_ifs <;> first
    | left; constructor <;> linarith [p.pos,p.gap]
    | right; constructor <;> linarith [p.pos,p.gap]

theorem success : FinalGood tail head (Y p) first := by
  intro a
  have tab : ∀ e : A, (first 0).flow e = (if e = 0 ∨ e = 3 then 1 else 0) ∧
      (first 1).flow e = (if e = 0 ∨ e = 2 ∨ e = 5 then 1 else 0) ∧
      (first 2).flow e = (if e = 0 ∨ e = 2 ∨ e = 4 ∨ e = 7 then 1 else 0) := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := tab a
  rw [routingLoad,Fin.sum_univ_three,data]
  change |p.D*((first 0).flow a : ℝ) + p.D*((first 1).flow a : ℝ) +
    p.B*((first 2).flow a : ℝ) - load p a| ≤ p.D
  rw [h0,h1,h2,abs_le]
  fin_cases a <;> simp +decide [load] <;>
    (try constructor) <;> linarith [p.pos,p.gap,p.hr,p.hz]

/-- For any two positive demands with this gap, one can also avoid every
integer normalized load. Nondivisibility is needed only to select the open regime. -/
theorem family (D B : ℝ) (hb : 0 < B) (hd : 2*B < D) :
    ∃ (J : K3Instance tail head) (Z : K3FractionalFlow tail head J),
      Function.Injective J.terminal ∧ J.d1 = D ∧ J.d2 = D ∧ J.d3 = B ∧
      (J.OpenRegime ↔ 0 < D - (⌊D / B⌋ : ℝ)*B) ∧
      (∀ a, (0 < Z.aggregate a ∧ Z.aggregate a < D) ∨
        (D < Z.aggregate a ∧ Z.aggregate a < 2*D)) ∧
      (∃ a, D+B < Z.aggregate a ∧ Z.aggregate a < 2*D) ∧
      (¬ ∃ N, Rounded Z N ∧ STCutCondition tail head J.source (J.terminal 2) 1 (available Z N)) ∧
      ∃ q : Routing tail head J.source J.terminal, FinalGood tail head Z q := by
  have h : 0 < (D-2*B)/3 := by linarith
  let f : Params := ⟨D,B,(D-2*B)/3,(D-2*B)/3,hb,h.le,h.le,by linarith⟩
  exact ⟨I f,Y f,regime.1,rfl,rfl,rfl,Iff.rfl,strict_rows f h h,⟨2,band f⟩,
    impossible f,first,success f⟩

end
end Msverify.K3.Direct.Failure.Family
