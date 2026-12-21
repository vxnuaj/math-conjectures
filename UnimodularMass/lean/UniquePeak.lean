import PeakMaximum
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}
    {p q : Vec n → ℝ} {P : Fin n → Law} {z : Param n}

theorem uniqueMax (hp : p ∈ projectClass A I b) (hq : q ∈ projectClass A I b)
    (mp : IsMaxOn entropy (projectClass A I b) p) (mq : IsMaxOn entropy (projectClass A I b) q) :
    p = q := by
  let t : ℝ := 1/2
  have tp : 0 < t := by norm_num [t]
  have eq : t+t = 1 := by norm_num [t]
  let w (x) := t * p x + t * q x
  have m (i : Fin n) : HasSum (fun x => (x i:ℝ)*w x) (t*avg p i+t*avg q i) := by
    refine (((hp.1.coord i).hasSum.mul_left t).add
      ((hq.1.coord i).hasSum.mul_left t)).congr_fun fun x => ?_
    unfold w; ring
  have hw : w ∈ projectClass A I b := by
    refine ⟨⟨⟨fun x => add_nonneg (mul_nonneg tp.le (hp.1.nn x)) (mul_nonneg tp.le (hq.1.nn x)),
      ?_⟩,fun i => (m i).summable⟩,fun x nx i => ?_,?_⟩
    · simpa only [mul_one,eq] using (hp.1.norm.mul_left t).add (hq.1.norm.mul_left t)
    · by_cases e : p x = 0
      · exact hq.2.1 x (fun z => nx (by simp [w,e,z])) i
      exact hp.2.1 x e i
    have a : avg w = t • avg p + t • avg q := funext fun i => (m i).tsum_eq
    rw [a,mulVec_add,mulVec_smul,mulVec_smul,hp.2.2,hq.2.2,← add_smul,eq,one_smul]
  by_contra ne
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have s := (hp.1.entSum.mul_left t).add (hq.1.entSum.mul_left t)
  have e := s.summable.tsum_lt_tsum (fun y => concaveOn_negMulLog.2
      (show p y ∈ Set.Ici (0:ℝ) from hp.1.nn y) (show q y ∈ Set.Ici (0:ℝ) from hq.1.nn y)
      tp.le tp.le eq)
    (strictConcaveOn_negMulLog.2 (show p x ∈ Set.Ici (0:ℝ) from hp.1.nn x)
      (show q x ∈ Set.Ici (0:ℝ) from hq.1.nn x) hx tp tp eq) hw.1.entSum.summable
  simp only [smul_eq_mul] at e
  rw [s.tsum_eq] at e
  change t*entropy p+t*entropy q < entropy w at e
  unfold t at e
  linarith [show entropy w ≤ entropy p from mp hw,show entropy w ≤ entropy q from mq hw]

/-- Maximum entropy among all joint laws with the given means. Used on
the bracketed region, where productMaximum proves attainment. -/
def value (I : Fin n → Set ℤ) (z : Param n) := sSup (entropy '' fixed I z)

theorem maximumValue (hp : p ∈ fixed I z) (mp : IsMaxOn entropy (fixed I z) p) :
    value I z = entropy p :=
  IsGreatest.csSup_eq ⟨⟨p,hp,rfl⟩,by rintro _ ⟨q,hq,rfl⟩; exact mp hq⟩

theorem maximizeMeans (box : ∀ i, allowed (I i))
    (hp : p ∈ projectClass A I b) (mp : IsMaxOn entropy (projectClass A I b) p) :
    avg p ∈ realFiber A I b ∧ IsMaxOn (value I) (realFiber A I b) (avg p) ∧
    value I (avg p) = entropy p := by
  have mx : IsMaxOn entropy (fixed I (avg p)) p := by
    intro q hq
    exact mp ⟨hq.1,hq.2.1,by rw [hq.2.2,hp.2.2]⟩
  have e := maximumValue (p := p) ⟨hp.1,hp.2.1,rfl⟩ mx
  refine ⟨⟨avgBracket hp.1 hp.2.1,hp.2.2⟩,?_,e⟩
  intro y hy
  obtain ⟨v,_,_,_,f,m,_⟩ := productMaximum box hy.1
  change value I y ≤ value I (avg p)
  rw [maximumValue f m,e]
  exact mp ⟨f.1,f.2.1,by rw [f.2.2]; exact hy.2⟩

theorem maximizeProjected (box : ∀ i, allowed (I i))
    (hz : z ∈ realFiber A I b) (mz : IsMaxOn (value I) (realFiber A I b) z)
    (hp : p ∈ fixed I z) (m : IsMaxOn entropy (fixed I z) p) :
    p ∈ projectClass A I b ∧ IsMaxOn entropy (projectClass A I b) p := by
  refine ⟨⟨hp.1,hp.2.1,by rw [hp.2.2]; exact hz.2⟩,fun q hq => ?_⟩
  have y : avg q ∈ realFiber A I b := ⟨avgBracket hq.1 hq.2.1,hq.2.2⟩
  obtain ⟨v,_,_,_,f,mx,_⟩ := productMaximum box y.1
  have le : value I (avg q) ≤ value I z := mz y
  rw [maximumValue f mx,maximumValue hp m] at le
  exact (show entropy q ≤ entropy (joint v) from mx ⟨hq.1,hq.2.1,rfl⟩).trans le

end Mass.Rays
