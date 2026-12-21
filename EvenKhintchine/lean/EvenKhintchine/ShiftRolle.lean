import EvenKhintchine.Hermite
import EvenKhintchine.AbsPower

noncomputable section
namespace EK.Five
open Real Set
variable {f g h i : ℝ → ℝ} {x y : ℝ}

def D0 (f g : ℝ → ℝ) : Prop := ∀ x, 0 ≤ x → HasDerivAt f (g x) x

theorem D0.between (df : D0 f g) (hx : 0 ≤ x) (hxy : x < y) (fx : f x = 0) (fy : f y = 0) :
    ∃ u ∈ Ioo x y, g u = 0 :=
  exists_hasDerivAt_eq_zero hxy (fun t ht => (df t (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fx.trans fy.symm) (fun t ht => df t (hx.trans ht.1.le))

theorem D0.twice (df : D0 f g) (dg : D0 g h) (dh : D h i)
    (f0 : f 0 = 0) (f1 : f 1 = 0) (g0 : g 0 = 0) (g1 : g 1 = 0) :
    ∃ u ∈ Ioo (0:ℝ) 1, i u = 0 := by
  obtain ⟨r,hr,fr⟩ := df.between le_rfl zero_lt_one f0 f1
  obtain ⟨s,hs,fs⟩ := dg.between le_rfl hr.1 g0 fr
  obtain ⟨t,ht,ft⟩ := dg.between hr.1.le hr.2 fr g1
  obtain ⟨u,hu,fu⟩ := dh.between hs.1 (hs.2.trans ht.1) fs ft
  exact ⟨u,⟨hs.1.trans hu.1,hu.2.trans ht.2⟩,fu⟩

theorem D0.four (dg : D0 g h) (dh : D h i) (hi : StrictMonoOn i (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (g0 : g 0 = 0) (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) : False := by
  obtain ⟨r,hr,fr⟩ := dg.between le_rfl ha g0 ga
  obtain ⟨s,hs,fs⟩ := dg.between ha.le hb ga gb
  obtain ⟨t,ht,ft⟩ := dg.between (ha.trans hb).le hc gb gc
  obtain ⟨u,hu,fu⟩ := dh.between hr.1 (hr.2.trans hs.1) fr fs
  obtain ⟨v,hv,fv⟩ := dh.between (ha.trans hs.1) (hs.2.trans ht.1) fs ft
  have h0 := hr.1.trans hu.1
  have h1 := hu.2.trans hv.1
  exact (hi (mem_Ioi.mpr h0) (mem_Ioi.mpr (h0.trans h1)) h1).ne (fu.trans fv.symm)

theorem D0.no_extra (df : D0 f g) (dg : D0 g h) (dh : D h i)
    (hi : StrictMonoOn i (Ioi 0))
    (f0 : f 0 = 0) (f1 : f 1 = 0) (g0 : g 0 = 0) (g1 : g 1 = 0)
    (hx : 0 < x) (hx1 : x ≠ 1) (fx : f x = 0) : False := by
  rcases lt_or_gt_of_ne hx1 with he|he
  · obtain ⟨r,hr,fr⟩ := df.between le_rfl hx f0 fx
    obtain ⟨s,hs,fs⟩ := df.between hx.le he fx f1
    exact dg.four dh hi hr.1 (hr.2.trans hs.1) hs.2 g0 fr fs g1
  obtain ⟨r,hr,fr⟩ := df.between le_rfl zero_lt_one f0 f1
  obtain ⟨s,hs,fs⟩ := df.between zero_le_one he f1 fx
  exact dg.four dh hi hr.1 hr.2 hs.1 g0 fr g1 fs

def shiftErr (a b A B C L E p w x : ℝ) := poly A B C L E 0 x - w*(a+b*x)^p

theorem shift_deriv (a b A B C L E p w : ℝ) {x : ℝ} (hx : a+b*x ≠ 0 ∨ 1 ≤ p) :
    HasDerivAt (shiftErr a b A B C L E p w)
      (shiftErr a b B (2*C) (3*L) (4*E) 0 (p-1) (w*b*p) x) x := by
  have h := hasDerivAt_id' x
  have hh := ((((((h.const_mul B).const_add A).add ((h.pow 2).const_mul C)).add
    ((h.pow 3).const_mul L)).add ((h.pow 4).const_mul E)).add ((h.pow 5).const_mul 0)).sub
      ((((h.const_mul b).const_add a).rpow_const (p:=p) hx).const_mul w)
  unfold shiftErr poly
  convert! hh using 1
  norm_num;ring

end EK.Five
