/- Every unrestricted routing induces a rejected local assignment. -/
import Msverify.Counterexample.SevenBound

namespace Msverify.Seven
open C1

abbrev left (e : Local) : Arc := e.castLE (by decide)
abbrev right (e : Local) : Arc := ⟨75 + e.val,by omega⟩

theorem copied : ∀ e, ref (right e) = aim e := by decide +kernel

theorem left_rules (p : Routes) (h : Below p) (hc : y p 0 = 92) :
    Rules (fun i => y p (left i)) := by
  have hi (i : Local) : accepts (aim i) (y p (left i)) := by
    exact screen p h _
  refine ⟨hi,hc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply outer p 1; decide +kernel
  · apply outer p 2; decide +kernel
  · apply outer p 3; decide +kernel
  · apply join p 41; decide +kernel
  · apply join p 43; decide +kernel
  · apply join p 48; decide +kernel
  · apply join p 46; decide +kernel
  · apply join p 45; decide +kernel
  · apply join p 42; decide +kernel
  · apply join p 36; decide +kernel
  · apply join p 40; decide +kernel
  · apply join p 47; decide +kernel
  · apply join p 38; decide +kernel
  · apply join p 31; decide +kernel
  · apply join p 44; decide +kernel
  · apply join p 35; decide +kernel
  · apply join p 39; decide +kernel
  · apply join p 25; decide +kernel
  · apply join p 37; decide +kernel
  · apply join p 34; decide +kernel
  · apply join p 29; decide +kernel
  · apply join p 24; decide +kernel
  · apply join p 33; decide +kernel
  · apply join p 32; decide +kernel
  · apply join p 30; decide +kernel
  · apply join p 12; decide +kernel
  · apply join p 28; decide +kernel
  · apply join p 27; decide +kernel
  · apply join p 14; decide +kernel
  · apply join p 20; decide +kernel
  · apply join p 23; decide +kernel
  · apply join p 22; decide +kernel
  · apply join p 11; decide +kernel
  · apply join p 26; decide +kernel
  · apply join p 21; decide +kernel
  · apply join p 7; decide +kernel
  · apply join p 19; decide +kernel
  · apply join p 10; decide +kernel
  · apply join p 18; decide +kernel
  · apply join p 17; decide +kernel
  · apply join p 9; decide +kernel
  · apply join p 8; decide +kernel
  · apply join p 5; decide +kernel
  · apply join p 16; decide +kernel
  · apply join p 13; decide +kernel
  · apply join p 3; decide +kernel
  · apply join p 6; decide +kernel
  · apply join p 15; decide +kernel
  · apply join p 2; decide +kernel
  · apply join p 1; decide +kernel
  · apply join p 4; decide +kernel

theorem right_rules (p : Routes) (h : Below p) (hc : y p 75 = 92) :
    Rules (fun i => y p (right i)) := by
  have hi (i : Local) : accepts (aim i) (y p (right i)) := by
    rw [← copied]
    exact screen p h _
  refine ⟨hi,hc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply outer p 4; decide +kernel
  · apply outer p 5; decide +kernel
  · apply outer p 6; decide +kernel
  · apply join p 89; decide +kernel
  · apply join p 91; decide +kernel
  · apply join p 96; decide +kernel
  · apply join p 94; decide +kernel
  · apply join p 93; decide +kernel
  · apply join p 90; decide +kernel
  · apply join p 84; decide +kernel
  · apply join p 88; decide +kernel
  · apply join p 95; decide +kernel
  · apply join p 86; decide +kernel
  · apply join p 79; decide +kernel
  · apply join p 92; decide +kernel
  · apply join p 83; decide +kernel
  · apply join p 87; decide +kernel
  · apply join p 73; decide +kernel
  · apply join p 85; decide +kernel
  · apply join p 82; decide +kernel
  · apply join p 77; decide +kernel
  · apply join p 72; decide +kernel
  · apply join p 81; decide +kernel
  · apply join p 80; decide +kernel
  · apply join p 78; decide +kernel
  · apply join p 60; decide +kernel
  · apply join p 76; decide +kernel
  · apply join p 75; decide +kernel
  · apply join p 62; decide +kernel
  · apply join p 68; decide +kernel
  · apply join p 71; decide +kernel
  · apply join p 70; decide +kernel
  · apply join p 59; decide +kernel
  · apply join p 74; decide +kernel
  · apply join p 69; decide +kernel
  · apply join p 55; decide +kernel
  · apply join p 67; decide +kernel
  · apply join p 58; decide +kernel
  · apply join p 66; decide +kernel
  · apply join p 65; decide +kernel
  · apply join p 57; decide +kernel
  · apply join p 56; decide +kernel
  · apply join p 53; decide +kernel
  · apply join p 64; decide +kernel
  · apply join p 61; decide +kernel
  · apply join p 51; decide +kernel
  · apply join p 54; decide +kernel
  · apply join p 63; decide +kernel
  · apply join p 50; decide +kernel
  · apply join p 49; decide +kernel
  · apply join p 52; decide +kernel

theorem discrepancy (p : Routes) : ∃ a, 93 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  rcases center p with e|e
  · exact contradiction _ (left_rules p h e)
  exact contradiction _ (right_rules p h e)

theorem maximum : largest demand = 92 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    unfold demand qty
    split <;> norm_num
  rw [show (92:ℝ) = demand 0 by norm_num [demand,qty]; decide]
  exact Finset.le_sup' demand (Finset.mem_univ _)

theorem failure : Fails tail head source sink demand x := by
  intro r
  obtain ⟨a,ha⟩ := discrepancy r
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! hh
  have hg : (92 : ℝ) < 93 := by norm_num
  exact (not_le.mpr (hg.trans_le ha)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem seven : CounterexampleAt 7 := by
  have hd (i) : 0 < demand i := by
    unfold demand qty
    split <;> norm_num
  exact ⟨Node,Arc,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink,demand,x,acyclic,distinct,off,hd,equation,failure⟩

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 7 :=
  ⟨C1.bounds.1,(failure_iff_ge 7).mp seven⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 7 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (seven.mono hn)

end Msverify.Seven
