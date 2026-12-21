/- Exact controls against weakened lower formulas. See Dual.md. -/
import Msverify.K3.Q2.Relaxed

namespace Msverify.K3.Q2.Relaxed
open Selectors JointFractional Crossing Dual
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

namespace Five

def S : Sample (Fin 5) (Fin 6) where
  tail := ![0,0,0,1,1,2]
  head := ![1,2,4,2,3,3]
  s := 0
  t := ![2,3,4]
  d := ![9,8,5]
  D := 288
  u := ![![80,208,0,80,0,0],![288,0,0,189,99,189],![0,0,288,0,0,0]]
  rules := ⟨[4],[1,2,3,5],[0],![1,0,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5]
  tab := ![[[]],[[0]],[[1],[0,3]],[[0,4],[1,5],[0,3,5]],[[2]]]

theorem sound : S.Sound := by
  constructor
  · exact ⟨Fin.val,by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

def L : Fin 6 → ℤ := ![2,0,0,0,0,1]
def N : Fin 6 → ℤ := ![2,0,1,2,0,1]

theorem blocks : Blocks sound.X L N := by
  apply obstruction sound L N ([1],[0,4],[2]) (level sound L (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (fun he => (by decide : L 0 ≠ S.rules.lower 0) (congrFun he 0))
    (by decide +kernel) ![0,-1,0,-1,0] ![0,-1,-1,-2,0]
    ![1,0,0,0,0,1] ![0,0,0,1,0,0]
  · constructor <;> intro a <;> fin_cases a <;>
      simp +decide [blueCost,redCost,flag,Rules.M,Rules.T,S] ; norm_num
  · simp +decide [value,flag,Rules.M,Rules.T,S,blueDemand,redDemand,Endpoint.blue,
      endpointBalance,realEndpointBalance,L,Fin.sum_univ_succ]

theorem positive : ∀ a, 0 < sound.X.aggregate a := sound.full_support (by decide +kernel)

end Five

namespace Six

def S : Sample (Fin 6) (Fin 7) where
  tail := ![0,0,0,1,1,2,3]
  head := ![1,2,5,2,3,3,4]
  s := 0
  t := ![3,4,5]
  d := ![9,8,5]
  D := 32
  u := ![![16,16,0,0,16,16,0],![31,1,0,30,1,31,32],![0,0,32,0,0,0,0]]
  rules := ⟨[1,4],[2,3],[0,5],![1,0,0,0,0,1,0]⟩
  arcs := [0,1,2,3,4,5,6]
  tab := ![[[]],[[0]],[[1],[0,3]],[[0,4],[1,5],[0,3,5]],
    [[0,4,6],[1,5,6],[0,3,5,6]],[[2]]]

theorem sound : S.Sound := by
  constructor
  · exact ⟨Fin.val,by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

def L : Fin 7 → ℤ := ![2,0,0,0,0,2,0]
def N : Fin 7 → ℤ := ![2,0,1,2,0,2,1]

theorem blocks : Blocks sound.X L N ∧ Extras sound.X L := by
  refine ⟨?_,extras sound L (by decide +kernel)⟩
  apply obstruction sound L N ([0,4],[1,5,6],[2]) (level sound L (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (fun he => (by decide : L 0 ≠ S.rules.lower 0) (congrFun he 0))
    (by decide +kernel) ![0,-1,0,-1,-1,0] ![0,-1,-1,-2,-2,0]
    ![1,0,0,0,0,1,0] ![0,0,0,1,0,0,0]
  · constructor <;> intro a <;> fin_cases a <;>
      simp +decide [blueCost,redCost,flag,Rules.M,Rules.T,S] ; norm_num
  · simp +decide [value,flag,Rules.M,Rules.T,S,blueDemand,redDemand,Endpoint.blue,
      endpointBalance,realEndpointBalance,L,Fin.sum_univ_succ] ; norm_num

theorem positive : ∀ a, 0 < sound.X.aggregate a := sound.full_support (by decide +kernel)

end Six

end Msverify.K3.Q2.Relaxed
