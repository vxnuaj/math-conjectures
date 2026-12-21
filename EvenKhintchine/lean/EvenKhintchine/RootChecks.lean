import EvenKhintchine.RootBox

noncomputable section
namespace EK.SqrtChord

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

theorem interval_1322 : Check (1322/1000) (1380/1000) (15500000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_1380 : Check (1380/1000) (1500/1000) (9000000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_1500 : Check (1500/1000) (1660/1000) (5000000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_1660 : Check (1660/1000) (1850/1000) (2200000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_1850 : Check (1850/1000) (2000/1000) (800000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2000 : Check (2000/1000) (2100/1000) (220000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2100 : Check (2100/1000) (2170/1000) (70000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2170 : Check (2170/1000) (2210/1000) (20000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2210 : Check (2210/1000) (2240/1000) (4000/1000000000) := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2240 : Check (2240/1000) (2260/1000) 0 := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2260 : Check (2260/1000) (2290/1000) 0 := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2290 : Check (2290/1000) (2330/1000) 0 := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2330 : Check (2330/1000) (2380/1000) 0 := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

theorem interval_2380 : Check (2380/1000) (2450/1000) 0 := by
  intro t ht
  unfold witness combi lead coeff1 coeff2 lowY highY
  ring_nf
  positivity

end EK.SqrtChord
