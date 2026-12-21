import EvenKhintchine.SlicePowers

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def major6 (N : ℝ) (u : ℕ → ℝ) :=
  3968*N^5*u 10 + 3010*N^5*u 4^2 - 3360*N^5*u 4*u 6 - 2745*N^5*u 4 + 4600*N^5*u 6 - 5848*N^5*u 8 +
    375*N^5 - 2816*N^4*u 10 + 8400*N^4*u 3^2*u 4 - 11500*N^4*u 3^2 - 24080*N^4*u 3*u 4 + 38528*N^4*u 3*u
    5 + 13440*N^4*u 3*u 6 - 32640*N^4*u 3*u 7 + 10980*N^4*u 3 - 45150*N^4*u 4^2 + 20160*N^4*u 4*u 5 +
    35280*N^4*u 4*u 6 + 52155*N^4*u 4 - 16128*N^4*u 5^2 - 27600*N^4*u 5 - 66700*N^4*u 6 + 46784*N^4*u 7
    + 49192*N^4*u 8 - 39680*N^4*u 9 - 8625*N^4 - 7680*N^3*u 10 - 33600*N^3*u 3^3 - 42000*N^3*u 3^2*u 4 +
    195500*N^3*u 3^2 + 142240*N^3*u 3*u 4 - 481600*N^3*u 3*u 5 + 73920*N^3*u 3*u 6 + 209280*N^3*u 3*u 7
    - 150600*N^3*u 3 + 255850*N^3*u 4^2 - 70560*N^3*u 4*u 5 - 240240*N^3*u 4*u 6 - 311340*N^3*u 4 +
    129024*N^3*u 5^2 + 312216*N^3*u 5 + 231420*N^3*u 6 - 342400*N^3*u 7 - 5160*N^3*u 8 + 67840*N^3*u 9 +
    67890*N^3 - 3520*N^2*u 10 + 201600*N^2*u 3^3 + 42000*N^2*u 3^2*u 4 - 932000*N^2*u 3^2 - 33040*N^2*u
    3*u 4 + 1637440*N^2*u 3*u 5 - 577920*N^2*u 3*u 6 - 497280*N^2*u 3*u 7 + 649920*N^2*u 3 -
    857850*N^2*u 4^2 + 221760*N^2*u 4*u 5 + 761040*N^2*u 4*u 6 + 746040*N^2*u 4 - 431424*N^2*u 5^2 -
    1075776*N^2*u 5 - 170720*N^2*u 6 + 642880*N^2*u 7 - 104920*N^2*u 8 + 8960*N^2*u 9 - 227190*N^2 -
    3008*N*u 10 - 369600*N*u 3^3 + 42000*N*u 3^2*u 4 + 1600000*N*u 3^2 - 535360*N*u 3*u 4 - 2119040*N*u
    3*u 5 + 1014720*N*u 3*u 6 + 516480*N*u 3*u 7 - 1063200*N*u 3 + 1366540*N*u 4^2 - 473760*N*u 4*u 5 -
    1026480*N*u 4*u 6 - 738120*N*u 4 + 633024*N*u 5^2 + 1394496*N*u 5 - 119680*N*u 6 - 408320*N*u 7 -
    61232*N*u 8 + 26240*N*u 9 + 324300*N - 384*u 10 + 201600*u 3^3 - 50400*u 3^2*u 4 - 852000*u 3^2 +
    450240*u 3*u 4 + 924672*u 3*u 5 - 524160*u 3*u 6 - 195840*u 3*u 7 + 555840*u 3 - 722400*u 4^2 +
    302400*u 4*u 5 + 473760*u 4*u 6 + 236160*u 4 - 314496*u 5^2 - 542016*u 5 - 9120*u 6 + 235776*u 7 -
    16512*u 8 + 3840*u 9 - 156960

theorem major6_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 6 =
      2*intensity n 1*major6 (n:ℝ) (sums w) := by
  rw [weighted,show 6+4=10 by rfl,show 6+2=8 by rfl,
    mixed10 _ (spectrum n 1),mixed8 _ (spectrum n 1),mixed6 _ (spectrum n 1)]
  simp only [power10,power8,power6,hw.1,hw.2,major6]
  have h2 := centerCoeff2 hn
  have h4 := centerCoeff4 hn
  have h6 := centerCoeff6 hn
  have h8 := centerCoeff8 hn
  have h10 := centerCoeff10 hn
  linear_combination
    (-(-176896*sums w 10 - 16800*sums w 3^2*sums w 4 + 23000*sums w 3^2 + 48160*sums w 3*sums w 4 -
      77056*sums w 3*sums w 5 - 26880*sums w 3*sums w 6 + 65280*sums w 3*sums w 7 - 21960*sums w 3 -
      48160*sums w 4^2 - 40320*sums w 4*sums w 5 + 84000*sums w 4*sums w 6 + 21960*sums w 4 + 32256*sums
      w 5^2 + 55200*sums w 5 - 78200*sums w 6 - 93568*sums w 7 + 170624*sums w 8 + 79360*sums w 9))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h2 +
    (-(814080*sums w 10 - 22400*sums w 3^3 + 100800*sums w 3^2*sums w 4 - 46000*sums w 3^2 - 274400*sums w
      3*sums w 4 + 269696*sums w 3*sums w 5 + 255360*sums w 3*sums w 6 - 360960*sums w 3*sums w 7 +
      67960*sums w 3 + 132440*sums w 4^2 + 262080*sums w 4*sums w 5 - 349440*sums w 4*sums w 6 -
      4430*sums w 4 - 161280*sums w 5^2 - 215056*sums w 5 + 131280*sums w 6 + 489088*sums w 7 -
      520128*sums w 8 - 563200*sums w 9 - 5490))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h4 +
    (-(-1491840*sums w 10 + 67200*sums w 3^3 - 201600*sums w 3^2*sums w 4 + 6200*sums w 3^2 + 505120*sums
      w 3*sums w 4 - 308224*sums w 3*sums w 5 - 631680*sums w 3*sums w 6 + 698880*sums w 3*sums w 7 -
      74896*sums w 3 - 144480*sums w 4^2 - 584640*sums w 4*sums w 5 + 624960*sums w 4*sums w 6 -
      54880*sums w 4 + 298368*sums w 5^2 + 299632*sums w 5 - 11880*sums w 6 - 873600*sums w 7 +
      577920*sums w 8 + 1290240*sums w 9 + 9200))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h6 +
    (-(1209600*sums w 10 - 67200*sums w 3^3 + 168000*sums w 3^2*sums w 4 + 33600*sums w 3^2 - 379680*sums
      w 3*sums w 4 + 115584*sums w 3*sums w 5 + 604800*sums w 3*sums w 6 - 576000*sums w 3*sums w 7 +
      33696*sums w 3 + 54180*sums w 4^2 + 544320*sums w 4*sums w 5 - 504000*sums w 4*sums w 6 +
      63000*sums w 4 - 241920*sums w 5^2 - 176064*sums w 5 - 100800*sums w 6 + 650880*sums w 7 -
      216720*sums w 8 - 1209600*sums w 9 - 5676))*((n:ℝ)-2)*((n:ℝ)-8)*h8 +
    (-(-362880*sums w 10 + 22400*sums w 3^3 - 50400*sums w 3^2*sums w 4 - 16800*sums w 3^2 + 100800*sums w
      3*sums w 4 - 201600*sums w 3*sums w 6 + 172800*sums w 3*sums w 7 - 4800*sums w 3 - 181440*sums w
      4*sums w 5 + 151200*sums w 4*sums w 6 - 20160*sums w 4 + 72576*sums w 5^2 + 36288*sums w 5 +
      50400*sums w 6 - 172800*sums w 7 + 403200*sums w 9 + 1216))*((n:ℝ)-2)*h10


end EK.Slice
