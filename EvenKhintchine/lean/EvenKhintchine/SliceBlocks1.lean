import EvenKhintchine.SliceRays
import EvenKhintchine.SliceMajor0
import EvenKhintchine.SliceMajor4
import EvenKhintchine.SliceMajor6

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def block10 (u : ℕ → ℝ) :=
  -2777555973024*u 10/15625 + 2728025244*u 3^3/3125 - 5382707904*u 3^2*u 4/625 +
    1153287669*u 3^2/1000 + 1351335058143*u 3*u 4/125000 - 171379621938*u 3*u 5/15625 -
    277803904014*u 3*u 6/15625 + 505077424992*u 3*u 7/15625 - 1213394365137*u 3/125000 -
    15844374987*u 4^2/500 - 343049174433*u 4*u 5/15625 + 1856809947384*u 4*u 6/15625 +
    1740622603587*u 4/125000 + 1198325347128*u 5^2/78125 + 2451546118881*u 5/625000 -
    277606331007*u 6/12500 - 1266787046343*u 7/62500 + 1132205431119*u 8/15625 +
    703850454657*u 9/15625 + 782561008203/125000

theorem block10_nn (hw : Normal w) : 0 ≤ block10 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h3 := ray3_nn hw
  have h5 := ray5_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h12 := ray12_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (5661120782319/5000000)*ray1 (sums w) +
    (8726319640678219/14345000000)*ray2 (sums w) +
    (2666928028045329/3586250000)*ray3 (sums w) +
    (1364012622/3125)*ray5 (sums w) +
    (14656786035121719/7172500000)*ray6 (sums w) +
    (10379389213544463/7172500000)*ray7 (sums w) +
    (39744292701/25000)*ray8 (sums w) +
    (453772176785774/224140625)*ray10 (sums w) +
    (7804297329876499/7172500000)*ray11 (sums w) +
    (1538191193350799/3586250000)*ray12 (sums w) +
    (24469254100856073/14345000000)*ray13 (sums w) +
    (4250669607461747/896562500)*ray14 (sums w) +
    (42748337621435259/28690000000)*ray15 (sums w) +
    (20382424988852701/3586250000)*ray16 (sums w) +
    (94650924378552251/28690000000)*ray17 (sums w) +
    (124183080187612479/28690000000)*ray18 (sums w) +
    (164651922483/25000)*ray19 (sums w) +
    (65004154351504883/14345000000)*ray20 (sums w) +
    (206642230933597611/14345000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block10 ray1 ray2 ray3 ray5 ray6 ray7 ray8 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray22
  ring

def block11 (u : ℕ → ℝ) :=
  -1788034261908*u 10/78125 + 221299029*u 3^3/3125 - 2856080808*u 3^2*u 4/3125 +
    7286572411*u 3^2/50000 + 17595860009*u 3*u 4/15625 - 96434455789*u 3*u 5/78125 -
    27928519542*u 3*u 6/15625 + 54026671536*u 3*u 7/15625 - 142283335439*u 3/125000 -
    275989512491*u 4^2/62500 - 7183541106*u 4*u 5/3125 + 9980065368*u 4*u 6/625 +
    967274538973*u 4/500000 + 129411661932*u 5^2/78125 + 257971291131*u 5/625000 -
    798193919177*u 6/250000 - 166354139722*u 7/78125 + 612951924583*u 8/62500 + 73023603033*u
    9/15625 + 372251924551/500000

theorem block11_nn (hw : Normal w) : 0 ≤ block11 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h3 := ray3_nn hw
  have h5 := ray5_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h12 := ray12_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (16727229481/125000)*ray1 (sums w) +
    (300048865580573/2689687500)*ray2 (sums w) +
    (156512712463137/1793125000)*ray3 (sums w) +
    (221299029/6250)*ray5 (sums w) +
    (3811490664581313/14345000000)*ray6 (sums w) +
    (2509946663644281/14345000000)*ray7 (sums w) +
    (9056964643/50000)*ray8 (sums w) +
    (13005342414265231/43035000000)*ray10 (sums w) +
    (11293480131566591/86070000000)*ray11 (sums w) +
    (4365916827313763/86070000000)*ray12 (sums w) +
    (3374721993178931/14345000000)*ray13 (sums w) +
    (28617449767724119/43035000000)*ray14 (sums w) +
    (1258808395434523/5738000000)*ray15 (sums w) +
    (2547951051312913/5379375000)*ray16 (sums w) +
    (39838626726959029/86070000000)*ray17 (sums w) +
    (7823677608950319/28690000000)*ray18 (sums w) +
    (34869936053/50000)*ray19 (sums w) +
    (24040666438553143/43035000000)*ray20 (sums w) +
    (445275671775103/224140625)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block11 ray1 ray2 ray3 ray5 ray6 ray7 ray8 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray22
  ring

def block12 (u : ℕ → ℝ) :=
  -92068941012*u 10/78125 + 11965023*u 3^3/6250 - 113601978*u 3^2*u 4/3125 + 42064607*u
    3^2/6250 + 22017088933*u 3*u 4/500000 - 4058466769*u 3*u 5/78125 - 2096897229*u 3*u
    6/31250 + 2167108416*u 3*u 7/15625 - 25004023973*u 3/500000 - 614739867*u 4^2/2500 -
    1128916089*u 4*u 5/12500 + 13439382516*u 4*u 6/15625 + 10645225947*u 4/100000 +
    5242812372*u 5^2/78125 + 10199924151*u 5/625000 - 11367415171*u 6/62500 - 52498615241*u
    7/625000 + 165469168291*u 8/312500 + 2840581668*u 9/15625 + 16652416401/500000

theorem block12_nn (hw : Normal w) : 0 ≤ block12 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h3 := ray3_nn hw
  have h5 := ray5_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h12 := ray12_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (295963399/50000)*ray1 (sums w) +
    (133443763782221/17220000000)*ray2 (sums w) +
    (211030356900049/57400000000)*ray3 (sums w) +
    (11965023/12500)*ray5 (sums w) +
    (377597676861201/28700000000)*ray6 (sums w) +
    (449263570292349/57400000000)*ray7 (sums w) +
    (96094237/12500)*ray8 (sums w) +
    (43190688706293/229600000000)*ray9 (sums w) +
    (1695070036655047/98400000000)*ray10 (sums w) +
    (2051967738452207/344400000000)*ray11 (sums w) +
    (726541036819883/344400000000)*ray12 (sums w) +
    (274800019878/22421875)*ray13 (sums w) +
    (7446938631506587/172200000000)*ray14 (sums w) +
    (1604827520322759/114800000000)*ray15 (sums w) +
    (92550028504489/8610000000)*ray16 (sums w) +
    (207702020049577/8610000000)*ray17 (sums w) +
    (86587163/3125)*ray19 (sums w) +
    (237718424952599/8610000000)*ray20 (sums w) +
    (21962528845857/205000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block12 ray1 ray2 ray3 ray5 ray6 ray7 ray8 ray9 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray19 ray20 ray22
  ring

def block13 (u : ℕ → ℝ) :=
  -2370043152*u 10/78125 + 107793*u 3^3/6250 - 2007243*u 3^2*u 4/3125 + 6776681*u 3^2/50000
    + 95760287*u 3*u 4/125000 - 75721394*u 3*u 5/78125 - 34817139*u 3*u 6/31250 + 38633256*u
    3*u 7/15625 - 30484279*u 3/31250 - 684098093*u 4^2/100000 - 19726119*u 4*u 5/12500 +
    362726091*u 4*u 6/15625 + 18131231*u 4/6250 + 94433472*u 5^2/78125 + 179587371*u 5/625000
    - 1285209759*u 6/250000 - 230416219*u 7/156250 + 8911543887*u 8/625000 + 49102278*u
    9/15625 + 334180201/500000

theorem block13_nn (hw : Normal w) : 0 ≤ block13 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h3 := ray3_nn hw
  have h5 := ray5_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h12 := ray12_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (14518499/125000)*ray1 (sums w) +
    (485255716401/2870000000)*ray2 (sums w) +
    (2272599034817/28700000000)*ray3 (sums w) +
    (107793/12500)*ray5 (sums w) +
    (3830081903733/14350000000)*ray6 (sums w) +
    (4864380345117/28700000000)*ray7 (sums w) +
    (7207853/50000)*ray8 (sums w) +
    (6605700845469/114800000000)*ray9 (sums w) +
    (5899172498117/16400000000)*ray10 (sums w) +
    (9263658061277/57400000000)*ray11 (sums w) +
    (856541885713/57400000000)*ray12 (sums w) +
    (196664289851/717500000)*ray13 (sums w) +
    (46571431331557/28700000000)*ray14 (sums w) +
    (26159813008247/57400000000)*ray15 (sums w) +
    (141462860139/1435000000)*ray16 (sums w) +
    (564719193697/1435000000)*ray17 (sums w) +
    (24476863/50000)*ray19 (sums w) +
    (756104057799/1435000000)*ray20 (sums w) +
    (17959324081/6406250)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block13 ray1 ray2 ray3 ray5 ray6 ray7 ray8 ray9 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray19 ray20 ray22
  ring

def block14 (u : ℕ → ℝ) :=
  -30500472*u 10/78125 - 13293*u 3^2*u 4/3125 + 25213*u 3^2/25000 + 2501891*u 3*u 4/500000 -
    528584*u 3*u 5/78125 - 107793*u 3*u 6/15625 + 258264*u 3*u 7/15625 - 3564139*u 3/500000 -
    1902033*u 4^2/20000 - 323379*u 4*u 5/31250 + 4905117*u 4*u 6/15625 + 19575027*u 4/500000 +
    638064*u 5^2/78125 + 118791*u 5/62500 - 4512191*u 6/62500 - 6076021*u 7/625000 +
    119709247*u 8/625000 + 318246*u 9/15625 + 261501/50000

theorem block14_nn (hw : Normal w) : 0 ≤ block14 (sums w) := by
  have h0 := ray0_nn hw
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h3 := ray3_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h21 := ray21_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (35659110197/71995000000)*ray0 (sums w) +
    (4265381/5000000)*ray1 (sums w) +
    (249997166763/143990000000)*ray2 (sums w) +
    (587481107/935000000)*ray3 (sums w) +
    (5872614237/1870000000)*ray6 (sums w) +
    (846628549/1870000000)*ray7 (sums w) +
    (21590154679/14399000000)*ray9 (sums w) +
    (506771373037/143990000000)*ray10 (sums w) +
    (25923097/18700000)*ray11 (sums w) +
    (2009034329/935000000)*ray13 (sums w) +
    (593940360721/20570000000)*ray14 (sums w) +
    (545179521583/71995000000)*ray15 (sums w) +
    (3063349/13750000)*ray16 (sums w) +
    (213973223/85000000)*ray17 (sums w) +
    (81131/25000)*ray19 (sums w) +
    (308792009/85000000)*ray20 (sums w) +
    (25213/25000)*ray21 (sums w) +
    (377532359913/10285000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block14 ray0 ray1 ray2 ray3 ray6 ray7 ray9 ray10 ray11 ray13 ray14 ray15 ray16 ray17 ray19 ray20 ray21 ray22
  ring

def block15 (u : ℕ → ℝ) :=
  -156984*u 10/78125 - 66073*u 4^2/125000 + 26586*u 4*u 6/15625 + 104617*u 4/500000 -
    25213*u 6/62500 + 160463*u 8/156250 + 1843/500000

theorem block15_nn (hw : Normal w) : 0 ≤ block15 (sums w) := by
  have h0 := ray0_nn hw
  have h2 := ray2_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (10710709/1540000000)*ray0 (sums w) +
    (10710709/1540000000)*ray2 (sums w) +
    (1843/1000000)*ray6 (sums w) +
    (1843/1000000)*ray7 (sums w) +
    (18378631/1540000000)*ray9 (sums w) +
    (18378631/1540000000)*ray10 (sums w) +
    (22280143/110000000)*ray14 (sums w) +
    (39322823/770000000)*ray15 (sums w) +
    (1044371/5500000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block15 ray0 ray2 ray6 ray7 ray9 ray10 ray14 ray15 ray22
  ring

def tall1 (N : ℝ) (u : ℕ → ℝ) :=
  (1458000*major0 N u +
    2540400*major1 N u +
    1290700*major2 N u +
    (-87270)*major3 N u +
    (-142240)*major4 N u +
    (-690)*major5 N u +
    5064*major6 N u)/10000000

theorem tall1_le (hw : Normal w) {N : ℝ} (hN : 39 ≤ N) :
    tall1 N (sums w) ≤
      (N-2)*(N-4)*(N-6)*(N-8)*(43/100*((N+1)*(1-sums w 4)-4*(1-sums w 3))+
        15/2*(1-sums w 3)-2*(1-sums w 4)) := by
  have h0 := block10_nn hw
  have h1 := block11_nn hw
  have h2 := block12_nn hw
  have h3 := block13_nn hw
  have h4 := block14_nn hw
  have h5 := block15_nn hw
  have hz := sub_nonneg.mpr hN
  have h : 0 ≤ (N-39)^0*block10 (sums w) +
    (N-39)^1*block11 (sums w) +
    (N-39)^2*block12 (sums w) +
    (N-39)^3*block13 (sums w) +
    (N-39)^4*block14 (sums w) +
    (N-39)^5*block15 (sums w) := by positivity
  apply sub_nonneg.mp
  convert! h using 1
  unfold tall1 major0 major1 major2 major3 major4 major5 major6 block10 block11 block12 block13 block14 block15
  ring


end EK.Slice
