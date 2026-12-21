import EvenKhintchine.SliceRays
import EvenKhintchine.SliceMajor0
import EvenKhintchine.SliceMajor4
import EvenKhintchine.SliceMajor6

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def block00 (u : ℕ → ℝ) :=
  -2172570933876*u 10/3125 + 12032966988*u 3^3/3125 - 4210289496*u 3^2*u 4/125 +
    261750598833*u 3^2/50000 + 1241853211137*u 3*u 4/25000 - 704752831377*u 3*u 5/15625 -
    1225357138278*u 3*u 6/15625 + 395065497708*u 3*u 7/3125 - 1323289721997*u 3/100000 -
    3401027911323*u 4^2/25000 - 1513145598741*u 4*u 5/15625 + 1452374447391*u 4*u 6/3125 +
    3668089186793*u 4/75000 + 937315699047*u 5^2/15625 + 2910984590733*u 5/125000 -
    1652791451547*u 6/15625 - 1164601664457*u 7/12500 + 4830034053411*u 8/15625 +
    3104593443189*u 9/15625 + 2266080465889/300000

theorem block00_nn (hw : Normal w) : 0 ≤ block00 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h4 := ray4_nn hw
  have h5 := ray5_nn hw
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
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h21 := ray21_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (3079335287073/4000000)*ray1 (sums w) +
    (898359935469373/32076000000)*ray2 (sums w) +
    (459587957957/1800000)*ray4 (sums w) +
    (3005906534587/1800000)*ray5 (sums w) +
    (665128839403/120000)*ray8 (sums w) +
    (17919334295359/85536000)*ray9 (sums w) +
    (19859543346520673/32076000000)*ray10 (sums w) +
    (7908660729108437/8019000000)*ray11 (sums w) +
    (27905041665526759/16038000000)*ray12 (sums w) +
    (4705412093444599/10692000000)*ray13 (sums w) +
    (1016658499360168777/16038000000)*ray14 (sums w) +
    (288531879842192413/21384000000)*ray15 (sums w) +
    (269169871804608757/8019000000)*ray16 (sums w) +
    (151321441809538367/64152000000)*ray17 (sums w) +
    (696683934898251793/21384000000)*ray18 (sums w) +
    (2397543093149/90000)*ray19 (sums w) +
    (88485321768967627/6415200000)*ray20 (sums w) +
    (3423460261/40000)*ray21 (sums w) +
    (449844764347497577/10692000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block00 ray1 ray2 ray4 ray5 ray8 ray9 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray21 ray22
  ring

def block01 (u : ℕ → ℝ) :=
  -2797157863909*u 10/31250 + 976121433*u 3^3/3125 - 2233992117*u 3^2*u 4/625 +
    68044003857*u 3^2/100000 + 16291405081*u 3*u 4/3125 - 32413185651*u 3*u 5/6250 -
    123189092334*u 3*u 6/15625 + 42259013814*u 3*u 7/3125 - 381246028441*u 3/250000 -
    11940260997*u 4^2/625 - 31685671962*u 4*u 5/3125 + 7806287307*u 4*u 6/125 +
    25629394599769*u 4/3600000 + 202448496411*u 5^2/31250 + 315044448451*u 5/125000 -
    1532641703321*u 6/100000 - 154048079348*u 7/15625 + 1056917857047*u 8/25000 +
    322097680941*u 9/15625 + 16556048676043/18000000

theorem block01_nn (hw : Normal w) : 0 ≤ block01 (sums w) := by
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h4 := ray4_nn hw
  have h5 := ray5_nn hw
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
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h21 := ray21_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (37368123847/400000)*ray1 (sums w) +
    (43559765246214799/192456000000)*ray2 (sums w) +
    (1314331472297/108000000)*ray4 (sums w) +
    (15553046889943/108000000)*ray5 (sums w) +
    (2025248958559/2880000)*ray8 (sums w) +
    (18432060442267573/128304000000)*ray9 (sums w) +
    (108255439528663153/384912000000)*ray10 (sums w) +
    (78218268989764267/384912000000)*ray11 (sums w) +
    (6499294052412659/76982400000)*ray12 (sums w) +
    (5878561772847647/32076000000)*ray13 (sums w) +
    (711443088558049213/96228000000)*ray14 (sums w) +
    (8748211119913363/5132160000)*ray15 (sums w) +
    (142722812225880739/48114000000)*ray16 (sums w) +
    (27057144726058087/192456000000)*ray17 (sums w) +
    (199722506392463861/64152000000)*ray18 (sums w) +
    (18082888044121/6750000)*ray19 (sums w) +
    (32665381809988349/19245600000)*ray20 (sums w) +
    (1449350610679/24000000)*ray21 (sums w) +
    (104485246587692143/16038000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block01 ray1 ray2 ray4 ray5 ray8 ray9 ray10 ray11 ray12 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray21 ray22
  ring

def block02 (u : ℕ → ℝ) :=
  -144030440501*u 10/31250 + 52776171*u 3^3/6250 - 355432413*u 3^2*u 4/2500 + 3204385287*u
    3^2/100000 + 20526779147*u 3*u 4/100000 - 694917258*u 3*u 5/3125 - 9249142833*u 3*u
    6/31250 + 1695086184*u 3*u 7/3125 - 32916269867*u 3/500000 - 26767798911*u 4^2/25000 -
    4979503053*u 4*u 5/12500 + 21024247293*u 4*u 6/6250 + 3697221076897*u 4/9000000 +
    8201729781*u 5^2/31250 + 12791641771*u 5/125000 - 439125008077*u 6/500000 - 48945821719*u
    7/125000 + 71931640461*u 8/31250 + 12529438836*u 9/15625 + 385776882131/9000000

theorem block02_nn (hw : Normal w) : 0 ≤ block02 (sums w) := by
  have h0 := ray0_nn hw
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h5 := ray5_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h21 := ray21_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (6031263385057/3960000000)*ray0 (sums w) +
    (845068247/200000)*ray1 (sums w) +
    (78192590095453/3960000000)*ray2 (sums w) +
    (52776171/12500)*ray5 (sums w) +
    (21384520061/9000000)*ray7 (sums w) +
    (303012812347/9000000)*ray8 (sums w) +
    (16587997494767/1320000000)*ray9 (sums w) +
    (30722752718279/1320000000)*ray10 (sums w) +
    (3746034117/312500)*ray11 (sums w) +
    (2096135543/156250)*ray13 (sums w) +
    (696027641597759/1980000000)*ray14 (sums w) +
    (57762637332217/660000000)*ray15 (sums w) +
    (117604998071/1250000)*ray16 (sums w) +
    (41021817519/10000000)*ray17 (sums w) +
    (1077707886921/10000000)*ray18 (sums w) +
    (10168492497/100000)*ray19 (sums w) +
    (9756311181/125000)*ray20 (sums w) +
    (23380706603/9000000)*ray21 (sums w) +
    (11956551103087/30937500)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block02 ray0 ray1 ray2 ray5 ray7 ray8 ray9 ray10 ray11 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray21 ray22
  ring

def block03 (u : ℕ → ℝ) :=
  -1853819298*u 10/15625 + 475461*u 3^3/6250 - 12560331*u 3^2*u 4/5000 + 65446947*u
    3^2/100000 + 89847583*u 3*u 4/25000 - 26358801*u 3*u 5/6250 - 153573903*u 3*u 6/31250 +
    30218469*u 3*u 7/3125 - 315454661*u 3/250000 - 5989776513*u 4^2/200000 - 87009363*u 4*u
    5/12500 + 2269759947*u 4*u 6/25000 + 26474293253*u 4/2250000 + 73864728*u 5^2/15625 +
    230925251*u 5/125000 - 12467956217*u 6/500000 - 216177671*u 7/31250 + 15598952073*u
    8/250000 + 216583806*u 9/15625 + 8372690461/9000000

theorem block03_nn (hw : Normal w) : 0 ≤ block03 (sums w) := by
  have h0 := ray0_nn hw
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h5 := ray5_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h8 := ray8_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (911329883231/6930000000)*ray0 (sums w) +
    (33793769/400000)*ray1 (sums w) +
    (2076541162387/3465000000)*ray2 (sums w) +
    (475461/12500)*ray5 (sums w) +
    (901096219/18000000)*ray6 (sums w) +
    (2694506563/18000000)*ray7 (sums w) +
    (13850127/20000)*ray8 (sums w) +
    (952961361061/2310000000)*ray9 (sums w) +
    (1811835292207/2310000000)*ray10 (sums w) +
    (1277181447/5000000)*ray11 (sums w) +
    (3642459277/10000000)*ray13 (sums w) +
    (533866005737/61875000)*ray14 (sums w) +
    (10575792151919/4620000000)*ray15 (sums w) +
    (3255174767/2500000)*ray16 (sums w) +
    (5343010563/20000000)*ray17 (sums w) +
    (29614604367/20000000)*ray18 (sums w) +
    (178152297/100000)*ray19 (sums w) +
    (3188898291/2000000)*ray20 (sums w) +
    (10962182438809/990000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block03 ray0 ray1 ray2 ray5 ray6 ray7 ray8 ray9 ray10 ray11 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray22
  ring

def block04 (u : ℕ → ℝ) :=
  -23857103*u 10/15625 - 83181*u 3^2*u 4/5000 + 492171*u 3^2/100000 + 2360869*u 3*u 4/100000
    - 466683*u 3*u 5/15625 - 475461*u 3*u 6/15625 + 202011*u 3*u 7/3125 - 566309*u 3/62500 -
    20911401*u 4^2/50000 - 1426383*u 4*u 5/31250 + 30693789*u 4*u 6/25000 + 1507578407*u
    4/9000000 + 499086*u 5^2/15625 + 781939*u 5/62500 - 175697183*u 6/500000 - 5733539*u
    7/125000 + 52651563*u 8/62500 + 1403742*u 9/15625 + 79494211/9000000

theorem block04_nn (hw : Normal w) : 0 ≤ block04 (sums w) := by
  have h0 := ray0_nn hw
  have h1 := ray1_nn hw
  have h2 := ray2_nn hw
  have h6 := ray6_nn hw
  have h8 := ray8_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h11 := ray11_nn hw
  have h13 := ray13_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h16 := ray16_nn hw
  have h17 := ray17_nn hw
  have h18 := ray18_nn hw
  have h19 := ray19_nn hw
  have h20 := ray20_nn hw
  have h21 := ray21_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (52124148361/13860000000)*ray0 (sums w) +
    (2521907/4000000)*ray1 (sums w) +
    (54642981497/6930000000)*ray2 (sums w) +
    (35198821/9000000)*ray6 (sums w) +
    (49870817/18000000)*ray8 (sums w) +
    (17141905513/2310000000)*ray9 (sums w) +
    (25787722231/2310000000)*ray10 (sums w) +
    (20009967/10000000)*ray11 (sums w) +
    (66110387/20000000)*ray13 (sums w) +
    (53423698753/495000000)*ray14 (sums w) +
    (281580352369/9240000000)*ray15 (sums w) +
    (30643687/5000000)*ray16 (sums w) +
    (125169753/40000000)*ray17 (sums w) +
    (275015877/40000000)*ray18 (sums w) +
    (1171449/100000)*ray19 (sums w) +
    (48373773/4000000)*ray20 (sums w) +
    (38719963/18000000)*ray21 (sums w) +
    (311353846709/1980000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block04 ray0 ray1 ray2 ray6 ray8 ray9 ray10 ray11 ray13 ray14 ray15 ray16 ray17 ray18 ray19 ray20 ray21 ray22
  ring

def block05 (u : ℕ → ℝ) :=
  -122791*u 10/15625 - 466683*u 4^2/200000 + 83181*u 4*u 6/12500 + 1898371*u 4/2000000 -
    492171*u 6/250000 + 1133373*u 8/250000 + 47131/2000000

theorem block05_nn (hw : Normal w) : 0 ≤ block05 (sums w) := by
  have h0 := ray0_nn hw
  have h2 := ray2_nn hw
  have h6 := ray6_nn hw
  have h7 := ray7_nn hw
  have h9 := ray9_nn hw
  have h10 := ray10_nn hw
  have h14 := ray14_nn hw
  have h15 := ray15_nn hw
  have h22 := ray22_nn hw
  have h : 0 ≤ (43460091/1232000000)*ray0 (sums w) +
    (43460091/1232000000)*ray2 (sums w) +
    (47131/4000000)*ray6 (sums w) +
    (47131/4000000)*ray7 (sums w) +
    (67540393/1232000000)*ray9 (sums w) +
    (67540393/1232000000)*ray10 (sums w) +
    (48754881/88000000)*ray14 (sums w) +
    (101893713/616000000)*ray15 (sums w) +
    (19509983/22000000)*ray22 (sums w) := by positivity
  convert! h using 1
  unfold block05 ray0 ray2 ray6 ray7 ray9 ray10 ray14 ray15 ray22
  ring

def tall0 (N : ℝ) (u : ℕ → ℝ) :=
  ((-8790000)*major0 N u +
    3775400*major1 N u +
    4548000*major2 N u +
    258330*major3 N u +
    (-518270)*major4 N u +
    (-28360)*major5 N u +
    19805*major6 N u)/10000000

theorem tall0_le (hw : Normal w) {N : ℝ} (hN : 39 ≤ N) :
    tall0 N (sums w) ≤
      (N-2)*(N-4)*(N-6)*(N-8)*(14/100*((N+1)*(1-sums w 4)-4*(1-sums w 3))+
        15/2*(1-sums w 3)-8/9*(1-sums w 4)) := by
  have h0 := block00_nn hw
  have h1 := block01_nn hw
  have h2 := block02_nn hw
  have h3 := block03_nn hw
  have h4 := block04_nn hw
  have h5 := block05_nn hw
  have hz := sub_nonneg.mpr hN
  have h : 0 ≤ (N-39)^0*block00 (sums w) +
    (N-39)^1*block01 (sums w) +
    (N-39)^2*block02 (sums w) +
    (N-39)^3*block03 (sums w) +
    (N-39)^4*block04 (sums w) +
    (N-39)^5*block05 (sums w) := by positivity
  apply sub_nonneg.mp
  convert! h using 1
  unfold tall0 major0 major1 major2 major3 major4 major5 major6 block00 block01 block02 block03 block04 block05
  ring


end EK.Slice
