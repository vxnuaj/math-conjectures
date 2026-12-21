import EvenKhintchine.SliceBudget
import EvenKhintchine.SliceMoreRays

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def low7 (u : ℕ → ℝ) :=
  4451328*u 3^2/25 - 238139950528*u 3/128625 + 40327569536*u 4/25725 + 7456512*u 5/125 -
    21143808*u 6/25 + 1529495488/1715

theorem low7_nn (hw : Normal w) : 0 ≤ low7 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low7
  linear_combination
    (275589092445254368/372192258375)*h.c0 +
    (320090167903864096/372192258375)*h.c1 +
    (38208772768536544/53170322625)*h.c2 +
    (200332983765632/372192258375)*u3 +
    (3338106741489056/372192258375)*u4 +
    (266443768169344/41354695375)*u5 +
    (105056131774592/24812817225)*u6 +
    (4266836404933952/372192258375)*u8 +
    (2528779865111744/372192258375)*u9 +
    (1074129121424032/372192258375)*u10 +
    (409464974698208/124064086125)*u11 +
    (1131393660567328/372192258375)*u12 +
    (561665168716352/372192258375)*u14 +
    (1863414089845568/372192258375)*u15 +
    (3470966656091776/372192258375)*u16 +
    (1503851959696384/372192258375)*u18 +
    (311896351425728/124064086125)*u19

def low8 (u : ℕ → ℝ) :=
  418994496*u 3^2/125 - 2194072316267452*u 3/52093125 + 362536706549888*u 4/10418625 +
    680527024*u 5/625 - 2236298832*u 6/125 + 360673344033652/17364375

theorem low8_nn (hw : Normal w) : 0 ≤ low8 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u13 := ray12_nn hw
  unfold ray12 at u13
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low8
  linear_combination
    (16494189492002054235446/933388516974375)*h.c0 +
    (19090950422763138006746/933388516974375)*h.c1 +
    (51958397262624322114/3142722279375)*h.c2 +
    (10433784036499901288/933388516974375)*u3 +
    (14311896687556304378/933388516974375)*u4 +
    (31393744271442303736/933388516974375)*u5 +
    (3858749936247614056/84853501543125)*u6 +
    (142815281273574553748/933388516974375)*u8 +
    (1514141772579070924/28284500514375)*u9 +
    (2702564990274768478/84853501543125)*u10 +
    (341837690744799358/84853501543125)*u11 +
    (24325627497134439634/933388516974375)*u12 +
    (1156286682012071168/311129505658125)*u13 +
    (602089124489935252/186677703394875)*u14 +
    (4094050459463521652/103709835219375)*u15 +
    (6708033267522809176/133341216710625)*u16 +
    (8928632560549449956/933388516974375)*u19

def low9 (u : ℕ → ℝ) :=
  640512648*u 3^2/25 - 60987431514872887*u 3/156279375 + 50080625066212876*u 4/156279375 +
    5061648596*u 5/625 - 98212391172*u 6/625 + 10064971175066561/52093125

theorem low9_nn (hw : Normal w) : 0 ≤ low9 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u13 := ray12_nn hw
  unfold ray12 at u13
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low9
  linear_combination
    (948365875698862863756259/5600331101846250)*h.c0 +
    (213989526621639599273777/1120066220369250)*h.c1 +
    (2779868441157057091601/18856333676250)*h.c2 +
    (275058732568308513134/2800165550923125)*u3 +
    (6439660596006685937/1120066220369250)*u4 +
    (21008621450330495614/112006622036925)*u5 +
    (81557103726195337306/254560504629375)*u6 +
    (620113338354932401057/560033110184625)*u8 +
    (29056829301465462907/84853501543125)*u9 +
    (103186913850945768287/509121009258750)*u10 +
    (1122676835640210283/101824201851750)*u11 +
    (1080964065231028052489/5600331101846250)*u12 +
    (10335309567335219944/186677703394875)*u13 +
    (10575520951007438033/2800165550923125)*u14 +
    (98169445565507956823/311129505658125)*u15 +
    (135471406571050405414/400023650131875)*u16 +
    (353599650702175743029/2800165550923125)*u19

def low10 (u : ℕ → ℝ) :=
  2529978426*u 3^2/25 - 58759200859448884*u 3/31255875 + 244779062053099282*u 4/156279375 +
    19521044756*u 5/625 - 458440018146*u 6/625 + 142951976896243918/156279375

theorem low10_nn (hw : Normal w) : 0 ≤ low10 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low10
  linear_combination
    (1992955534801425783304/2392664518125)*h.c0 +
    (6403654427484917361748/7177993554375)*h.c1 +
    (2773674241559007456524/4306796132625)*h.c2 +
    (9002814957879150586/30147572928375)*u3 +
    (1214588607893155257374/150737864641875)*u4 +
    (9810006048078847964/1860961291875)*u5 +
    (148505284883418188776/50245954880625)*u6 +
    (1102131011420290414268/150737864641875)*u8 +
    (774784948154782434014/150737864641875)*u9 +
    (289257466177026215236/150737864641875)*u10 +
    (154560491355653296442/50245954880625)*u11 +
    (350889207545762090248/150737864641875)*u12 +
    (200911919414330953712/150737864641875)*u14 +
    (602776329269243176553/150737864641875)*u15 +
    (1171966883369843391268/150737864641875)*u16 +
    (598093854629391910966/150737864641875)*u18 +
    (121298762478971059526/50245954880625)*u19

def low11 (u : ℕ → ℝ) :=
  5396521464*u 3^2/25 - 439911175298066567*u 3/89302500 + 669393484955495269*u 4/156279375 +
    40789950631*u 5/625 - 1199290064877*u 6/625 + 1425583799281082341/625117500

theorem low11_nn (hw : Normal w) : 0 ≤ low11 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low11
  linear_combination
    (2652462939874112474085619/1205902917135000)*h.c0 +
    (2569436767109815136138149/1205902917135000)*h.c1 +
    (15343812358276273003889/11484789687000)*h.c2 +
    (91874254562598021047/100491909761250)*u3 +
    (30116567588151617408111/401967639045000)*u4 +
    (54353698281853996549/1240640861250)*u5 +
    (634430280116400205447/33497303253750)*u6 +
    (7616645957567333770471/200983819522500)*u8 +
    (7654333391075183711569/200983819522500)*u9 +
    (4444706222975383822951/401967639045000)*u10 +
    (3982132919903622292253/133989213015000)*u11 +
    (7068461664958329521971/401967639045000)*u12 +
    (2444509940617142254627/200983819522500)*u14 +
    (6462895537405960879423/200983819522500)*u15 +
    (6654235249896062927407/100491909761250)*u16 +
    (2024661762333521099468/50245954880625)*u18 +
    (321751691126908546109/13398921301500)*u19

def low12 (u : ℕ → ℝ) :=
  57974524983*u 3^2/250 - 4062324967683070003*u 3/625117500 + 215732450151266599*u
    4/34728750 + 43079049372*u 5/625 - 3333898002357*u 6/1250 + 236907506261924119/89302500

theorem low12_nn (hw : Normal w) : 0 ≤ low12 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low12
  linear_combination
    (2067055229750366748542723/723541750281000)*h.c0 +
    (7870929467262108026165233/3617708751405000)*h.c1 +
    (423968388377954769741211/516815535915000)*h.c2 +
    (33794358340062789811/18088543757025)*u3 +
    (939807382391911517407877/3617708751405000)*u4 +
    (1655523145881986714393/11165767751250)*u5 +
    (17997957642580491522757/301475729283750)*u6 +
    (199643838235388291415757/1808854375702500)*u8 +
    (226584506941536711249181/1808854375702500)*u9 +
    (121542977297379544672393/3617708751405000)*u10 +
    (125206700900820802209791/1205902917135000)*u11 +
    (210310112128159240728709/3617708751405000)*u12 +
    (75990905986125738969973/1808854375702500)*u14 +
    (97662241100361781603331/904427187851250)*u15 +
    (203808471285909808397971/904427187851250)*u16 +
    (128511670808204322258367/904427187851250)*u18 +
    (50862292926454193146309/602951458567500)*u19

def low13 (u : ℕ → ℝ) :=
  4739488767*u 3^2/50 - 9235012092198731*u 3/2976750 + 1851435730251094*u 4/496125 +
    3478347873*u 5/125 - 384667155873*u 6/250 + 334518670811573/425250

theorem low13_nn (hw : Normal w) : 0 ≤ low13 (sums w) := by
  have h := hw.region
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u7 := ray24_nn hw
  unfold ray24 at u7
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u17 := ray29_nn hw
  unfold ray29 at u17
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low13
  linear_combination
    (31157781911544603495731/31321399221000)*h.c0 +
    (155107389700166410643/3132139922100)*h.c1 +
    (5824824155086177006153/15660699610500)*u4 +
    (15840965385232340629/79901528625)*u5 +
    (145642040392848012157/3480155469000)*u6 +
    (14636541500468173387/331443378000)*u7 +
    (3037292110352401061387/31321399221000)*u8 +
    (3080641173165350997637/20880932814000)*u9 +
    (6525748546080902228807/31321399221000)*u10 +
    (36082002628713795671/662886756000)*u11 +
    (2424863509763657873899/62642798442000)*u12 +
    (19393200701968246981/1392062187600)*u14 +
    (30107276459074790257/397732053600)*u15 +
    (214890920323004285791/2320103646000)*u16 +
    (20847426993229501842047/62642798442000)*u17 +
    (33188617400353101289/10440466407000)*u18 +
    (246388126971200031499/31321399221000)*u19

def low15 (u : ℕ → ℝ) :=
  621*u 3^2/125 - 4145473*u 3/112500 + 947444*u 4/28125 + 219*u 5/125 - 2484*u 6/125 +
    1835297/112500

theorem low15_nn (hw : Normal w) (hc : 0 ≤ 7*(sums w 4-sums w 6)-(1-sums w 4)) : 0 ≤ low15 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u8 := ray25_nn hw
  unfold ray25 at u8
  have u9 := ray26_nn hw
  unfold ray26 at u9
  have u10 := ray6_nn hw
  unfold ray6 at u10
  have u11 := ray27_nn hw
  unfold ray27 at u11
  have u12 := ray9_nn hw
  unfold ray9 at u12
  have u13 := ray12_nn hw
  unfold ray12 at u13
  have u14 := ray13_nn hw
  unfold ray13 at u14
  have u15 := ray28_nn hw
  unfold ray28 at u15
  have u16 := ray16_nn hw
  unfold ray16 at u16
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low15
  linear_combination
    (25257372995539/1881707175000)*h.c0 +
    (3948373/225000)*h.c1 +
    (3686340534707/627235725000)*h.c2 +
    (89583921/4181571500)*u3 +
    (8333388/209078575)*u5 +
    (72241311/1045392875)*u6 +
    (100017957/418157150)*u8 +
    (76773516/1045392875)*u9 +
    (181700139/4181571500)*u10 +
    (906441/418157150)*u11 +
    (174566433/4181571500)*u12 +
    (5141463/418157150)*u13 +
    (611448/1045392875)*u14 +
    (572960721/8363143000)*u15 +
    (76162068/1045392875)*u16 +
    (116880081/4181571500)*u19 +
    (1066059516349/627235725000)*hc

theorem short1_between (hw : Normal w) {N : ℝ} (ha : 9 ≤ N) (hb : N ≤ 38) :
    short1 N (sums w) ≤ (N-4)*smallBudget N 1 (1-sums w 3) (initial N (1-sums w 3) (1-sums w 4)) := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have h7 := low7_nn hw
  have h8 := low8_nn hw
  have h9 := low9_nn hw
  have h10 := low10_nn hw
  have h11 := low11_nn hw
  have h12 := low12_nn hw
  have h13 := low13_nn hw
  have hp : 0 ≤ ((N-9)^0*(38-N)^6*low7 (sums w) +
    (N-9)^1*(38-N)^5*low8 (sums w) +
    (N-9)^2*(38-N)^4*low9 (sums w) +
    (N-9)^3*(38-N)^3*low10 (sums w) +
    (N-9)^4*(38-N)^2*low11 (sums w) +
    (N-9)^5*(38-N)^1*low12 (sums w) +
    (N-9)^6*(38-N)^0*low13 (sums w))/29^6 := by positivity
  have h0 : 0 ≤ N := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < common N by unfold common;positivity)
  rw [mul_left_comm _ (N-4),smallBudget,mul_add,clear_four h0]
  apply sub_nonneg.mp
  convert! hp using 1
  simp only [low7,low8,low9,low10,low11,low12,low13,common,fourNumerator,spare,initial,short1,core0,
    core1,core2]
  norm_num
  ring

theorem short1_seven (hw : Normal w) (hn : (n:ℝ)=7) :
    short1 7 (sums w) ≤ (7-4)*smallBudget 7 1 (1-sums w 3) (initial 7 (1-sums w 3) (1-sums w 4)) := by
  have hc := hw.covariance
  rw [hn] at hc
  apply sub_nonneg.mp
  convert! low15_nn hw hc using 1
  norm_num [low15,smallBudget,firstFour,stepRatio,spare,initial,short1,core0,core1,core2]
  ring


end EK.Slice
