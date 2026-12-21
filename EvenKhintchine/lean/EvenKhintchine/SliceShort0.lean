import EvenKhintchine.SliceBudget
import EvenKhintchine.SliceMoreRays

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def low0 (u : ℕ → ℝ) :=
  12988416*u 3^2/25 - 18565466865856*u 3/13505625 + 6741224607968*u 4/2701125 + 13099968*u
    5/25 - 61694976*u 6/25 + 1364971663072/4501875

theorem low0_nn (hw : Normal w) : 0 ≤ low0 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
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
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low0
  linear_combination
    (1153678873730422/4249126875)*h.c0 +
    (36523309374936548/89231664375)*h.c2 +
    (400866095443246/17846332875)*u3 +
    (1436067081632/13505625)*u4 +
    (4720530937045718/89231664375)*u5 +
    (714434899900364/17846332875)*u6 +
    (6473375777571/202339375)*u7 +
    (7853302061202554/89231664375)*u8 +
    (8054337118091209/89231664375)*u9 +
    (280389427018532/2549476125)*u11 +
    (1383619773061184/17846332875)*u12 +
    (2669967408727408/29743888125)*u13 +
    (479037536425204/17846332875)*u14 +
    (17348032348648669/89231664375)*u15 +
    (17949487990764229/89231664375)*u16 +
    (15145097272707851/89231664375)*u18 +
    (17832038600080774/89231664375)*u19

def low1 (u : ℕ → ℝ) :=
  1222573312*u 3^2/125 - 454385023344143572*u 3/16409334375 + 175857164227818434*u
    4/3281866875 + 1195583436*u 5/125 - 6525239104*u 6/125 + 38085034562395234/5469778125

theorem low1_nn (hw : Normal w) : 0 ≤ low1 (sums w) := by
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
  unfold low1
  linear_combination
    (119287753851170393337586/47482427362190625)*h.c0 +
    (271371295869797007056/379859418897525)*h.c1 +
    (185806812532617251774794/6783203908884375)*h.c2 +
    (4251917165008302907298/47482427362190625)*u3 +
    (99102812649279404010182/47482427362190625)*u4 +
    (820414087611786944252/586202806940625)*u5 +
    (13002369865097986008712/15827475787396875)*u6 +
    (99281730933010132660364/47482427362190625)*u8 +
    (66236114455247557691054/47482427362190625)*u9 +
    (5142257566558867166876/9496485472438125)*u10 +
    (12495382335923091232946/15827475787396875)*u11 +
    (29892693531424823801008/47482427362190625)*u12 +
    (16464875182963030855232/47482427362190625)*u14 +
    (50745501151921530023753/47482427362190625)*u15 +
    (19502905685573894913716/9496485472438125)*u16 +
    (47743289155584947732758/47482427362190625)*u18 +
    (9734924947742178477974/15827475787396875)*u19

def low2 (u : ℕ → ℝ) :=
  1868935456*u 3^2/25 - 2254660821566660897*u 3/9845600625 + 47111293662502281467*u
    4/98456006250 + 8892553869*u 5/125 - 286571421584*u 6/625 +
    2071426426842773431/32818668750

theorem low2_nn (hw : Normal w) : 0 ≤ low2 (sums w) := by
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
  unfold low2
  linear_combination
    (8018011468520684889313109/284894564173143750)*h.c0 +
    (2349013335871479449664358/142447282086571875)*h.c1 +
    (11127005396023004770298507/40699223453306250)*h.c2 +
    (189873125010896512188349/284894564173143750)*u3 +
    (4447226086274534541161941/284894564173143750)*u4 +
    (18391925561590111686863/1758608420821875)*u5 +
    (291028086712398075958678/47482427362190625)*u6 +
    (2220106274522604847023941/142447282086571875)*u8 +
    (2967483400834152327535927/284894564173143750)*u9 +
    (115039837168589228125514/28489456417314375)*u10 +
    (560914871341159482011023/94964854724381250)*u11 +
    (669700486794281432302027/142447282086571875)*u12 +
    (369371922506206313814158/142447282086571875)*u14 +
    (4549370032608010958608853/569789128346287500)*u15 +
    (437291390330893272018989/28489456417314375)*u16 +
    (2144174347487193020282279/284894564173143750)*u18 +
    (437114484387067240329787/94964854724381250)*u19

def low3 (u : ℕ → ℝ) :=
  7382159272*u 3^2/25 - 48802570948793061968*u 3/49228003125 + 447455407478827665301*u
    4/196912012500 + 34295534109*u 5/125 - 1337670391112*u 6/625 +
    57029211674059364311/196912012500

theorem low3_nn (hw : Normal w) : 0 ≤ low3 (sums w) := by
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
  unfold low3
  linear_combination
    (231384663744985122008801/1507378646418750)*h.c0 +
    (468293411077797129372353/4522135939256250)*h.c1 +
    (7609449235189370858122739/5426563127107500)*h.c2 +
    (9830728003678311494803/3798594188975250)*u3 +
    (484208745909221625073541/7597188377950500)*u4 +
    (992518829936904438344/23448112277625)*u5 +
    (15456716291434458363433/633099031495875)*u6 +
    (233550339687080796245821/3798594188975250)*u8 +
    (15891110003430354860158/379859418897525)*u9 +
    (121568007842117327050843/7597188377950500)*u10 +
    (61274047690986476040383/2532396125983500)*u11 +
    (28725375176822275098431/1519437675590100)*u12 +
    (8030824859507640814943/759718837795050)*u14 +
    (48986930491697154270847/1519437675590100)*u15 +
    (118204158262013987113516/1899297094487625)*u16 +
    (117651340787262629700167/3798594188975250)*u18 +
    (11969016660936943622984/633099031495875)*u19

def low4 (u : ℕ → ℝ) :=
  15746371808*u 3^2/25 - 66133275094008626213*u 3/28130287500 + 2381248236279027884387*u
    4/393824025000 + 286647187311*u 5/500 - 3499377773844*u 6/625 +
    55162199951185916881/78764805000

theorem low4_nn (hw : Normal w) : 0 ≤ low4 (sums w) := by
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
  unfold low4
  linear_combination
    (6616784932072655732362861/15194376755901000)*h.c0 +
    (13120881668439677520755144/47482427362190625)*h.c1 +
    (70924122679998239300746099/18088543757025000)*h.c2 +
    (697344321580522069326263/126619806299175000)*u3 +
    (19388758308255611533120517/126619806299175000)*u4 +
    (77933517252948273944281/781603742587500)*u5 +
    (584543401084957498695943/10551650524931250)*u6 +
    (8625331539858966122136517/63309903149587500)*u8 +
    (12257423754669194178283649/126619806299175000)*u9 +
    (454015061363798224929913/12661980629917500)*u10 +
    (2471529002696209065977951/42206602099725000)*u11 +
    (694381644081413276511431/15827475787396875)*u12 +
    (400571784195895032640624/15827475787396875)*u14 +
    (19129947984873810171571711/253239612598350000)*u15 +
    (1863912055562958411909403/12661980629917500)*u16 +
    (9586271074527550201935373/126619806299175000)*u18 +
    (1942269182252014203741869/42206602099725000)*u19

def low5 (u : ℕ → ℝ) :=
  84581191038*u 3^2/125 - 22354636459276955941*u 3/7876480500 + 149453466677479940233*u
    4/17503290000 + 75683398383*u 5/125 - 4863947810202*u 6/625 +
    3599584728690792577/4500846000

theorem low5_nn (hw : Normal w) : 0 ≤ low5 (sums w) := by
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
  unfold low5
  linear_combination
    (6769152506449963519515937/11395782566925750)*h.c0 +
    (11809366758585560018336641/45583130267703000)*h.c1 +
    (368025686703931738024245193/65118757525290000)*h.c2 +
    (1385565474642320848753/227915651338515)*u3 +
    (19538489313118898356615303/91166260535406000)*u4 +
    (37986720666406317786727/281377347331500)*u5 +
    (532298487614224191146423/7597188377950500)*u6 +
    (7492381252574852002902623/45583130267703000)*u8 +
    (5788976176769069311128659/45583130267703000)*u9 +
    (4034160406573761101862827/91166260535406000)*u10 +
    (2520309615031406453186149/30388753511802000)*u11 +
    (5274214001101607665029551/91166260535406000)*u12 +
    (1605463911907593493021247/45583130267703000)*u14 +
    (1154757697284655333108817/11395782566925750)*u15 +
    (4574627929435985506707869/22791565133851500)*u16 +
    (2482871797005247597654163/22791565133851500)*u18 +
    (999445114523101427162651/15194376755901000)*u19

def low6 (u : ℕ → ℝ) :=
  6914616462*u 3^2/25 - 239268560915169607*u 3/187535250 + 2497406806120282043*u 4/500094000
    + 24443732313*u 5/100 - 561205222578*u 6/125 + 2148439532941901/8573040

theorem low6_nn (hw : Normal w) : 0 ≤ low6 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
  have u4 := ray1_nn hw
  unfold ray1 at u4
  have u5 := ray3_nn hw
  unfold ray3 at u5
  have u6 := ray23_nn hw
  unfold ray23 at u6
  have u7 := ray24_nn hw
  unfold ray24 at u7
  have u9 := ray26_nn hw
  unfold ray26 at u9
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
  have u17 := ray29_nn hw
  unfold ray29 at u17
  have u18 := ray30_nn hw
  unfold ray30 at u18
  have u19 := ray22_nn hw
  unfold ray22 at u19
  unfold low6
  linear_combination
    (7963777653441687588799/11594929437000)*h.c0 +
    (41400216796667197665709/23189858874000)*h.c2 +
    (267875811774160185359/6625673964000)*u3 +
    (386855892825308549/3000564000)*u4 +
    (112864396825724177651/4637971774800)*u5 +
    (26684740028547552013/1783835298000)*u6 +
    (27552713762491830271/282803157000)*u7 +
    (170856511133819597/1500282000)*u9 +
    (18547637539176309988399/92759435496000)*u11 +
    (5969003744151735592693/46379717748000)*u12 +
    (5225941484411474584831/23189858874000)*u13 +
    (60592224587390428511/1717767324000)*u14 +
    (5785026617789065164533/15459905916000)*u15 +
    (408962676844073268953/1449366179625)*u16 +
    (443461269676892924117/5153301972000)*u17 +
    (13959582594727647319079/46379717748000)*u18 +
    (911351383442024388889/2208557988000)*u19

def low14 (u : ℕ → ℝ) :=
  1812*u 3^2/125 - 58593583*u 3/1687500 + 96607091*u 4/1687500 + 1539*u 5/100 - 7248*u 6/125
    + 9401867/1687500

theorem low14_nn (hw : Normal w) (hc : 0 ≤ 7*(sums w 4-sums w 6)-(1-sums w 4)) : 0 ≤ low14 (sums w) := by
  have h := hw.region
  have u3 := ray0_nn hw
  unfold ray0 at u3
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
  unfold low14
  linear_combination
    (60368977421/87541610625)*h.c0 +
    (5245943819593/1750832212500)*h.c1 +
    (1901540053561/17508322125000)*u3 +
    (7298567655983/4377080531250)*u4 +
    (1214744799397/972684562500)*u5 +
    (14115099231427/17508322125000)*u6 +
    (267188688397/1667459250000)*u7 +
    (43851105453377/17508322125000)*u8 +
    (16078154575241/11672214750000)*u9 +
    (2113453879559/1750832212500)*u10 +
    (20004265262869/70033288500000)*u11 +
    (1894806356299/3890738250000)*u12 +
    (5227167762707/35016644250000)*u14 +
    (17139564830533/23344429500000)*u15 +
    (5342333358097/5002377750000)*u16 +
    (37071280843897/35016644250000)*u17 +
    (13800181944611/2918053687500)*hc

theorem short0_between (hw : Normal w) {N : ℝ} (ha : 9 ≤ N) (hb : N ≤ 38) :
    short0 N (sums w) ≤ (N-4)*smallBudget N 0 (1-sums w 3) (initial N (1-sums w 3) (1-sums w 4)) := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have h0 := low0_nn hw
  have h1 := low1_nn hw
  have h2 := low2_nn hw
  have h3 := low3_nn hw
  have h4 := low4_nn hw
  have h5 := low5_nn hw
  have h6 := low6_nn hw
  have hp : 0 ≤ ((N-9)^0*(38-N)^6*low0 (sums w) +
    (N-9)^1*(38-N)^5*low1 (sums w) +
    (N-9)^2*(38-N)^4*low2 (sums w) +
    (N-9)^3*(38-N)^3*low3 (sums w) +
    (N-9)^4*(38-N)^2*low4 (sums w) +
    (N-9)^5*(38-N)^1*low5 (sums w) +
    (N-9)^6*(38-N)^0*low6 (sums w))/29^6 := by positivity
  have h0 : 0 ≤ N := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < common N by unfold common;positivity)
  rw [mul_left_comm _ (N-4),smallBudget,mul_add,clear_four h0]
  apply sub_nonneg.mp
  convert! hp using 1
  simp only [low0,low1,low2,low3,low4,low5,low6,common,fourNumerator,spare,initial,short0,core0,
    core1,core2]
  norm_num
  ring

theorem short0_seven (hw : Normal w) (hn : (n:ℝ)=7) :
    short0 7 (sums w) ≤ (7-4)*smallBudget 7 0 (1-sums w 3) (initial 7 (1-sums w 3) (1-sums w 4)) := by
  have hc := hw.covariance
  rw [hn] at hc
  apply sub_nonneg.mp
  convert! low14_nn hw hc using 1
  norm_num [low14,smallBudget,firstFour,stepRatio,spare,initial,short0,core0,core1,core2]
  ring


end EK.Slice
