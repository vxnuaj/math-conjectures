import EvenKhintchine.SliceSigns

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable {s y q : ℝ}

theorem upper_nonneg (large : Bool) (y : ℝ) : 0 ≤ upperPoly large y := by
  cases large
  · exact shortB_nonneg _
  · exact longB_nonneg _

theorem above_tangent (large : Bool) (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    (ht : 0 ≤ y) : tangent q (s*y) ≤ poly large q y := by
  have hl : 0 ≤ lowerPoly large y+1 := by
    cases large
    · exact shortA_pos _ ht
    · exact longA_pos _ ht
  unfold tangent poly mix
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg hq.le (upper_nonneg large y),
    mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (by linarith : 0 ≤ 2-q) (mul_nonneg hs.le ht))]

def test0 (z y : ℝ) := integrated
    (1945349/1953125) (259*(134162*z - 9315)/15625000) (9*(7714315*z - 2749911)/15625000)
    (3*(93317182*z - 35508435)/62500000) (3*(55863435*z - 17776582)/62500000) (177*(180149*z -
    40710)/31250000) (3481*(1035*z - 118)/15625000) (205379*z/7812500) y

private theorem side00 (hl : (-9/2) ≤ y) (hr : y ≤ 0) :
    0 ≤ test0 0 y + shortA y := by
  unfold test0 integrated shortA
  by_cases hit1 : y ≤ (-9/4)
  · have hl : 0 ≤ y-(-9/2) := by linarith
    have hu : 0 ≤ (-9/4)-y := by linarith
    have hp : 0 ≤ (5034619884352*((-9/4)-y)^6 + (y-(-9/2))*(21257820720096*((-9/4)-y)^5 +
        (y-(-9/2))*(33607484370672*((-9/4)-y)^4 + (y-(-9/2))*(24774077009600*((-9/4)-y)^3 +
        (y-(-9/2))*(8136386089764*((-9/4)-y)^2 + (y-(-9/2))*(899710179666*((-9/4)-y)^1 +
        (y-(-9/2))*(43970743435)))))))/(871895390625000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-27/16)
  · have hl : 0 ≤ y-(-9/4) := by linarith
    have hu : 0 ≤ (-27/16)-y := by linarith
    have hp : 0 ≤ (180104165109760*((-27/16)-y)^6 + (y-(-9/4))*(429478014345216*((-27/16)-y)^5 +
        (y-(-9/4))*(545961058877184*((-27/16)-y)^4 + (y-(-9/4))*(1468989341227520*((-27/16)-y)^3 +
        (y-(-9/4))*(2720675804990352*((-27/16)-y)^2 + (y-(-9/4))*(2151245680394496*((-27/16)-y)^1
        + (y-(-9/4))*(602862860168797)))))))/(871895390625000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ (-9/8)
  · have hl : 0 ≤ y-(-27/16) := by linarith
    have hu : 0 ≤ (-9/8)-y := by linarith
    have hp : 0 ≤ (602862860168797*((-9/8)-y)^6 + (y-(-27/16))*(5083108641631068*((-9/8)-y)^5 +
        (y-(-27/16))*(17379990611173212*((-9/8)-y)^4 +
        (y-(-27/16))*(30704647509922976*((-9/8)-y)^3 +
        (y-(-27/16))*(29615676340232112*((-9/8)-y)^2 +
        (y-(-27/16))*(14838134606973888*((-9/8)-y)^1 +
        (y-(-27/16))*(3027251800132672)))))))/(871895390625000) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ y-(-9/8) := by linarith
  have hu : 0 ≤ 0-y := by linarith
  have hp : 0 ≤ (47300809377073*(0-y)^6 + (y-(-9/8))*(387722862319380*(0-y)^5 +
      (y-(-9/8))*(1281213440150352*(0-y)^4 + (y-(-9/8))*(2183859797939072*(0-y)^3 +
      (y-(-9/8))*(2028899499214848*(0-y)^2 + (y-(-9/8))*(975500498780160*(0-y)^1 +
      (y-(-9/8))*(189560263475200)))))))/(871895390625000) := by positivity
  convert! hp using 1
  ring

private theorem side01 (hl : (-9/2) ≤ y) (hr : y ≤ 0) :
    0 ≤ test0 1 y + shortA y := by
  unfold test0 integrated shortA
  by_cases hit1 : y ≤ (-27/8)
  · have hl : 0 ≤ y-(-9/2) := by linarith
    have hu : 0 ≤ (-27/8)-y := by linarith
    have hp : 0 ≤ (6286085918064640*((-27/8)-y)^7 + (y-(-9/2))*(50909115552169984*((-27/8)-y)^6 +
        (y-(-9/2))*(153003023050358784*((-27/8)-y)^5 +
        (y-(-9/2))*(235339971423103232*((-27/8)-y)^4 +
        (y-(-9/2))*(204944159205860480*((-27/8)-y)^3 +
        (y-(-9/2))*(102151333079372064*((-27/8)-y)^2 + (y-(-9/2))*(27149157501950032*((-27/8)-y)^1
        + (y-(-9/2))*(2988881871320413))))))))/(86317643671875000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-9/4)
  · have hl : 0 ≤ y-(-27/8) := by linarith
    have hu : 0 ≤ (-9/4)-y := by linarith
    have hp : 0 ≤ (2988881871320413*((-9/4)-y)^7 + (y-(-27/8))*(14695188696535750*((-9/4)-y)^6 +
        (y-(-27/8))*(27427520246886372*((-9/4)-y)^5 + (y-(-27/8))*(24506645440573880*((-9/4)-y)^4
        + (y-(-27/8))*(11748668578528112*((-9/4)-y)^3 + (y-(-27/8))*(5214447956684064*((-9/4)-y)^2
        + (y-(-27/8))*(3251070167342272*((-9/4)-y)^1 +
        (y-(-27/8))*(1006735020015232))))))))/(86317643671875000) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ y-(-9/4) := by linarith
  have hu : 0 ≤ 0-y := by linarith
  have hp : 0 ≤ (7865117343869*(0-y)^7 + (y-(-9/4))*(114369492856526*(0-y)^6 +
      (y-(-9/4))*(735095192072604*(0-y)^5 + (y-(-9/4))*(2284790449256248*(0-y)^4 +
      (y-(-9/4))*(3784167257267776*(0-y)^3 + (y-(-9/4))*(3474402838538496*(0-y)^2 +
      (y-(-9/4))*(1680337942590464*(0-y)^1 +
      (y-(-9/4))*(340778978355200))))))))/(86317643671875000) := by positivity
  convert! hp using 1
  ring

theorem range0 (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hl : (-9/2) ≤ y) (hr : y ≤ 0) (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly false q y := by
  let z := (1-q/2)*s
  have hz : 0 ≤ z := mul_nonneg (by linarith) hs.le
  have hz' : z ≤ 1 := (mul_le_of_le_one_left hs.le (by linarith)).trans hv
  have hw : 0 ≤ test0 z y + shortA y := by
    have ha := mul_nonneg (sub_nonneg.mpr hz') (side00 hl hr)
    have hb := mul_nonneg hz (side01 hl hr)
    unfold test0 integrated at ha hb ⊢
    linarith only [ha,hb]
  refine curve_support hq hu hs hv hy (fun x => (118*x^2 + 345*x + 518)/500) ?_
    (1945349/1953125) (259*(134162*z - 9315)/15625000) (9*(7714315*z - 2749911)/15625000)
    (3*(93317182*z - 35508435)/62500000) (3*(55863435*z - 17776582)/62500000) (177*(180149*z -
    40710)/31250000) (3481*(1035*z - 118)/15625000) (205379*z/7812500) ?_ ?_
  · intro x
    nlinarith only [sq_nonneg (472*x+690)]
  · intro x
    unfold kernel z
    ring
  · change -(1-q)*test0 z y ≤ (1-q)*shortA y+q*upperPoly false y
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg hq.le (upper_nonneg false y)]

def test1 (z y : ℝ) := integrated
    (1936732/1953125) (263*(276676*z - 28353)/31250000) (3*(100571726*z - 37993375)/62500000)
    ((481684500*z - 184237067)/100000000) ((281509667*z - 87187425)/100000000) (669*(763125*z
    - 162121)/500000000) (49729*(2181*z - 223)/500000000) (11089567*z/500000000) y

private theorem side10 (hl : (-4) ≤ y) (hr : y ≤ (-3/2)) :
    0 ≤ test1 0 y + longA y := by
  unfold test1 integrated longA
  by_cases hit1 : y ≤ (-27/8)
  · have hl : 0 ≤ y-(-4) := by linarith
    have hu : 0 ≤ (-27/8)-y := by linarith
    have hp : 0 ≤ (45530621407920128*((-27/8)-y)^6 + (y-(-4))*(195095454440194048*((-27/8)-y)^5 +
        (y-(-4))*(341934206169272320*((-27/8)-y)^4 + (y-(-4))*(313098471036047360*((-27/8)-y)^3 +
        (y-(-4))*(157687246444086720*((-27/8)-y)^2 + (y-(-4))*(41392279320996168*((-27/8)-y)^1 +
        (y-(-4))*(4437206759286533)))))))/(1640625000000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-11/4)
  · have hl : 0 ≤ y-(-27/8) := by linarith
    have hu : 0 ≤ (-11/4)-y := by linarith
    have hp : 0 ≤ (4437206759286533*((-11/4)-y)^6 + (y-(-27/8))*(11854201790442228*((-11/4)-y)^5 +
        (y-(-27/8))*(9996858791317020*((-11/4)-y)^4 + (y-(-27/8))*(2661409162644960*((-11/4)-y)^3
        + (y-(-27/8))*(1384571160143920*((-11/4)-y)^2 +
        (y-(-27/8))*(2012956118422848*((-11/4)-y)^1 +
        (y-(-27/8))*(713006344090688)))))))/(1640625000000000) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ y-(-11/4) := by linarith
  have hu : 0 ≤ (-3/2)-y := by linarith
  have hp : 0 ≤ (11140724126417*((-3/2)-y)^6 + (y-(-11/4))*(137628155574792*((-3/2)-y)^5 +
      (y-(-11/4))*(646960274064580*((-3/2)-y)^4 + (y-(-11/4))*(1060304169978240*((-3/2)-y)^3 +
      (y-(-11/4))*(729719619743280*((-3/2)-y)^2 + (y-(-11/4))*(198486601325952*((-3/2)-y)^1 +
      (y-(-11/4))*(11674292272832)))))))/(1640625000000000) := by positivity
  convert! hp using 1
  ring

private theorem side11 (hl : (-4) ≤ y) (hr : y ≤ (-3/2)) :
    0 ≤ test1 1 y + longA y := by
  unfold test1 integrated longA
  by_cases hit1 : y ≤ (-27/8)
  · have hl : 0 ≤ y-(-4) := by linarith
    have hu : 0 ≤ (-27/8)-y := by linarith
    have hp : 0 ≤ (3648239806313398272*((-27/8)-y)^7 + (y-(-4))*(18995236933026709504*((-27/8)-y)^6 +
        (y-(-4))*(41579136812919488512*((-27/8)-y)^5 +
        (y-(-4))*(49442191895059435520*((-27/8)-y)^4 +
        (y-(-4))*(34360621917582187520*((-27/8)-y)^3 +
        (y-(-4))*(13894510183312355712*((-27/8)-y)^2 + (y-(-4))*(3014129206681167504*((-27/8)-y)^1
        + (y-(-4))*(270194796704694197))))))))/(90234375000000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-49/16)
  · have hl : 0 ≤ y-(-27/8) := by linarith
    have hu : 0 ≤ (-49/16)-y := by linarith
    have hp : 0 ≤ (34584933978200857216*((-49/16)-y)^7 + (y-(-27/8))*(170237537543514280512*((-49/16)-y)^6 +
        (y-(-27/8))*(342624033287633403936*((-49/16)-y)^5 +
        (y-(-27/8))*(359738733057304820560*((-49/16)-y)^4 +
        (y-(-27/8))*(207944979457302365560*((-49/16)-y)^3 +
        (y-(-27/8))*(64327270615797269036*((-49/16)-y)^2 +
        (y-(-27/8))*(9985437215309230262*((-49/16)-y)^1 +
        (y-(-27/8))*(835848786436439991))))))))/(90234375000000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ (-11/4)
  · have hl : 0 ≤ y-(-49/16) := by linarith
    have hu : 0 ≤ (-11/4)-y := by linarith
    have hp : 0 ≤ (835848786436439991*((-11/4)-y)^7 + (y-(-49/16))*(1716445794800929612*((-11/4)-y)^6 +
        (y-(-49/16))*(14713322092747465136*((-11/4)-y)^5 +
        (y-(-49/16))*(70239153984319706560*((-11/4)-y)^4 +
        (y-(-49/16))*(139675087985706210560*((-11/4)-y)^3 +
        (y-(-49/16))*(136495960155792679936*((-11/4)-y)^2 +
        (y-(-49/16))*(65804818694897242112*((-11/4)-y)^1 +
        (y-(-49/16))*(12577523689480994816))))))))/(90234375000000000) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ y-(-11/4) := by linarith
  have hu : 0 ≤ (-3/2)-y := by linarith
  have hp : 0 ≤ (767671123625549*((-3/2)-y)^7 + (y-(-11/4))*(10802859762710318*((-3/2)-y)^6 +
      (y-(-11/4))*(54355289067537604*((-3/2)-y)^5 + (y-(-11/4))*(120765169089682840*((-3/2)-y)^4
      + (y-(-11/4))*(138311473381161840*((-3/2)-y)^3 +
      (y-(-11/4))*(86032653407711904*((-3/2)-y)^2 + (y-(-11/4))*(27975092250661568*((-3/2)-y)^1
      + (y-(-11/4))*(3814908169834624))))))))/(90234375000000000) := by positivity
  convert! hp using 1
  ring

theorem range1 (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hl : (-4) ≤ y) (hr : y ≤ (-3/2)) (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly true q y := by
  let z := (1-q/2)*s
  have hz : 0 ≤ z := mul_nonneg (by linarith) hs.le
  have hz' : z ≤ 1 := (mul_le_of_le_one_left hs.le (by linarith)).trans hv
  have hw : 0 ≤ test1 z y + longA y := by
    have ha := mul_nonneg (sub_nonneg.mpr hz') (side10 hl hr)
    have hb := mul_nonneg hz (side11 hl hr)
    unfold test1 integrated at ha hb ⊢
    linarith only [ha,hb]
  refine curve_support hq hu hs hv hy (fun x => (223*x^2 + 727*x + 1052)/1000) ?_
    (1936732/1953125) (263*(276676*z - 28353)/31250000) (3*(100571726*z - 37993375)/62500000)
    ((481684500*z - 184237067)/100000000) ((281509667*z - 87187425)/100000000) (669*(763125*z
    - 162121)/500000000) (49729*(2181*z - 223)/500000000) (11089567*z/500000000) ?_ ?_
  · intro x
    nlinarith only [sq_nonneg (446*x+727)]
  · intro x
    unfold kernel z
    ring
  · change -(1-q)*test1 z y ≤ (1-q)*longA y+q*upperPoly true y
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg hq.le (upper_nonneg true y)]

def test2 (z y : ℝ) := integrated
    (499998499/500000000) (1001*(1002001*z - 1005)/500000000) (3*(335670335*z -
    56327828)/500000000) ((646629984*z - 141317405)/500000000) ((244832405*z -
    50622852)/500000000) (309*(215328*z - 34505)/500000000) (10609*(1005*z - 103)/500000000)
    (1092727*z/500000000) y

private theorem side20 (hl : (-3/2) ≤ y) (hr : y ≤ (-63/100)) :
    0 ≤ test2 0 y + longA y := by
  unfold test2 integrated longA
  have hl : 0 ≤ y-(-3/2) := by linarith
  have hu : 0 ≤ (-63/100)-y := by linarith
  have hp : 0 ≤ (22420751902484375000000*((-63/100)-y)^6 +
      (y-(-3/2))*(111108166224993750000000*((-63/100)-y)^5 +
      (y-(-3/2))*(209892700199782368750000*((-63/100)-y)^4 +
      (y-(-3/2))*(186348059914436320000000*((-63/100)-y)^3 +
      (y-(-3/2))*(76608019543696947412500*((-63/100)-y)^2 +
      (y-(-3/2))*(11641134527613378762600*((-63/100)-y)^1 +
      (y-(-3/2))*(265588838587331711057)))))))/(45530751105945000000000) := by positivity
  convert! hp using 1
  ring

private theorem side21 (hl : (-3/2) ≤ y) (hr : y ≤ (-63/100)) :
    0 ≤ test2 1 y + longA y := by
  unfold test2 integrated longA
  by_cases hit1 : y ≤ (-213/200)
  · have hl : 0 ≤ y-(-3/2) := by linarith
    have hu : 0 ≤ (-213/200)-y := by linarith
    have hp : 0 ≤ (262302986604500000000000000*((-213/200)-y)^7 +
        (y-(-3/2))*(1616629080677561000000000000*((-213/200)-y)^6 +
        (y-(-3/2))*(3975865082696527890000000000*((-213/200)-y)^5 +
        (y-(-3/2))*(4994074961485937611300000000*((-213/200)-y)^4 +
        (y-(-3/2))*(3389507975774718574735000000*((-213/200)-y)^3 +
        (y-(-3/2))*(1216984447862172461809950000*((-213/200)-y)^2 +
        (y-(-3/2))*(226273524270884274631814300*((-213/200)-y)^1 +
        (y-(-3/2))*(26261367886509835983443987))))))))/(43572928808389365000000000) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ y-(-213/200) := by linarith
  have hu : 0 ≤ (-63/100)-y := by linarith
  have hp : 0 ≤ (26261367886509835983443987*((-63/100)-y)^7 +
      (y-(-213/200))*(141385626140253429136401518*((-63/100)-y)^6 +
      (y-(-213/200))*(707657059078387388837473308*((-63/100)-y)^5 +
      (y-(-213/200))*(2557108054816703640819958360*((-63/100)-y)^4 +
      (y-(-213/200))*(5059991202879111695456344720*((-63/100)-y)^3 +
      (y-(-213/200))*(5341142491322032798194927264*((-63/100)-y)^2 +
      (y-(-213/200))*(2857145045052129120150560576*((-63/100)-y)^1 +
      (y-(-213/200))*(611418791182698342003115136))))))))/(43572928808389365000000000) := by positivity
  convert! hp using 1
  ring

theorem range2 (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hl : (-3/2) ≤ y) (hr : y ≤ (-63/100)) (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly true q y := by
  let z := (1-q/2)*s
  have hz : 0 ≤ z := mul_nonneg (by linarith) hs.le
  have hz' : z ≤ 1 := (mul_le_of_le_one_left hs.le (by linarith)).trans hv
  have hw : 0 ≤ test2 z y + longA y := by
    have ha := mul_nonneg (sub_nonneg.mpr hz') (side20 hl hr)
    have hb := mul_nonneg hz (side21 hl hr)
    unfold test2 integrated at ha hb ⊢
    linarith only [ha,hb]
  refine curve_support hq hu hs hv hy (fun x => (103*x^2 + 335*x + 1001)/1000) ?_
    (499998499/500000000) (1001*(1002001*z - 1005)/500000000) (3*(335670335*z -
    56327828)/500000000) ((646629984*z - 141317405)/500000000) ((244832405*z -
    50622852)/500000000) (309*(215328*z - 34505)/500000000) (10609*(1005*z - 103)/500000000)
    (1092727*z/500000000) ?_ ?_
  · intro x
    nlinarith only [sq_nonneg (206*x+335)]
  · intro x
    unfold kernel z
    ring
  · change -(1-q)*test2 z y ≤ (1-q)*longA y+q*upperPoly true y
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg hq.le (upper_nonneg true y)]

def test3 (z y : ℝ) := integrated
    (1) (2*z) (831*(2000*z - 277)/1000000) ((449187000*z - 81916933)/500000000) ((142579933*z
    - 24797151)/500000000) (219*(149729*z - 20221)/500000000) (5329*(831*z - 73)/500000000)
    (389017*z/500000000) y

private theorem side30 (hl : (-63/100) ≤ y) (hr : y ≤ 0) :
    0 ≤ test3 0 y + longA y := by
  unfold test3 integrated longA
  have hl : 0 ≤ y-(-63/100) := by linarith
  have hu : 0 ≤ 0-y := by linarith
  have hp : 0 ≤ (1793658044025032273447*(0-y)^6 + (y-(-63/100))*(3495976970157145969500*(0-y)^5 +
      (y-(-63/100))*(2457537624402687930000*(0-y)^4 +
      (y-(-63/100))*(14209157633669416000000*(0-y)^3 +
      (y-(-63/100))*(35414144866616700000000*(0-y)^2 +
      (y-(-63/100))*(31204879908330000000000*(0-y)^1 +
      (y-(-63/100))*(9257651573000000000000)))))))/(6564967731945000000000) := by positivity
  convert! hp using 1
  ring

private theorem side31 (hl : (-63/100) ≤ y) (hr : y ≤ 0) :
    0 ≤ test3 1 y + longA y := by
  unfold test3 integrated longA
  have hl : 0 ≤ y-(-63/100) := by linarith
  have hu : 0 ≤ 0-y := by linarith
  have hp : 0 ≤ (800049611312458397329927*(0-y)^7 + (y-(-63/100))*(21686787704532182526191800*(0-y)^6 +
      (y-(-63/100))*(129932413249730271891060000*(0-y)^5 +
      (y-(-63/100))*(356697598308425557610000000*(0-y)^4 +
      (y-(-63/100))*(532674723626714410700000000*(0-y)^3 +
      (y-(-63/100))*(448547391930372420000000000*(0-y)^2 +
      (y-(-63/100))*(200733823751860000000000000*(0-y)^1 +
      (y-(-63/100))*(37209243022600000000000000))))))))/(4549522638237885000000000) := by positivity
  convert! hp using 1
  ring

theorem range3 (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hl : (-63/100) ≤ y) (hr : y ≤ 0) (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly true q y := by
  let z := (1-q/2)*s
  have hz : 0 ≤ z := mul_nonneg (by linarith) hs.le
  have hz' : z ≤ 1 := (mul_le_of_le_one_left hs.le (by linarith)).trans hv
  have hw : 0 ≤ test3 z y + longA y := by
    have ha := mul_nonneg (sub_nonneg.mpr hz') (side30 hl hr)
    have hb := mul_nonneg hz (side31 hl hr)
    unfold test3 integrated at ha hb ⊢
    linarith only [ha,hb]
  refine curve_support hq hu hs hv hy (fun x => 73*x^2/1000 + 277*x/1000 + 1) ?_
    (1) (2*z) (831*(2000*z - 277)/1000000) ((449187000*z - 81916933)/500000000) ((142579933*z
    - 24797151)/500000000) (219*(149729*z - 20221)/500000000) (5329*(831*z - 73)/500000000)
    (389017*z/500000000) ?_ ?_
  · intro x
    nlinarith only [sq_nonneg (146*x+277)]
  · intro x
    unfold kernel z
    ring
  · change -(1-q)*test3 z y ≤ (1-q)*longA y+q*upperPoly true y
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg hq.le (upper_nonneg true y)]

theorem central_left (large : Bool) (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    (hv : s ≤ 1) (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly large q y := by
  have ha := factor_pos hq
  have hw : 0 ≤ weight y := sq_nonneg _
  rcases le_or_gt 0 y with hr|hr
  · exact (curve_tangent hq hu hs hv hy).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (above_tangent large hq hu hs hr) (by positivity)) _)
  have ht (hl : 0 ≤ lowerPoly large y) :
      |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly large q y := by
    have hh : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith)
    have hi (t) (h : t < 1/s) : (curve hq hs).j t ≤ 0 := by
      have h0 := sub_nonneg.mpr hu
      have h1 := base_pos hs h
      simp only [curve]
      simpa only [neg_mul,neg_nonpos] using (by positivity : 0 ≤ 24*factor q*(1-q)*s^4*(1-s*t)^(q-2))
    have hp : 0 ≤ poly large q y := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl)
      (mul_nonneg hq.le (upper_nonneg _ _))
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    exact ((curve hq hs).le_herm hh hi ((le_div_iff₀ hs).mpr (by rwa [mul_comm]))).trans
      (le_add_of_nonneg_right (by positivity))
  cases large
  · rcases le_total y (-9/2) with hl|hl
    · exact ht (shortA_left _ hl)
    exact range0 hq hu hs hv hl hr.le hy
  rcases le_total y (-4) with hl|hl
  · exact ht (longA_left _ hl)
  rcases le_total y (-3/2) with hm|hm
  · exact range1 hq hu hs hv hl hm hy
  rcases le_total y (-63/100) with hn|hn
  · exact range2 hq hu hs hv hm hn hy
  exact range3 hq hu hs hv hn hr.le hy

end EK.Slice
