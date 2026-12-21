/- A 122-arc H04 witness, at the exact neighboring flow in layered.jsonl.gz,
file h1lp3-verify, row 8. Data order and proof are in LocalSearch.md. -/
import Msverify.K3.Historical.LocalSearch
import Msverify.K3.Q2.Dual

namespace Msverify.K3.Historical.Layered

open H03

section Certificate

variable {U E J : Type*} [Fintype E] [Fintype U] [Fintype J]
  [DecidableEq E] [DecidableEq U] [DecidableEq J]
  {t h : E → U} {s : U} {term : J → U}

noncomputable def scaled {B : Type*} (k : ℝ) (f : B → ℤ) (a : B) : ℝ := k * f a

omit [Fintype E] [DecidableEq U] [Fintype U] [DecidableEq J] in
theorem load_scaled (k : ℝ) (d : J → ℤ) (r : Routing t h s term) (a : E) :
    routingLoad t h (scaled k d) r a = scaled k (intRoutingLoad t h d r) a := by
  simp only [scaled, intRoutingLoad, routingLoad, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
    mul_assoc]

omit [Fintype U] [DecidableEq E] [DecidableEq J] in
theorem scaled_flow (k : ℝ) (hk : 0 < k) (d : J → ℤ) (f : E → ℤ) (hf : ∀ a, 0 ≤ f a)
    (hd : ∀ v, div t h f v = intMultiflowBalance s term d v) :
    FractionalMultiflow t h s term (scaled k d) (scaled k f) := by
  refine ⟨fun a => mul_nonneg hk.le (by exact_mod_cast hf a),fun v => ?_⟩
  unfold scaled
  rw [div_const_mul,div_intCast,hd,intMultiflowBalance,multiflowBalance,Int.cast_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold endpointBalance realEndpointBalance
  split_ifs <;> push_cast <;> ring

/-- Strict opposite signs of reduced costs on and off each selected path
rule out every improving or tying move that changes the load. -/
theorem strict_of_prices (k : ℝ) (hk : 0 < k)
    (d : J → ℤ) (f : E → ℤ) (hd : ∀ i, 0 < d i)
    (r : Routing t h s term) (φ : U → J → ℤ)
    (hcost : ∀ i a,
      let w := 2 * (intRoutingLoad t h d r a - f a) + d i - 2*d i * (r i).flow a
      let c := w + φ (t a) i - φ (h a) i
      ((r i).flow a = 1 → c < 0) ∧ ((r i).flow a = 0 → 0 < c)) :
    StrictLocalMinimum (routingLoad t h (scaled k d)) Search.Neighbor (scaled k f) r := by
  rintro _ ⟨i,p,rfl⟩ hne
  rw [Search.update_load] at hne
  let y := routingLoad t h (scaled k d) r
  let w := H01.localWeight (scaled k f) y (scaled k d i) (r i).arcs.toFinset
  let z := fun v => k * (φ v i : ℝ)
  let c := fun a => w a + (z (t a) - z (h a))
  have hc (a : E) : ((r i).flow a = 1 → c a < 0) ∧ ((r i).flow a = 0 → 0 < c a) := by
    have e : c a = k * (((2 * (intRoutingLoad t h d r a - f a) + d i -
         2*d i * (r i).flow a + φ (t a) i - φ (h a) i : ℤ) : ℝ)) := by
      dsimp only [c,w,z,y,H01.localWeight]
      rw [Search.presence,load_scaled]
      unfold scaled
      push_cast
      ring
    rw [e]
    exact ⟨fun ha => mul_neg_of_pos_of_neg hk (by exact_mod_cast (hcost i a).1 ha),
      fun ha => mul_pos hk (by exact_mod_cast (hcost i a).2 ha)⟩
  have cmp (a : E) : ((r i).flow a : ℝ) * c a ≤ (p.flow a : ℝ) * c a ∧
      ((r i).flow a ≠ p.flow a → ((r i).flow a : ℝ) * c a < (p.flow a : ℝ) * c a) := by
    rcases (r i).flow_eq_zero_or_one a with u|u <;> rcases p.flow_eq_zero_or_one a with v|v
    · simp [u,v]
    · simp [u,v, (hc a).2 u, ((hc a).2 u).le]
    · simp [u,v, (hc a).1 u, ((hc a).1 u).le]
    · simp [u,v]
  have ne : ∃ a, (r i).flow a ≠ p.flow a := by
    by_contra! he
    apply hne
    funext a
    simp [H01.movedLoad,Search.presence,he]
  obtain ⟨a,ha⟩ := ne
  have lt : (∑ b, ((r i).flow b : ℝ) * c b) < ∑ b, (p.flow b : ℝ) * c b :=
    Finset.sum_lt_sum (fun b _ => (cmp b).1) ⟨a,Finset.mem_univ a,(cmp a).2 ha⟩
  have sum (q : DirectedPath t h s (term i)) :
      ∑ b, (q.flow b : ℝ) * c b = H01.pathCost w q.arcs.toFinset +
        ∑ v, z v * realEndpointBalance s (term i) 1 v := by
    simp only [c,mul_add, Finset.sum_add_distrib]
    rw [← Q2.Dual.div_pairing t h z (fun a => (q.flow a : ℝ))]
    simp_rw [q.real_div_flow, ← Search.presence]
    simp [H01.indicator,H01.pathCost, -List.mem_toFinset]
  rw [sum,sum,add_lt_add_iff_right] at lt
  change H01.potential _ y < H01.potential _ (routingLoad t h (scaled k d) _)
  rw [Search.update_load, ← sub_pos, H01.quadratic_move_weight_formula]
  exact mul_pos (mul_pos hk (by exact_mod_cast hd i)) (sub_pos.mpr lt)

end Certificate

abbrev V := Fin 71
abbrev A := Fin 122
def source : V := 0
def denominator : ℤ := 6827055840000
def tail (i : A) : V :=
  ([
  0, 0, 1, 2, 2, 2, 3, 4, 5,
  6, 7, 7, 8, 9, 9, 10, 10, 11,
  11, 12, 13, 13, 14, 14, 15, 15, 16,
  17, 17, 18, 19, 19, 19, 20, 20, 20,
  21, 22, 22, 22, 23, 23, 23, 24, 24,
  25, 26, 26, 26, 27, 28, 29, 29, 30,
  31, 31, 32, 32, 33, 34, 35, 36, 36,
  37, 37, 38, 39, 38, 40, 41, 41, 42,
  42, 42, 43, 43, 43, 44, 44, 45, 46,
  46, 47, 48, 48, 49, 49, 49, 50, 50,
  51, 51, 52, 52, 53, 54, 55, 55, 56,
  56, 57, 57, 58, 58, 59, 59, 60, 60,
  61, 61, 62, 63, 63, 64, 65, 65, 66,
  67, 66, 69, 49, 29] : List V).getD i.val 0

def head (i : A) : V :=
  ([
  1, 2, 4, 4, 3, 5, 7, 6, 6,
  8, 8, 9, 10, 10, 11, 13, 12, 12,
  13, 14, 15, 14, 16, 17, 17, 18, 20,
  19, 20, 19, 21, 23, 22, 23, 21, 22,
  24, 26, 24, 25, 25, 26, 24, 29, 28,
  29, 29, 28, 27, 30, 31, 31, 30, 33,
  33, 32, 35, 34, 34, 36, 37, 38, 39,
  38, 39, 41, 41, 40, 42, 43, 44, 46,
  47, 45, 45, 47, 46, 45, 47, 48, 48,
  49, 49, 52, 51, 50, 52, 51, 53, 54,
  53, 54, 54, 53, 56, 55, 57, 58, 57,
  58, 61, 59, 61, 60, 62, 63, 62, 63,
  62, 63, 64, 65, 64, 67, 67, 66, 68,
  68, 69, 70, 55, 33] : List V).getD i.val 0

def terminal (i : Fin 3) : V :=
  ([
  66, 70, 68] : List V).getD i.val 0

def d (i : Fin 3) : ℤ :=
  ([
  27308223360000, 40962335040000, 40962335040000] : List ℤ).getD i.val 0

def x (i : A) : ℤ :=
  ([
  41501603491200, 67731289948800, 41501603491200, 1617805353600, 57296583338400, 8816901256800, 57296583338400, 43119408844800, 8816901256800,
  51936310101600, 0, 57296583338400, 51936310101600, 17682419426400, 39614163912000, 28702161723600, 40916567804400, 32638934998800,
  6975228913200, 73555502803200, 32036963508000, 3640427128800, 17017440660000, 60178489272000, 4678541208000, 27358422300000, 17017440660000,
  8871156676800, 55985873803200, 27358422300000, 7030111413600, 16108513122240, 13090954440960, 37264354395840, 14736652682400, 21002307384960,
  21766764096000, 17194381456032, 15501109393440, 1397770976448, 25893247330368, 14586446125152, 12893174062560, 12982868214624, 37178179337376,
  27291018306816, 11289596152032, 9910968236928, 10580263192224, 10580263192224, 47089147574304, 31851596304000, 9870930232416, 20451193424640,
  0, 78940743878304, 59113968119712, 19826775758592, 30292149561696, 50118925320288, 59113968119712, 22849777583308, 27269147736980,
  13795593140620, 45318374979092, 8736334469744, 72587522716072, 27909036254184, 27909036254184, 44120995568551, 37202861617265, 9119947060601,
  18789089193583, 0, 8351378376877, 21954643338856, 13814973852818, 21984196007123, 15218665610142, 30335574384000, 0,
  22934920913419, 55962398142581, 0, 30335574384000, 29132909193600, 8651741673600, 25333204377600, 29132909193600, 0,
  19483314004800, 36185464756800, 0, 8651741673600, 57267964872000, 36185464756800, 46227213388800, 5737715179200, 14743452340800,
  42524512531200, 17641617998400, 43329047731200, 22036219128000, 26226008582400, 24536944396800, 18792103334400, 0, 26226008582400,
  9057227414400, 30620609712000, 33594171811200, 68270558400000, 7368163228800, 40962335040000, 0, 68270558400000, 0,
  40962335040000, 40962335040000, 40962335040000, 15779463811200, 9840956137056] : List ℤ).getD i.val 0

def chosen : Fin 3 → List A
  | ⟨0,_⟩ => [
  0, 2, 7, 9, 12, 16, 19, 23, 28,
  35, 39, 45, 51, 55, 56, 60, 64, 66,
  70, 77, 79, 84, 90, 94, 99, 102, 109,
  111, 115]
  | ⟨1,_⟩ => [
  1, 5, 8, 9, 12, 16, 19, 23, 27,
  31, 42, 44, 50, 55, 57, 59, 62, 66,
  70, 78, 82, 85, 89, 95, 96, 101, 105,
  111, 115, 118, 119]
  | ⟨2,_⟩ => [
  1, 4, 6, 11, 14, 18, 20, 24, 28,
  33, 41, 47, 50, 55, 56, 60, 63, 65,
  69, 75, 82, 87, 90, 94, 98, 101, 104,
  110, 113, 117]

def safe : Fin 3 → List A
  | ⟨0,_⟩ => [
  0, 2, 7, 9, 12, 16, 19, 23, 28,
  35, 38, 43, 51, 54, 58, 59, 61, 67,
  68, 71, 81, 87, 91, 95, 96, 101, 105,
  111, 115]
  | ⟨1,_⟩ => [
  0, 2, 7, 9, 12, 16, 19, 22, 26,
  34, 36, 44, 50, 55, 57, 59, 62, 66,
  69, 74, 79, 84, 91, 95, 97, 102, 109,
  111, 115, 118, 119]
  | ⟨2,_⟩ => [
  1, 4, 6, 11, 14, 18, 21, 23, 28,
  33, 40, 45, 51, 55, 56, 60, 64, 66,
  69, 75, 82, 86, 93, 94, 99, 103, 106,
  110, 113, 117]

def price (i : V) : Fin 3 → ℤ
  | ⟨0,_⟩ => ([
  0, -55694983622399, 55694983622399, 50334710385598, -111389967244798, 147294074548798, -170320561574397, 44974437148797, -164960288337596,
  39614163911996, -159600015100795, 69618729527995, -132200257269594, -189696115187996, -170078369435993, -144537148763997, -176805027395994, -181202454539992,
  -171945770003998, -199354391243999, -183941308706391, -186106390711200, -198637700116310, -149237124058072, -202331695543201, -174125018709205, -205718239668375,
  -199570542692824, -167455160777954, -201398831962836, -193832469067669, -237793801210835, -204517725447442, -210485577850836, -243761653614229, -213512768246865,
  -234766610814806, -222507811046288, -253157942621423, -285836337644471, -281667791769792, -321778489636614, -310177640918161, -300787587333717, -286951319431143,
  -303611488085388, -301109311679364, -320447595945328, -336974413493387, -319670930146203, -268703855093404, -370337338901386, -309666190133404, -300071073470985,
  -415400045054987, -378538081128588, -305374109774984, -361759614466189, -363114911477383, -257260146408590, -388258705282184, -379879126373382, -370685357842183,
  -413812122437381, -401240225534982, -441120345797380, -468428569157379, -413812122437381, -441120345797380, -441120345797380, -413812122437381] : List ℤ).getD i.val 0
  | ⟨1,_⟩ => ([
  0, 12575574777599, -12575574777599, -4281736334400, 25151149555198, 10752957748802, 34081490275203, 4012102108799, 25787651832004,
  12305940551998, 17493813388805, 55964617847997, 31239459540006, 1051824981604, -20292764306393, 59864903085603, -13365310586394, -45070961090392,
  46110393525602, -21850939403991, -6437856866395, 5051172808804, -7070513245912, -13105630608470, 2070356306411, -23929790229207, -496941117977,
  19304867537574, -31323667328340, 17066954917160, 38287429492327, -2614957356947, 17007006726446, 38347377683046, 18315790249263, 76282522327021,
  -40959725351312, 135558037927596, -45696945477929, -54535685785271, -60552682946298, -104131949457414, -75408420414667, -69486935474517, -82958890931943,
  -45227357188272, -56154548140154, -72433887112226, -15192213100155, -61471678277387, -78775161624586, 10748918087412, -37812826584588, -96078644971787,
  -37812826584585, -69221421058184, -33111122875788, -120713512795783, -39734516376585, -84484603138182, -51224198501386, -115034413752584, -92186533541385,
  -81106474766981, -54880466184582, -122068809806980, -163031144846979, -81106474766981, -122068809806980, -203993479886978, -244955814926977] : List ℤ).getD i.val 0
  | ⟨2,_⟩ => ([
  0, 12575574777599, -12575574777599, -86206406414398, 25151149555198, 92677627828800, 34491113625597, -159837238051197, -118874903011198,
  -233468069687996, -227870573500797, -271734062471995, -296049597429596, -244722185258394, -265657151195997, -267833777234393, -258729697475998, -236228524610392,
  -281588286794394, -295342796354395, -252621490456791, -268440684141596, -280562370196316, -286187864208470, -271011877293597, -297012023829207, -274398421418773,
  -254596612763222, -253258022852628, -256015278682846, -234794804107679, -224549312881235, -204927348797842, -234734855916960, -254356820000353, -227576503277265,
  -231707665520930, -250225657756688, -236854508997927, -245283625954873, -251710246466296, -213364842897414, -266565983934665, -260644498994515, -110267114291945,
  -236384920708270, -247312111660152, -263591450632226, -206349776620153, -252629241797387, -188008055064588, -262333315512586, -228970390104588, -205721161762185,
  -293741909986187, -243225834379788, -224678309746184, -213202879387783, -214148553048585, -176973969730182, -225638235173386, -207523780344584, -185085523483781,
  -237127917298187, -211311532066180, -196165582258188, -155203247218189, -252273867106179, -293236202146178, -114240912178190, -73278577138191] : List ℤ).getD i.val 0

abbrev Route := Routing tail head source terminal

def bad : Route := fun i =>
  ⟨chosen i, by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide⟩

def good : Route := fun i =>
  ⟨safe i, by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide⟩

theorem dag : IsRankedDAG tail head := ⟨Fin.val,by decide +kernel⟩

theorem balanced : ∀ v, div tail head x v = intMultiflowBalance source terminal d v := by
  decide +kernel

theorem comparison :
    ∀ i (a : A),
      let w := 2 * (intRoutingLoad tail head d bad a - x a) + d i - 2*d i * (bad i).flow a
      let c := w + price (tail a) i - price (head a) i
      ((bad i).flow a = 1 → c < 0) ∧ ((bad i).flow a = 0 → 0 < c) := by
  decide +kernel

theorem controls :
    |intRoutingLoad tail head d bad 90 - x 90| * 9900 = 70747 * denominator ∧
    ∀ a, |intRoutingLoad tail head d good a - x a| ≤ 6 * denominator := by
  decide +kernel

noncomputable def unit : ℝ := (denominator : ℝ)⁻¹
noncomputable def demand := scaled unit d
noncomputable def flow := scaled unit x
noncomputable def load (p : Route) := routingLoad tail head demand p

theorem exact :
    IsRankedDAG tail head ∧ Function.Injective terminal ∧
    (∀ i, terminal i ≠ source) ∧
    (demand 0 = 4 ∧ demand 1 = 6 ∧ demand 2 = 6) ∧
    FractionalMultiflow tail head source terminal demand flow ∧
    StrictLocalMinimum load Search.Neighbor flow bad ∧
    |load bad 90 - flow 90| = 70747/9900 ∧ ¬ FinalGoodAt load 6 flow bad ∧
    FinalGoodAt load 6 flow good := by
  have hu : 0 < unit := by norm_num [unit,denominator]
  have he (p : Route) (a : A) :
      |load p a - flow a| = unit * (|intRoutingLoad tail head d p a - x a| : ℤ) := by
    unfold load demand flow
    rw [load_scaled,scaled,scaled,← mul_sub,abs_mul,abs_of_pos hu, Int.cast_abs,Int.cast_sub]
  have h : |load bad 90 - flow 90| = 70747/9900 := by
    rw [he]
    have e : (↑|intRoutingLoad tail head d bad 90 - x 90| : ℝ) * 9900 =
        70747 * (denominator:ℝ) := by exact_mod_cast controls.1
    norm_num [unit,denominator] at e ⊢
    linarith
  refine ⟨dag,by unfold Function.Injective; decide,by decide,?_,
    scaled_flow unit hu d x (by decide +kernel) balanced,
    strict_of_prices unit hu d x (by decide) bad price comparison,h,?_,?_⟩
  · have e : d 0 = 4 * denominator ∧ d 1 = 6 * denominator ∧ d 2 = 6 * denominator := by decide
    norm_num [demand,scaled,e.1,e.2.1,e.2.2,unit,denominator]
  · intro hh
    have hb := hh 90
    rw [h] at hb
    norm_num at hb
  · intro a
    rw [he]
    have b : (↑|intRoutingLoad tail head d good a - x a| : ℝ) ≤ 6 * (denominator:ℝ) :=
      by exact_mod_cast controls.2 a
    exact (mul_le_mul_of_nonneg_left b hu.le).trans (by norm_num [unit,denominator])

end Msverify.K3.Historical.Layered
