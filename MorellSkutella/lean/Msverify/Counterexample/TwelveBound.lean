/- The three entrances to the central sink are all impossible
   below discrepancy 138. See Twelve.md. -/
import Msverify.Counterexample.TwelveGraph
import Msverify.Counterexample.ReduceBound

namespace Msverify.Twelve

open Reduce (Fork Letter)
open Node Place Step House Reduce.Fork Reduce.Letter

abbrev Routes := Routing tail head source sink
variable (p : Routes)

noncomputable def load := routingLoad tail head demand p

theorem quantum (a : Arc) : load p a = 0 ∨ 83 ≤ load p a := by
  by_cases h : ∃ i, (p i).flow a = 1
  · right
    obtain ⟨i,hi⟩ := h
    have hs := Finset.single_le_sum (f := fun j => demand j * ((p j).flow a : ℝ))
      (fun j _ => mul_nonneg (by linarith [(demand_bounds j).1])
        (show (0:ℝ) ≤ (p j).flow a by exact_mod_cast (p j).flow_nonneg a)) (Finset.mem_univ i)
    rw [hi,Int.cast_one,mul_one] at hs
    exact (demand_bounds i).1.trans hs
  left
  unfold load routingLoad
  apply Finset.sum_eq_zero
  intro i _
  rw [((p i).flow_eq_zero_or_one a).resolve_right (fun hi => h ⟨i,hi⟩)]
  simp

theorem law (v : Node) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem sink_load (j : Index) : incidence (load p) (sink j) = -demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

theorem choice {a b : Arc} (j : Index) (hs : load p a + load p b = demand j) :
    (load p a = demand j ∧ load p b = 0) ∨ (load p a = 0 ∧ load p b = demand j) := by
  rcases quantum p a with ha|ha
  · exact Or.inr ⟨ha,by simpa [ha] using hs⟩
  rcases quantum p b with hb|hb
  · exact Or.inl ⟨by simpa [hb] using hs,hb⟩
  linarith [(demand_bounds j).2]

def Below : Prop := ∀ a, |load p a - x a| < 138


theorem small_arithmetic {a c d q r : ℝ}
    (ha : a = 137 ∨ a = 0) (hc : c = 92 ∨ c = 0)
    (hd : d = 137 ∨ d = 0) (hq : q = 0 ∨ 83 ≤ q)
    (hr : r = 0 ∨ 83 ≤ r) (hs : q + r = 229 - d - c)
    (hV : d + c + q < 229) (hU : d + c + q - a < 137)
    (hT : 92 < 137 + d + c + q - a) (hR : 0 < 137 + c + q - a)
    (hP : 137 + c - a < 229) (hQ : 0 < d + c) : False := by
  have q0 : 0 ≤ q := by rcases hq with h|h <;> linarith only [h]
  rcases hd with h|h
  · have cz := hc.resolve_left (by intro he; linarith only [he,h,hV,q0])
    have az := ha.resolve_right (by intro he; linarith only [he,h,cz,hU,q0])
    have qp : 0 < q := by linarith only [az,cz,hR]
    have rp : 0 < r := by linarith only [hs,hV]
    linarith only [hq.resolve_left (ne_of_gt qp),hr.resolve_left (ne_of_gt rp),hs,h,cz]
  · have cf := hc.resolve_right (by intro he; linarith only [he,h,hQ])
    have az := ha.resolve_right (by intro he; linarith only [he,cf,hP])
    have qp : 0 < q := by linarith only [az,cf,hT,h]
    have rp : 0 < r := by linarith only [hs,hV]
    linarith only [hq.resolve_left (ne_of_gt qp),hr.resolve_left (ne_of_gt rp),hs,h,cf]

theorem small_excluded (h : Below p) (i : Bool) : load p (side i UH) ≠ 137 := by
  intro hh
  have hl (j : Place) : incidence (load p) (small i j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have ha : load p (side i VA) + load p (side i PA) = demand (privateSink i a) :=
    neg_injective (sink_load p (privateSink i a))
  have hc : load p (side i PC) + load p (side i QC) = demand (privateSink i c) :=
    neg_injective (sink_load p (privateSink i c))
  have hd : load p (side i TD) + load p (side i QD) = demand (privateSink i d) :=
    neg_injective (sink_load p (privateSink i d))
  apply small_arithmetic
    ((choice p (privateSink i a) ha).imp And.left And.left)
    ((choice p (privateSink i c) hc).imp And.left And.left)
    ((choice p (privateSink i d) hd).imp And.left And.left)
    (quantum p (side i RJ)) (quantum p (side i sJ))
  all_goals
    have he := And.intro (hl J) (And.intro (hl V) (And.intro (hl U)
      (And.intro (hl T) (And.intro (hl R) (And.intro (hl P) (hl Q))))))
    simp only [incidence] at he
    simp only [demand] at ha hc hd
    have hw := (And.intro (abs_lt.mp (h (side i sV))).2
      (And.intro (abs_lt.mp (h (side i VU))).2
      (And.intro (abs_lt.mp (h (side i UT))).1
      (And.intro (abs_lt.mp (h (side i TR))).1
      (And.intro (abs_lt.mp (h (side i RP))).2
      (abs_lt.mp (h (side i JQ))).2)))))
    simp only [side,x] at hw
    linarith only [he,hw,hh,ha,hc,hd]

def Comb (z : ℝ) : Prop :=
  ∃ i j k l : ℕ, z = 83 * (i : ℝ) + 92 * (j : ℝ) + 111 * (k : ℝ) + 137 * (l : ℝ)

theorem combination (u : Arc) : Comb (load p u) := by
  unfold load routingLoad
  apply Finset.sum_induction _ Comb
  · rintro x y ⟨i,j,k,l,rfl⟩ ⟨i',j',k',l',rfl⟩
    refine ⟨i+i',j+j',k+k',l+l',?_⟩
    push_cast
    ring
  · exact ⟨0,0,0,0,by norm_num⟩
  intro m _
  rcases (p m).flow_eq_zero_or_one u with hm|hm
  · exact ⟨0,0,0,0,by norm_num [hm]⟩
  rw [hm,Int.cast_one,mul_one]
  have key : ∀ z : ℝ, z = 83 ∨ z = 92 ∨ z = 111 ∨ z = 137 → Comb z := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨1,0,0,0,by norm_num⟩
    · exact ⟨0,1,0,0,by norm_num⟩
    · exact ⟨0,0,1,0,by norm_num⟩
    · exact ⟨0,0,0,1,by norm_num⟩
  apply key
  rcases m with ⟨_,j⟩|j|_ <;> (try cases j) <;> simp [demand]

theorem gap {q w : ℝ} (hq : Comb q) (hw : Comb w)
    (hs : q + w = 274) (hp : 0 < q) (hu : q < 137) : False := by
  obtain ⟨i,j,k,l,rfl⟩ := hq
  obtain ⟨a,b,c,d,rfl⟩ := hw
  have eq : 83 * (i+a) + 92 * (j+b) + 111 * (k+c) + 137 * (l+d) = 274 := by
    exact_mod_cast (show 83 * ((i:ℝ)+a) + 92 * ((j:ℝ)+b) + 111 * ((k:ℝ)+c) +
      137 * ((l:ℝ)+d) = 274 by linarith only [hs])
  have hl : 0 < 83*i+92*j+111*k+137*l := by exact_mod_cast hp
  have hh : 83*i+92*j+111*k+137*l < 137 := by exact_mod_cast hu
  have key : ∀ x y z t : ℕ, 83*x+92*y+111*z+137*t = 274 → x+y+z = 0 := by
    intro x y z t he
    have le : 83*x+92*y+111*z+137*t ≤ 274 := he.le
    have ge : 274 ≤ 83*x+92*y+111*z+137*t := he.ge
    clear he
    by_cases hn : x+y+z+t ≤ 2
    · omega
    have hz : z+t = 0 := by omega
    by_cases hy : y ≤ 2 <;> omega
  have zero := key _ _ _ _ eq
  clear eq
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  have hk : k = 0 := by omega
  rw [hi,hj,hk] at hl hh
  omega

theorem second_choice (j : Letter) :
    load p (leaf j false) = demand (big j) ∨ load p (leaf j false) = 0 := by
  have hs : load p (leaf j true) + load p (leaf j false) = demand (big j) :=
    neg_injective (sink_load p (big j))
  exact ((choice p (big j) hs).imp And.right And.right).symm

theorem first (j : Letter) :
    load p (leaf j true) = demand (big j) - load p (leaf j false) := by
  have hs : load p (leaf j true) + load p (leaf j false) = demand (big j) :=
    neg_injective (sink_load p (big j))
  linarith

theorem big_arithmetic {a b c d e q w : ℝ}
    (ha : a = 111 ∨ a = 0) (hb : b = 137 ∨ b = 0)
    (hc : c = 137 ∨ c = 0) (hd : d = 137 ∨ d = 0)
    (he : e = 83 ∨ e = 0) (hq : q = 0 ∨ 83 ≤ q)
    (hq' : Comb q) (hw : Comb w) (hs : q + w = a+b+c+e)
    (hab : 0 < a+b) (hr : a+b < 190)
    (hcde : 83+q < c+d+e) (hdi : q < d+e) (hde : d+e < 220)
    (hdb : a+b+c+d+e-q < 411)
    (hbi : w < 357) (hbe : 111 < a+b+c+e)
    (hea : 0 < a+c+e) (hac : a+c < 248) : False := by
  rcases hq with h|h
  · apply Reduce.impossible ha hb hc hd he
    all_goals linarith only [h,hs,hab,hr,hcde,hdi,hde,hdb,hbi,hbe,hea,hac]
  have df := hd.resolve_right (by
    intro hz; rcases he with he'|he' <;> linarith only [hz,he',hdi,h])
  have ez := he.resolve_left (by intro hf; linarith only [df,hf,hde])
  have cf := hc.resolve_right (by intro hz; linarith only [df,ez,hcde,hz,h])
  have az := ha.resolve_left (by intro hf; linarith only [hf,cf,hac])
  have bf := hb.resolve_right (by intro hz; linarith only [az,hz,hab])
  exact gap hq' hw (by linarith only [hs,az,bf,cf,ez])
    (by linarith only [h]) (by linarith only [df,ez,hdi])

set_option maxHeartbeats 1000000 in
theorem big_excluded (h : Below p) : load p (exit true) ≠ 137 := by
  intro hh
  have hl (j : Fork) : incidence (load p) (fork j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have hi (u : Fork) : branchLoad u - 138 < load p (trunk u) ∧
      load p (trunk u) < branchLoad u + 138 := by
    have he := abs_lt.mp (h (trunk u))
    change -138 < load p _ - branchLoad u ∧ load p _ - branchLoad u < 138 at he
    constructor <;> linarith
  have he := (And.intro (hl ab)
    (And.intro (hl rest)
    (And.intro (hl cde)
    (And.intro (hl deIn)
    (And.intro (hl de)
    (And.intro (hl dbeac)
    (And.intro (hl beacIn)
    (And.intro (hl beac)
    (And.intro (hl eac)
    (hl ac))))))))))
  have hw := (And.intro (hi ab).2
    (And.intro (hi rest).2
    (And.intro (hi cde).2
    (And.intro (hi deIn).2
    (And.intro (hi de).1
    (And.intro (hi dbeac).2
    (And.intro (hi beacIn).2
    (And.intro (hi beac).1
    (And.intro (hi eac).1
    (hi ac).2)))))))))
  simp only [incidence,first,demand,hh] at he
  simp only [branchLoad] at hw
  apply big_arithmetic (second_choice p A) (second_choice p B)
    (second_choice p C) (second_choice p D) (second_choice p E)
    (quantum p (exit false)) (combination p (exit false)) (combination p (trunk beacIn))
  all_goals linarith only [he,hw]

theorem bound : ∃ a, 138 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  have hs := sink_load p center
  simp only [incidence,Fintype.sum_bool,demand] at hs
  have ha := small_excluded p h true
  have hb := small_excluded p h false
  have hc := big_excluded p h
  rcases quantum p (side true UH) with hf|hf <;>
    rcases quantum p (side false UH) with hg|hg <;>
    rcases quantum p (exit true) with hi|hi
  all_goals first | linarith | apply ha; linarith | apply hb; linarith | apply hc; linarith

end Msverify.Twelve
