/- Lower bound on the eleven-destination graph. -/
import Msverify.Counterexample.ElevenGraph

namespace Msverify.Eleven

open Twelve (Place Step House)
open Node Twelve.Place Twelve.Step Twelve.House Joint Link Letter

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
  apply Twelve.small_arithmetic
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
  ∃ i j k l : ℕ, z = 84 * (i : ℝ) + 92 * (j : ℝ) + 110 * (k : ℝ) + 137 * (l : ℝ)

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
  have key : ∀ z : ℝ, z = 84 ∨ z = 92 ∨ z = 110 ∨ z = 137 → Comb z := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨1,0,0,0,by norm_num⟩
    · exact ⟨0,1,0,0,by norm_num⟩
    · exact ⟨0,0,1,0,by norm_num⟩
    · exact ⟨0,0,0,1,by norm_num⟩
  apply key
  rcases m with ⟨_,j⟩|j|_ <;> (try cases j) <;> simp [demand]

/-- Decomposing certain totals as sums drawn from the four available sizes. -/
def mix (a b c d : ℕ) := 84*a+92*b+110*c+137*d

theorem pieces {x y : ℝ} {n : ℕ} (hx : Comb x) (hy : Comb y)
    (he : x + y = (n : ℝ)) (hn : n ≤ 384) :
    ∃ (i j k l : Fin 5) (a b c d : ℕ), mix i j k l = n ∧
      a ≤ i.val ∧ b ≤ j.val ∧ c ≤ k.val ∧ d ≤ l.val ∧ x = (mix a b c d : ℝ) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  obtain ⟨a',b',c',d',rfl⟩ := hy
  have ht : mix (a+a') (b+b') (c+c') (d+d') = n := by
    unfold mix
    exact_mod_cast (show 84*((a:ℝ)+a') + 92*((b:ℝ)+b') + 110*((c:ℝ)+c') +
      137*((d:ℝ)+d') = n by linarith only [he])
  have hl := ht.le.trans hn
  unfold mix at hl
  refine ⟨⟨a+a',by omega⟩,⟨b+b',by omega⟩,⟨c+c',by omega⟩,⟨d+d',by omega⟩,
    a,b,c,d,ht,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
    Nat.le_add_right ..,?_⟩
  simp [mix]

theorem wide {x y : ℝ} (hx : Comb x) (hy : Comb y)
    (he : x+y=137 ∨ x+y=247 ∨ x+y=274 ∨ x+y=384) : x = 0 ∨ 110 ≤ x := by
  have key : ∀ i j k l : Fin 5, mix i j k l = 137 ∨ mix i j k l = 247 ∨
      mix i j k l = 274 ∨ mix i j k l = 384 → i.val = 0 ∧ j.val = 0 := by decide +kernel
  obtain ⟨n,hn,he'⟩ : ∃ n : ℕ, (n=137 ∨ n=247 ∨ n=274 ∨ n=384) ∧ x+y=(n:ℝ) := by
    rcases he with h|h|h|h
    · exact ⟨137,by decide,by simpa using h⟩
    · exact ⟨247,by decide,by simpa using h⟩
    · exact ⟨274,by decide,by simpa using h⟩
    · exact ⟨384,by decide,by simpa using h⟩
  obtain ⟨i,j,k,l,a,b,c,d,ht,ha,hb,_,_,rfl⟩ := pieces hx hy he' (by omega)
  have h := key i j k l (ht.symm ▸ hn)
  exact_mod_cast (show mix a b c d = 0 ∨ 110 ≤ mix a b c d by
    unfold mix
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> omega)

theorem twice {x y : ℝ} (hx : Comb x) (hy : Comb y)
    (he : x+y=274) : x = 0 ∨ x = 137 ∨ x = 274 := by
  have key : ∀ i j k l : Fin 5, mix i j k l = 274 →
      i.val = 0 ∧ j.val = 0 ∧ k.val = 0 ∧ l.val = 2 := by decide +kernel
  obtain ⟨i,j,k,l,a,b,c,d,ht,ha,hb,hc,hd,rfl⟩ :=
    pieces (n:=274) hx hy (by simpa using he) (by decide)
  have h := key i j k l ht
  exact_mod_cast (show mix a b c d = 0 ∨ mix a b c d = 137 ∨ mix a b c d = 274 by
    unfold mix; omega)

theorem mixed {x y : ℝ} (hx : Comb x) (hy : Comb y)
    (he : x+y=221) : x = 0 ∨ x = 84 ∨ x = 137 ∨ x = 221 := by
  have key : ∀ i j k l : Fin 5, mix i j k l = 221 →
      i.val = 1 ∧ j.val = 0 ∧ k.val = 0 ∧ l.val = 1 := by decide +kernel
  obtain ⟨i,j,k,l,a,b,c,d,ht,ha,hb,hc,hd,rfl⟩ :=
    pieces (n:=221) hx hy (by simpa using he) (by decide)
  have h := key i j k l ht
  exact_mod_cast (show mix a b c d = 0 ∨ mix a b c d = 84 ∨
    mix a b c d = 137 ∨ mix a b c d = 221 by
    unfold mix
    by_cases h1 : a = 0 <;> by_cases h2 : d = 0 <;> omega)

theorem binary {u v : Arc} {s : ℝ} (hs : load p u + load p v = s)
    (hn : s ≤ 137) : load p u = 0 ∨ load p u = s := by
  rcases quantum p u with h|h
  · exact Or.inl h
  rcases quantum p v with h'|h'
  · exact Or.inr (by linarith only [hs,h'])
  linarith only [h,h',hs,hn]

set_option maxHeartbeats 2000000 in
theorem large_excluded (h : Below p) : load p (link e0) ≠ 137 := by
  let y (i) := load p (link i)
  intro h0
  change y e0 = 137 at h0
  have qa (i) : 0 ≤ y i := by
    rcases quantum p (link i) with he|he <;> dsimp [y] <;> linarith only [he]
  have hc (i) : Comb (y i) := combination p _
  have hj (j) : incidence (load p) (joint j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have hA : y e1 = 137 := neg_injective (sink_load p (big A))
  have hB : y e2 = 137 := neg_injective (sink_load p (big B))
  have hC : y e3 = 110 := neg_injective (sink_load p (big C))
  have hD : y e20 = 84 := neg_injective (sink_load p (big D))
  have hm6 : y e0 + y e11 = y e12 := sub_eq_zero.mp (hj m6)
  have hm4 : y e1 + y e5 = y e6 := sub_eq_zero.mp (hj m4)
  have ha5 : y e2 = y e7 + y e8 := sub_eq_zero.mp (hj a5)
  have ha4 : y e3 = y e4 + y e5 := sub_eq_zero.mp (hj a4)
  have hm7 : y e4 + y e14 = y e15 := sub_eq_zero.mp (hj m7)
  have hm5 : y e6 + y e8 = y e9 := sub_eq_zero.mp (hj m5)
  have hm8 : y e7 + y e17 = y e18 := sub_eq_zero.mp (hj m8)
  have ha6 : y e9 = y e10 + y e11 := sub_eq_zero.mp (hj a6)
  have hm9 : y e10 + y e16 = y e19 := sub_eq_zero.mp (hj m9)
  have ha7 : y e12 = y e13 + y e14 := sub_eq_zero.mp (hj a7)
  have hm12 : y e13 + y e25 = y e26 := sub_eq_zero.mp (hj m12)
  have ha8 : y e15 = y e16 + y e17 := sub_eq_zero.mp (hj a8)
  have hm11 : y e18 + y e22 = y e23 := sub_eq_zero.mp (hj m11)
  have ha12 : y e19 = y e24 + y e25 := sub_eq_zero.mp (hj a12)
  have ha11 : y e20 = y e21 + y e22 := sub_eq_zero.mp (hj a11)
  have hm15 : y e21 + y e34 = y e35 := sub_eq_zero.mp (hj m15)
  have hm13 : y e23 + y e28 = y e29 := sub_eq_zero.mp (hj m13)
  have ha14 : y e24 = y e30 + y e31 := sub_eq_zero.mp (hj a14)
  have ha13 : y e26 = y e27 + y e28 := sub_eq_zero.mp (hj a13)
  have hm16 : y e27 + y e37 = y e38 := sub_eq_zero.mp (hj m16)
  have hm14 : y e29 + y e31 = y e32 := sub_eq_zero.mp (hj m14)
  have ha15 : y e30 = y e33 + y e34 := sub_eq_zero.mp (hj a15)
  have hm17 : y e32 + y e36 = y e39 := sub_eq_zero.mp (hj m17)
  have hm18 : y e33 + y e39 = y e40 := sub_eq_zero.mp (hj m18)
  have ha16 : y e35 = y e36 + y e37 := sub_eq_zero.mp (hj a16)
  have l9 : -138 < y e9 - 275 := (abs_lt.mp (h (link e9))).1
  have l15 : -138 < y e15 - 138 := (abs_lt.mp (h (link e15))).1
  have l29 : -138 < y e29 - 248 := (abs_lt.mp (h (link e29))).1
  have l35 : -138 < y e35 - 138 := (abs_lt.mp (h (link e35))).1
  have u12 : y e12 - 109 < 138 := (abs_lt.mp (h (link e12))).2
  have u17 : y e17 - 109 < 138 := (abs_lt.mp (h (link e17))).2
  have u18 : y e18 - 136 < 138 := (abs_lt.mp (h (link e18))).2
  have u19 : y e19 - 246 < 138 := (abs_lt.mp (h (link e19))).2
  have u26 : y e26 - 136 < 138 := (abs_lt.mp (h (link e26))).2
  have u30 : y e30 - 136 < 138 := (abs_lt.mp (h (link e30))).2
  have u31 : y e31 - 27 < 138 := (abs_lt.mp (h (link e31))).2
  have u37 : y e37 - 83 < 138 := (abs_lt.mp (h (link e37))).2
  have u38 : y e38 - 136 < 138 := (abs_lt.mp (h (link e38))).2
  have u39 : y e39 - 330 < 138 := (abs_lt.mp (h (link e39))).2
  have u40 : y e40 - 383 < 138 := (abs_lt.mp (h (link e40))).2
  have c5 : y e5 = 0 ∨ y e5 = 110 :=
    binary p (u:=link e5) (v:=link e4) (by change y e5 + y e4 = 110; linarith only [ha4,hC]) (by norm_num)
  have c8 : y e8 = 0 ∨ y e8 = 137 :=
    binary p (u:=link e8) (v:=link e7) (by change y e8 + y e7 = 137; linarith only [ha5,hB]) le_rfl
  have h9 : y e9 = 137 + y e5 + y e8 := by linarith only [hm4,hm5,hA]
  have z11 : y e11 = 0 := by
    refine (wide (hc e11) (hc e10) ?_).resolve_right ?_
    · rcases c5 with f|f <;> rcases c8 with g|g <;>
        first | left; linarith only [ha6,h9,f,g]
              | right; left; linarith only [ha6,h9,f,g]
              | right; right; left; linarith only [ha6,h9,f,g]
              | right; right; right; linarith only [ha6,h9,f,g]
    · intro hn; linarith only [hn,hm6,h0,u12]
  have h12 : y e12 = 137 := by linarith only [z11,h0,hm6]
  have h10 : y e10 = y e9 := by linarith only [z11,ha6]
  have c14 : y e14 = 0 ∨ y e14 = 137 :=
    binary p (u:=link e14) (v:=link e13) (by change y e14 + y e13 = 137; linarith only [ha7,h12]) le_rfl
  have z5 := c5.resolve_right (by
    intro a
    have b := c8.resolve_right (by
      intro he; linarith only [a,he,h9,h10,hm9,u19,qa e16])
    have g := c14.resolve_left (by
      intro he; linarith only [a,he,hm7,l15,ha4,hC])
    have m : y e15 = 137 := by linarith only [a,g,hm7,ha4,hC]
    have n : y e17 = 0 ∨ y e17 = 137 :=
      binary p (u:=link e17) (v:=link e16) (by change y e17 + y e16 = 137; linarith only [m,ha8]) le_rfl
    have z := n.resolve_right (by intro he; linarith only [hm8,u18,he,b,ha5,hB])
    linarith only [z,m,ha8,hm9,h10,h9,a,b,u19])
  have f8 := c8.resolve_left (by intro he; linarith only [h9,he,z5,l9])
  have z7 : y e7 = 0 := by linarith only [f8,ha5,hB]
  have f10 : y e10 = 274 := by linarith only [f8,z5,h9,h10]
  have h15 : y e15 = 110 + y e14 := by linarith only [hm7,z5,ha4,hC]
  have z16 : y e16 = 0 := by
    rcases c14 with he|he
    · have hh : y e16 = 0 ∨ y e16 = 110 :=
        binary p (u:=link e16) (v:=link e17) (by change y e16 + y e17 = 110; linarith only [ha8,h15,he]) (by norm_num)
      exact hh.resolve_right (by intro hz; linarith only [hz,f10,hm9,u19])
    · exact (wide (hc e16) (hc e17)
        (Or.inr (Or.inl (by linarith only [ha8,h15,he])))).resolve_right
          (by intro hz; linarith only [hz,f10,hm9,u19])
  have z14 := c14.resolve_right (by
    intro he; linarith only [ha8,z16,h15,he,u17])
  have f13 : y e13 = 137 := by linarith only [z14,ha7,h12]
  have f18 : y e18 = 110 := by linarith only [hm8,h15,z14,z7,ha8,z16]
  have f19 : y e19 = 274 := by linarith only [hm9,z16,f10]
  have z25 : y e25 = 0 := by
    rcases twice (hc e25) (hc e24) (by linarith only [ha12,f19]) with he|he|he
    · exact he
    all_goals linarith only [f13,he,hm12,u26]
  have f26 : y e26 = 137 := by linarith only [f13,z25,hm12]
  have f30 : y e30 = 137 := by
    rcases twice (hc e30) (hc e31) (by linarith only [ha14,z25,ha12,f19]) with he|he|he
    · linarith only [he,ha14,z25,ha12,f19,u31]
    · exact he
    · linarith only [he,u30]
  have c27 : y e27 = 0 ∨ y e27 = 137 :=
    binary p (u:=link e27) (v:=link e28) (by change y e27 + y e28 = 137; linarith only [ha13,f26]) le_rfl
  have c34 : y e34 = 0 ∨ y e34 = 137 :=
    binary p (u:=link e34) (v:=link e33) (by change y e34 + y e33 = 137; linarith only [ha15,f30]) le_rfl
  have c21 : y e21 = 0 ∨ y e21 = 84 :=
    binary p (u:=link e21) (v:=link e22) (by change y e21 + y e22 = 84; linarith only [ha11,hD]) (by norm_num)
  have tot : y e38 + y e40 = 605 := by
    linarith only [ha11,hD,hm11,f18,hm13,ha13,f26,ha12,f19,z25,ha14,hm14,
      ha15,hm15,ha16,hm16,hm17,hm18]
  have fin : y e34 = 137 ∧ y e38 = 137 := by
    rcases c27 with he|he
    · have g := c34.resolve_left (by
        intro hz; linarith only [tot,he,u40,hm16,hm15,hz,ha16,qa e36,ha11,hD,qa e22])
      refine ⟨g,?_⟩
      rcases c21 with ht|ht
      · have z : y e37 = 0 ∨ y e37 = 137 :=
          binary p (u:=link e37) (v:=link e36) (by change y e37 + y e36 = 137; linarith only [hm15,ha16,g,ht]) le_rfl
        rcases z with hd|hd <;> linarith only [tot,u40,he,hm16,hd]
      rcases mixed (hc e37) (hc e36) (by linarith only [hm15,ha16,g,ht]) with hz|hz|hz|hz
      all_goals linarith only [tot,u40,u37,he,hm16,hz]
    have h21 := c21.resolve_right (by
      intro ht; linarith only [he,ha13,f26,hm13,l29,hm11,f18,hD,ha11,ht])
    have g := c34.resolve_left (by intro hz; linarith only [h21,hz,hm15,l35])
    have z : y e37 = 0 ∨ y e37 = 137 :=
      binary p (u:=link e37) (v:=link e36) (by change y e37 + y e36 = 137; linarith only [hm15,ha16,g,h21]) le_rfl
    refine ⟨g,?_⟩
    rcases z with ht|ht <;> linarith only [ht,he,hm16,u38]
  linarith only [fin,tot,ha15,f30,hm18,u39]

theorem bound : ∃ a, 138 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  have hs := sink_load p center
  simp only [incidence,Fintype.sum_bool,demand] at hs
  have ha := small_excluded p h true
  have hb := small_excluded p h false
  have hc := large_excluded p h
  rcases quantum p (side true UH) with hf|hf <;>
    rcases quantum p (side false UH) with hg|hg <;>
    rcases quantum p (link e0) with hi|hi
  all_goals first | linarith | apply ha; linarith | apply hb; linarith | apply hc; linarith

end Msverify.Eleven
