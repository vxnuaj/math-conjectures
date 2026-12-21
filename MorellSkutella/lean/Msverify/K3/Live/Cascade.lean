/- Repeating a local obstruction rules out selection of a directly rounded
total at every ratio of two unequal positive demands. See Cascade.md. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Direct.Cascade

open Q2.JointFractional ExternalInputs

abbrev V (n : ℕ) := Fin (n+1) ⊕ ((Fin n × Fin 4) ⊕ Fin 3)
abbrev A (n : ℕ) := (Fin n × Fin 9) ⊕ Fin 4

variable {n : ℕ}

def g (i : Fin (n+1)) : V n := .inl i
def t (n : ℕ) (j : Fin 3) : V n := .inr (.inr j)
def loc (i : Fin n) (j : Fin 4) : V n := .inr (.inl (i,j))

def tail (n : ℕ) : A n → V n
  | .inl (i,j) => ![g i.castSucc,loc i 0,loc i 0,loc i 1,loc i 1,loc i 2,
    loc i 2,loc i 3,g 0] j
  | .inr j => ![g (Fin.last n),g (Fin.last n),g 0,g 0] j

def head (n : ℕ) : A n → V n
  | .inl (i,j) => ![loc i 0,loc i 1,loc i 3,loc i 2,g i.succ,loc i 3,
    t n 2,g i.succ,g i.succ] j
  | .inr j => ![t n 0,t n 1,t n 0,t n 1] j

def rank (n : ℕ) : V n → ℕ
  | .inl i => 5*i.val
  | .inr (.inl (i,j)) => 5*i.val+1+j.val
  | .inr (.inr _) => 5*n+1

theorem ranked (n : ℕ) : IsRankedDAG (tail n) (head n) := by
  refine ⟨rank n,?_⟩
  rintro (⟨i,j⟩|a)
  · fin_cases j <;> simp +decide [tail,head,g,t,loc,rank] <;> omega
  · fin_cases a <;> simp [tail,head,g,t,rank]

variable {M : Type*} [AddCommGroup M]

def atV (u : V n) (x : M) (v : V n) := if u = v then x else 0

def join (f : Fin n → Fin 9 → M) (e : Fin 4 → M) : A n → M
  | .inl (i,j) => f i j
  | .inr j => e j

/-- Expand the divergence without assuming that the endpoints of different arcs differ. -/
theorem dv (f : Fin n → Fin 9 → M) (e : Fin 4 → M) (v : V n) :
    div (tail n) (head n) (join f e) v =
    (∑ i, (atV (g i.castSucc) (f i 0) v - atV (g i.succ) (f i 4 + f i 7 + f i 8) v +
      atV (g 0) (f i 8) v - atV (t n 2) (f i 6) v +
      atV (loc i 0) (f i 1 + f i 2 - f i 0) v +
      atV (loc i 1) (f i 3 + f i 4 - f i 1) v +
      atV (loc i 2) (f i 5 + f i 6 - f i 3) v +
      atV (loc i 3) (f i 7 - (f i 2 + f i 5)) v)) +
    (atV (g (Fin.last n)) (e 0+e 1) v - atV (t n 0) (e 0) v - atV (t n 1) (e 1) v +
     atV (g 0) (e 2+e 3) v - atV (t n 0) (e 2) v - atV (t n 1) (e 3) v) := by
  have dist_sub (P : Prop) [Decidable P] (a b : M) : (if P then a-b else 0) =
      (if P then a else 0) - (if P then b else 0) := by split <;> simp
  unfold div
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_succ,tail,head,join,atV,ite_add_zero,dist_sub]
    abel!
  · simp [Fin.sum_univ_succ,tail,head,join,atV,ite_add_zero]
    abel!

theorem local_div (f : Fin n → Fin 9 → M) (e : Fin 4 → M) (i : Fin n) :
    div (tail n) (head n) (join f e) (loc i 0) = f i 1 + f i 2 - f i 0 ∧
    div (tail n) (head n) (join f e) (loc i 1) = f i 3 + f i 4 - f i 1 ∧
    div (tail n) (head n) (join f e) (loc i 2) = f i 5 + f i 6 - f i 3 ∧
    div (tail n) (head n) (join f e) (loc i 3) = f i 7 - (f i 2 + f i 5) := by
  simp +decide [dv,atV,t,g,loc]

theorem sink_div (f : Fin n → Fin 9 → M) (e : Fin 4 → M) :
    div (tail n) (head n) (join f e) (t n 2) = -(∑ i, f i 6) := by
  simp +decide [dv,atV,t,g,loc]

theorem telescope (D : M) (v : V n) :
    (∑ i : Fin n, (atV (g i.castSucc) D v - atV (g i.succ) D v)) =
      atV (g 0) D v - atV (g (Fin.last n)) D v := by
  let b := fun i : Fin (n+1) => atV (g i) D v
  have h := (Fin.sum_univ_castSucc b).symm.trans (Fin.sum_univ_succ b)
  rw [Finset.sum_sub_distrib]
  exact (sub_eq_sub_iff_add_eq_add).mpr h

/-- If each stage has the same loads, the internal gate contributions cancel. -/
theorem uniform (f : Fin 9 → M) (e : Fin 4 → M)
    (h0 : f 0 = e 0+e 1) (h1 : f 1 + f 2 = f 0) (h2 : f 3 + f 4 = f 1)
    (h3 : f 5 + f 6 = f 3) (h4 : f 7 = f 2 + f 5) (h5 : f 4 + f 7 + f 8 = f 0)
    (h6 : f 8 = f 6) (v : V n) :
    div (tail n) (head n) (join (fun _ => f) e) v =
    atV (g 0) (e 0+e 1) v - atV (t n 0) (e 0) v - atV (t n 1) (e 1) v +
    (atV (g 0) (e 2+e 3) v - atV (t n 0) (e 2) v - atV (t n 1) (e 3) v) +
    n • (atV (g 0) (f 6) v - atV (t n 2) (f 6) v) := by
  have hz (u : V n) : atV u (0 : M) v = 0 := by simp [atV]
  rw [dv]
  simp only [h5]
  simp only [h1,h2,h3,h4,h6,h0,sub_self,hz,add_zero]
  simp_rw [add_sub_assoc]
  rw [Finset.sum_add_distrib,telescope,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  abel

structure Params (n : ℕ) where
  D : ℝ
  B : ℝ
  δ : ℝ
  ε : ℝ
  hn : 0 < n
  hb : 0 < B
  hd : 0 < δ
  he : 0 < ε
  total : n*δ = B
  gap : B + δ + 4*ε < D

noncomputable section
variable (p : Params n)

def K : K3Instance (tail n) (head n) where
  source := g 0
  terminal := t n
  demand i := if i = 2 then p.B else p.D
  dag := ranked n
  terminal_ne_source i := by simp [t,g]
  demand_pos i := by split <;> linarith [p.hd,p.hb,p.he,p.gap]
  demand_order₁₂ := le_rfl
  demand_order₂₃ := by
    change p.B ≤ p.D
    linarith [p.hd,p.he,p.gap]

def block : Fin 9 → ℝ := ![2*p.D-2*p.ε,2*p.D-p.δ-4*p.ε,p.δ+2*p.ε,p.D-p.ε,
  p.D-p.δ-3*p.ε,p.D-p.δ-p.ε,p.δ,p.D+p.ε,p.δ]

def ends : Fin 4 → ℝ := ![p.D-p.ε,p.D-p.ε,p.ε,p.ε]

def x : A n → ℝ := join (fun _ => block p) (ends p)

theorem rows (a : A n) :
    (0 < x p a ∧ x p a < p.D) ∨ (p.D < x p a ∧ x p a < 2*p.D) := by
  have h := p.hd
  have g' := p.gap
  have e := p.he
  have b := p.hb
  rcases a with ⟨i,j⟩|k
  · fin_cases j <;> simp [x,join,block] <;>
      first | left; constructor <;> linarith | right; constructor <;> linarith
  · fin_cases k <;> simp [x,join,ends] <;>
      left <;> constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem valid : FractionalMultiflow (tail n) (head n) (K p).source (K p).terminal
    (K p).demand (x p) := by
  refine ⟨fun a => ?_,fun v => ?_⟩
  · rcases rows p a with h|h <;> linarith [p.hd,p.hb,p.he,p.gap]
  have H := uniform (block p) (ends p) (by simp [block,ends]; ring) (by simp [block]; ring)
    (by simp [block]; ring) (by simp [block]; ring) (by simp [block]; ring)
    (by simp [block]; ring) rfl v
  unfold x
  rw [H,multiflowBalance,Fin.sum_univ_three,nsmul_eq_mul]
  rcases v with j | (a | j)
  · simp +decide [atV,K,realEndpointBalance,ends,block,g,t,eq_comm]
    split_ifs <;> linarith [p.total]
  · simp [atV,K,realEndpointBalance,g,t]
  · fin_cases j <;> simp +decide [atV,K,realEndpointBalance,ends,block,t,g] <;> linarith [p.total]

def edge (i : Fin n) (j : Fin 9) : A n := .inl (i,j)

theorem conservation {N : A n → ℤ} (i : Fin n)
    (h : ∀ j, div (tail n) (head n) N (loc i j) = 0) :
    N (edge i 1) + N (edge i 2) = N (edge i 0) ∧
    N (edge i 3) + N (edge i 4) = N (edge i 1) ∧
    N (edge i 5) + N (edge i 6) = N (edge i 3) ∧
    N (edge i 7) = N (edge i 2) + N (edge i 5) := by
  have H := local_div (fun i j => N (edge i j)) (fun k => N (.inr k)) i
  have he : join (fun i j => N (edge i j)) (fun k => N (.inr k)) = N := by
    funext a
    cases a <;> rfl
  simp only [he,h,eq_comm (a := (0:ℤ)), sub_eq_zero] at H
  exact H

/-- Every path to the third terminal uses both WU and the exit in some stage. -/
theorem third (P : DirectedPath (tail n) (head n) (g 0) (t n 2)) :
    ∃ i, P.flow (edge i 1) = 1 ∧ P.flow (edge i 6) = 1 := by
  have H := sink_div (fun i j => P.flow (edge i j)) (fun k => P.flow (.inr k))
  have he : join (fun i j => P.flow (edge i j)) (fun k => P.flow (.inr k)) = P.flow := by
    funext a
    cases a <;> rfl
  rw [he,P.div_flow,endpointBalance,if_neg (by simp [g,t]),if_pos rfl] at H
  obtain ⟨i,hi⟩ : ∃ i, P.flow (edge i 6) ≠ 0 := by
    by_contra! hc
    simp [hc] at H
  have h := conservation (N := P.flow) i (fun j => by
    rw [P.div_flow]
    simp [endpointBalance,g,t,loc])
  have h4 := P.flow_nonneg (edge i 4)
  have h5 := P.flow_nonneg (edge i 5)
  have hy := P.flow_eq_zero_or_one (edge i 6)
  have hz := P.flow_eq_zero_or_one (edge i 1)
  exact ⟨i,by omega,by omega⟩

theorem heavy (i : Fin n) :
    p.D + p.B < x p (edge i 1) ∧ x p (edge i 1) < 2*p.D := by
  change p.D + p.B < 2*p.D-p.δ-4*p.ε ∧ 2*p.D-p.δ-4*p.ε < 2*p.D
  constructor <;> linarith [p.gap,p.he,p.hd]

theorem impossible {X : K3FractionalFlow (tail n) (head n) (K p)} (hx : X.aggregate = x p) :
    ¬ ∃ N, Rounded X N ∧
      STCutCondition (tail n) (head n) (K p).source ((K p).terminal 2) 1 (available X N) := by
  rintro ⟨N,h,hc⟩
  obtain ⟨q,hq,hg⟩ := h.cut_iff.mpr hc
  obtain ⟨i,hi,he⟩ := third (q 2)
  have hN := conservation (N := N) i (fun j => by
    rw [h.divs]
    simp [K,g,t,loc,allBalance,endpointBalance])
  have h6 : 1 ≤ N (edge i 6) := by
    rw [← hq,pathLoad]
    erw [he]
    linarith [(q 0).flow_nonneg (edge i 6),(q 1).flow_nonneg (edge i 6)]
  have h0 : N (edge i 0) ≤ 2 := by
    apply (h.thresholds _).2.1
    rw [hx]
    change 2*p.D-2*p.ε ≤ 2*p.D
    linarith [p.he]
  have h3 : N (edge i 3) ≤ 1 := by
    apply (h.thresholds _).1
    rw [hx]
    change p.D-p.ε ≤ p.D
    linarith [p.he]
  have lower (j : Fin 9) (hj : p.D < x p (edge i j)) : 1 ≤ N (edge i j) := by
    have hL := h.large (edge i j)
    rw [hx] at hL
    change _ < p.D + (N (edge i j) : ℝ)*p.D at hL
    by_contra! hlt
    have hle : (N (edge i j) : ℝ) ≤ 0 := by exact_mod_cast (show N (edge i j) ≤ 0 by omega)
    have hD : 0 < p.D := (K p).d2_pos
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hD.le]
  have h7 := lower 7 (show p.D < p.D+p.ε by linarith [p.he])
  have h1 : 1 ≤ N (edge i 1) := by
    rw [← hq,pathLoad]
    erw [hi]
    linarith [(q 0).flow_nonneg (edge i 1),(q 1).flow_nonneg (edge i 1)]
  have hF : Forbidden X N (edge i 1) := ⟨by omega,by rw [hx]; exact (heavy p i).1⟩
  exact one_ne_zero (hi.symm.trans ((h.good_iff q hq).mp hg _ hF))

def blue0 : Fin 9 → ℤ := ![1,0,1,0,0,0,0,1,0]
def blue1 : Fin 9 → ℤ := ![1,1,0,0,1,0,0,0,0]
def out0 : Fin 4 → ℤ := ![1,0,0,0]
def out1 : Fin 4 → ℤ := ![0,1,0,0]
def small : Fin 9 → ℤ := ![1,1,0,1,0,0,1,0,0]
def red (k : Fin n) : A n → ℤ := join (fun i => if i = k then small else 0) 0

theorem big_paths (n : ℕ) :
    (∃ Q : DirectedPath (tail n) (head n) (g 0) (t n 0),
       ∀ a, join (fun _ => blue0) out0 a = Q.flow a) ∧
    (∃ R : DirectedPath (tail n) (head n) (g 0) (t n 1),
       ∀ a, join (fun _ => blue1) out1 a = R.flow a) := by
  constructor
  · apply exists_directedPath_eq_integerUnitFlow _ _ (by simp [t,g]) (ranked n)
    · rintro (⟨i,j⟩|a)
      · exact (show ∀ j, 0 ≤ blue0 j by decide) j
      · exact (show ∀ j, 0 ≤ out0 j by decide) a
    · intro v
      rw [uniform blue0 out0 rfl rfl rfl rfl rfl rfl rfl]
      simp [blue0,out0,atV,endpointBalance,eq_comm]
  · apply exists_directedPath_eq_integerUnitFlow _ _ (by simp [t,g]) (ranked n)
    · rintro (⟨i,j⟩|a)
      · exact (show ∀ j, 0 ≤ blue1 j by decide) j
      · exact (show ∀ j, 0 ≤ out1 j by decide) a
    · intro v
      rw [uniform blue1 out1 rfl rfl rfl rfl rfl rfl rfl]
      simp [blue1,out1,atV,endpointBalance,eq_comm]

theorem small_path (k : Fin n) (hk : k.val = 0) :
    ∃ P : DirectedPath (tail n) (head n) (g 0) (t n 2), ∀ a, red k a = P.flow a := by
  apply exists_directedPath_eq_integerUnitFlow _ _ (by simp [t,g]) (ranked n)
  · rintro (⟨i,j⟩|a)
    · by_cases h : i = k
      · subst i
        simpa [red,join] using (show ∀ j, 0 ≤ small j by decide) j
      · simp [red,join,h]
    · simp [red,join]
  · intro v
    have he : k.castSucc = 0 := Fin.ext hk
    rw [red,dv,Finset.sum_eq_single k]
    · simp [small,atV,endpointBalance,he,eq_comm]
    · intro i _ hi
      simp [hi,atV]
    · simp

set_option maxHeartbeats 600000 in
theorem strict (k : Fin n) (a : A n) :
    |p.D*(join (M := ℤ) (n := n) (fun _ => blue0) out0 a : ℝ) +
     p.D*(join (M := ℤ) (n := n) (fun _ => blue1) out1 a : ℝ) +
     p.B*(red k a : ℝ) - x p a| < p.D := by
  have hd := p.hd
  have he := p.he
  have hb := p.hb
  have hg := p.gap
  rw [abs_lt]
  rcases a with ⟨i,j⟩|a
  · by_cases h : i = k <;> fin_cases j <;>
      simp [x,red,block,join,h,small,blue0,blue1] <;>
      (try constructor) <;> linarith
  · fin_cases a <;> simp [x,red,ends,join,out0,out1] <;>
      (try constructor) <;> linarith

theorem success {X : K3FractionalFlow (tail n) (head n) (K p)} (hx : X.aggregate = x p) :
    ∃ q : Routing (tail n) (head n) (K p).source (K p).terminal, FinalGood (tail n) (head n) X q ∧
    ∀ a, |routingLoad (tail n) (head n) (K p).demand q a - X.aggregate a| < p.D := by
  let k : Fin n := ⟨0,p.hn⟩
  obtain ⟨⟨Q,hQ⟩,⟨R,hR⟩⟩ := big_paths n
  obtain ⟨P,hP⟩ := small_path k rfl
  let q := triple (t := t n) Q R P
  have H (a) : |routingLoad (tail n) (head n) (K p).demand q a - X.aggregate a| < p.D := by
    rw [routingLoad,Fin.sum_univ_three,hx]
    change |p.D*(Q.flow a : ℝ) + p.D*(R.flow a : ℝ) + p.B*(P.flow a : ℝ) - x p a| < p.D
    rw [← hQ,← hR,← hP]
    exact strict p k a
  exact ⟨q,fun a => (H a).le,H⟩

theorem choose_params (D B : ℝ) (hb : 0 < B) (hd : B < D) :
    ∃ (n : ℕ) (p : Params n), p.D = D ∧ p.B = B := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/(D-B))
  have gap := sub_pos.mpr hd
  have h : 0 < (n : ℝ) := lt_trans (div_pos hb gap) hn
  have hδ := div_pos hb h
  have hg : B / (n : ℝ) < D - B := by
    rw [div_lt_iff₀ h,mul_comm]
    exact (div_lt_iff₀ gap).mp hn
  exact ⟨n,⟨D,B,B/n,(D-B-B/n)/5,by exact_mod_cast h,hb,hδ,by linarith,
    mul_div_cancel₀ _ h.ne',by linarith⟩,rfl,rfl⟩

/-- All ratios, with both a rounded count and a strictly good routing,
but no rounded count supporting a good routing. -/
theorem family (D B : ℝ) (hb : 0 < B) (hd : B < D) :
    ∃ (n : ℕ) (I : K3Instance (tail n) (head n)) (X : K3FractionalFlow (tail n) (head n) I),
      Function.Injective I.terminal ∧ I.d1 = D ∧ I.d2 = D ∧ I.d3 = B ∧
      (I.OpenRegime ↔ 0 < D - (⌊D / B⌋ : ℝ)*B) ∧
      (∀ a, (0 < X.aggregate a ∧ X.aggregate a < D) ∨
        (D < X.aggregate a ∧ X.aggregate a < 2*D)) ∧
      (∃ a, D+B < X.aggregate a ∧ X.aggregate a < 2*D) ∧
      (∃ N, Rounded X N) ∧
      (¬ ∃ N, Rounded X N ∧
        STCutCondition (tail n) (head n) I.source (I.terminal 2) 1 (available X N)) ∧
      ∃ q : Routing (tail n) (head n) I.source I.terminal, FinalGood (tail n) (head n) X q ∧
        ∀ a, |routingLoad (tail n) (head n) I.demand q a - X.aggregate a| < D := by
  obtain ⟨n,p,hD,hB⟩ := choose_params D B hb hd
  subst D B
  obtain ⟨X,hx⟩ := ((K p).fractional_iff_exists_aggregate _ _ (x p)).mp (valid p)
  refine ⟨n,K p,X,?_,rfl,rfl,rfl,Iff.rfl,?_,?_,exists_rounded X,impossible p hx,success p hx⟩
  · intro i j h
    change t n i = t n j at h
    simpa [t] using h
  · rw [hx]; exact rows p
  · rw [hx]; exact ⟨edge ⟨0,p.hn⟩ 1,heavy p _⟩

end
end Msverify.K3.Direct.Cascade
