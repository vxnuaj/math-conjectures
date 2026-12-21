/- Where equality can survive when two equal heavy demands are reduced.
   See TiedContacts.md. -/
import Msverify.K3.Independent.StrictLead
import Msverify.K3.Independent.Amplify
import Msverify.K3.Independent.RankThree

namespace Msverify.K3.Contacts

open Finset C1 Lead Omit

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s z : V} {t : Fin 3 → V} {x : A → ℝ} {D b : ℝ}

/- A positive common reserve size that cannot hide any weak violation
    by a perturbation of at most twice that size. -/
omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem space (x : A → ℝ) (lt : b < D) :
    ∃ w : ℝ, 0 < w ∧ b ≤ D-w ∧ (∀ e, 0 < x e → 2*w ≤ x e) ∧
      (∀ e f, |Amplify.load D b f - x e| ≤ D+2*w → |Amplify.load D b f - x e| ≤ D) := by
  classical
  let f : Option (A ⊕ (A × (Fin 3 → Bool))) → ℝ
    | none => D-b
    | some (.inl a) => if 0 < x a then x a else D-b
    | some (.inr (a,r)) => if D < |Amplify.load D b r - x a|
        then |Amplify.load D b r - x a|-D else D-b
  have pos (j) : 0 < f j := by
    rcases j with _|j
    · exact sub_pos.mpr lt
    rcases j with a|⟨a,r⟩
    · simp only [f]; split <;> first | assumption | exact sub_pos.mpr lt
    simp only [f]; split
    · exact sub_pos.mpr (by assumption)
    exact sub_pos.mpr lt
  obtain ⟨j,_,h⟩ := exists_min_image univ f univ_nonempty
  have lo (k) : 2*(f j/3) < f k := by linarith [h k (mem_univ _),pos j]
  refine ⟨f j/3,by linarith [pos j],?_,fun e he => ?_,fun e r he => ?_⟩
  · have k := lo none
    change 2*(f j/3) < D-b at k
    linarith [pos j]
  · simpa [f,he] using (lo (some (.inl e))).le
  by_contra! bad
  have k := lo (some (.inr (e,r)))
  simp only [f,if_pos bad] at k
  linarith

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem matched {I : Type} [Fintype I] {q : I → DirectedPath u v s z} {δ : ℝ}
    (hδ : 0 < δ) (p : DirectedPath u v s z) (e : A)
    (hit : ∃ j, (q j).flow e = p.flow e) :
    (p.flow e = 1 → δ ≤ portion q δ e) ∧
    (p.flow e = 0 → portion q δ e ≤ Fintype.card I * δ - δ) := by
  classical
  obtain ⟨j,hj⟩ := hit
  constructor
  · intro h
    have le : δ * ((q j).flow e : ℝ) ≤ portion q δ e := by
      apply single_le_sum (s:=univ) _ (mem_univ j)
      exact fun i _ => mul_nonneg hδ.le (by exact_mod_cast (q i).flow_nonneg e)
    simpa [hj,h] using le
  intro h
  calc
    _ ≤ ∑ i : I, (δ - if i=j then δ else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases eq : i = j
      · simp [eq,hj,h]
      rcases (q i).flow_eq_zero_or_one e with he|he <;> simp [he,eq,hδ.le]
    _ = _ := by simp [sum_sub_distrib]

/-- The two heavy indicators must agree and the preferred path must
    have the opposite indicator at each possible tight arc. -/
def Contact (D b x : ℝ) (p h k l : ℤ) : Prop :=
  x = D + b*(l:ℝ) ∧ ((h = 1 ∧ k = 1 ∧ p = 0) ∨ (h = 0 ∧ k = 0 ∧ p = 1))

theorem bits {w δ β m X Y q r : ℝ} {p h k l : ℤ}
    (hw : 0 < w) (hs : 0 < δ) (big : m < β) (mw : m ≤ w)
    (hq : 0 ≤ q ∧ q ≤ m) (hr : 0 ≤ r ∧ r ≤ w)
    (pbit : p = 0 ∨ p = 1) (hbit : h = 0 ∨ h = 1) (kbit : k = 0 ∨ k = 1)
    (hm : (h = 1 → δ ≤ q) ∧ (h = 0 → q ≤ m-δ))
    (km : (k = 1 → β ≤ r) ∧ (k = 0 → r ≤ w-β))
    (old : Y = D*(h:ℝ) + D*(k:ℝ) + b*(l:ℝ))
    (near : |Y - X - (w*(h:ℝ) + w*(k:ℝ) - (w-m)*(p:ℝ) - q - r)| ≤ D-w)
    (tight : |Y-X| = D) :
    Contact D b X p h k l := by
  rw [abs_le] at near
  have casesE : Y-X = D ∨ Y-X = -D := by
    rcases le_total 0 (Y-X) with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans tight)
    rw [abs_of_nonpos h] at tight
    exact Or.inr (by linarith)
  have pos : 0 < β := by linarith
  rcases casesE with top | low
  · have ee : h = 1 ∧ k = 1 ∧ p = 0 := by
      rcases hbit with e|e <;> rcases kbit with f|f <;> rcases pbit with g|g <;>
        simp [e,f,g] at near hm km ⊢ <;> linarith
    refine ⟨?_,Or.inl ee⟩
    rw [ee.1,ee.2.1,Int.cast_one] at old
    linarith
  have ee : h = 0 ∧ k = 0 ∧ p = 1 := by
    rcases hbit with e|e <;> rcases kbit with f|f <;> rcases pbit with g|g <;>
      simp [e,f,g] at near hm km ⊢ <;> linarith
  refine ⟨?_,Or.inr ee⟩
  rw [ee.1,ee.2.1,Int.cast_zero] at old
  linarith

/-- The preferred path goes to label 0. The two heavy labels can be ordered
    arbitrarily. No distinctness of the three receivers is needed. -/
theorem choose (ac : Acyclic u v) (nt : ∀ j, t j ≠ s) (hb : 0 < b) (lt : b < D)
    (hx : FractionalMultiflow u v s t ![D,D,b] x)
    (p : DirectedPath u v s (t 0)) (hp : Supported x p) :
    ∃ q : Routing u v s t, (∀ j, Supported x (q j)) ∧
      ∀ e, let Y := routingLoad u v ![D,D,b] q e
           |Y-x e| ≤ D ∧ (|Y-x e| = D →
             Contact D b (x e) (p.flow e) ((q 0).flow e) ((q 1).flow e) ((q 2).flow e)) := by
  have pos (i : Fin 3) : 0 < (![D,D,b] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  obtain ⟨seed,sp,_⟩ := LastEvent.supported ac nt pos hx
  obtain ⟨q,hq,cq⟩ := cover (t:=t) (i:=0) (seed 0) (sp 0)
  obtain ⟨r,hr,cr⟩ := cover (t:=t) (i:=1) (seed 1) (sp 1)
  obtain ⟨w,hw,top,room,safe⟩ := space x lt
  let n := (Fintype.card (Option A) : ℝ)
  have hn : 0 < n := by simp [n]; positivity
  let β := w/n
  let δ := β/(n+1)
  let m := n*δ
  have hβ : 0 < β := div_pos hw hn
  have hδ : 0 < δ := div_pos hβ (by positivity)
  have eq : n*β = w := mul_div_cancel₀ _ hn.ne'
  have big : m < β := by
    have h : (n+1)*δ = β := mul_div_cancel₀ _ (by positivity : n+1 ≠ 0)
    unfold m
    linarith
  have mw : m < w := by
    have h : 1 ≤ n := by simp [n]
    nlinarith
  let X := fun e => x e - portion q δ e
  let Z := fun e => X e - portion r β e
  have h₀ := remove (t:=t) (i:=0) hδ hx hq (fun a ha => by
    change m ≤ x a
    linarith [room a ha])
  have bx (e : A) : X e ≤ x e := sub_le_self _ (bounds hδ hq e).1
  have bz (e : A) : Z e ≤ X e := sub_le_self _ (bounds hβ hr e).1
  have mx (e : A) : x e - m ≤ X e := sub_le_sub_left (bounds hδ hq e).2.1 _
  have mz (e : A) : X e - w ≤ Z e := by
    apply sub_le_sub_left
    exact (bounds hβ hr e).2.1.trans_eq eq
  have h₁ := remove (t:=t) (i:=1) hβ h₀
    (q:=r) (fun j a ha => by
      have := hr j a ha
      change 0 < X a
      linarith [room a this,mx a])
    (fun a ha => by
      change n*β ≤ X a
      change 0 < X a at ha
      linarith [room a (ha.trans_le (bx a)),mx a])
  let one := fun _ : Unit => p
  let f := fun e => Z e - portion one (w-m) e
  have ho (j : Unit) : Supported Z (one j) := by
    intro a ha
    have := hp a ha
    linarith [room a this,mx a,mz a]
  have h₂ := remove (t:=t) (i:=0) (sub_pos.mpr mw) h₁ (q:=one) ho
    (fun a ha => by
      change 0 < Z a at ha
      simp only [Fintype.card_unit,Nat.cast_one,one_mul]
      change w-m ≤ Z a
      linarith [room a ((ha.trans_le (bz a)).trans_le (bx a)),mx a,mz a])
  have reduced : FractionalMultiflow u v s t ![D-w,D-w,b] f := by
    have e : lower (lower (lower ![D,D,b] 0 m) 1 (n*β)) 0
        ((Fintype.card Unit : ℝ)*(w-m)) = ![D-w,D-w,b] := by
      rw [eq]; ext j; fin_cases j <;> simp +decide [lower]
    rw [← e]
    exact h₂
  have ord : Antitone (![D-w,D-w,b] : Fin 3 → ℝ) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro j; fin_cases j <;> simp [top]
  have positive (j : Fin 3) : 0 < (![D-w,D-w,b] : Fin 3 → ℝ) j := by
    fin_cases j <;> simp <;> linarith
  obtain ⟨R,sR,eR⟩ := LastEvent.supported ac nt positive reduced
  have keep (j) : Supported x (R j) := by
    intro a ha
    exact (sR j a ha).trans_le (((sub_le_self _ (bounds (sub_pos.mpr mw) ho a).1).trans
      (bz a)).trans (bx a))
  refine ⟨R,keep,fun a => ?_⟩
  let Y := routingLoad u v ![D,D,b] R a
  let diff := w*((R 0).flow a : ℝ) + w*((R 1).flow a : ℝ) -
    (w-m)*(p.flow a : ℝ) - portion q δ a - portion r β a
  have near : |Y - x a - diff| ≤ D-w := by
    have bound := eR a
    rw [largest_eq_of_sorted ord] at bound
    have hh : Y - x a - diff = routingLoad u v ![D-w,D-w,b] R a - f a := by
      have e : portion one (w-m) a = (w-m)*(p.flow a : ℝ) := by simp [portion,one]
      unfold f Z X
      rw [e]; simp [Y,diff,routingLoad,Fin.sum_univ_three]; ring
    rw [hh]; exact bound
  have qrange : 0 ≤ portion q δ a ∧ portion q δ a ≤ m :=
    ⟨(bounds hδ hq a).1,(bounds hδ hq a).2.1⟩
  have rrange : 0 ≤ portion r β a ∧ portion r β a ≤ w :=
    ⟨(bounds hβ hr a).1,(bounds hβ hr a).2.1.trans_eq eq⟩
  have qb := matched hδ (R 0) a (cq _ (keep 0) a)
  have rb := matched hβ (R 1) a (cr _ (keep 1) a)
  rw [show (Fintype.card (Option A) : ℝ)*β = w from eq] at rb
  constructor
  · obtain ⟨g,hg⟩ := Amplify.realized (D:=D) (b:=b) R a
    change Y = _ at hg
    change |Y - x a| ≤ D
    rw [hg]
    apply safe
    rw [← hg]
    have bd (i : Fin 3) : 0 ≤ ((R i).flow a : ℝ) ∧ ((R i).flow a : ℝ) ≤ 1 := by
      rcases (R i).flow_eq_zero_or_one a with h|h <;> norm_num [h]
    have bp : 0 ≤ (p.flow a : ℝ) ∧ (p.flow a : ℝ) ≤ 1 := by
      rcases p.flow_eq_zero_or_one a with h|h <;> norm_num [h]
    rw [abs_le] at near ⊢
    unfold diff at near
    constructor <;> nlinarith [bd 0,bd 1]
  exact bits hw hδ big mw.le qrange rrange (p.flow_eq_zero_or_one a)
    ((R 0).flow_eq_zero_or_one a) ((R 1).flow_eq_zero_or_one a) qb rb
    (by simp [routingLoad,Fin.sum_univ_three]) near


/-- If strict supported rounding fails, every supported path to the first
    heavy destination has a competitor differing on a critical arc. -/
theorem variable_arc (ac : Acyclic u v) (nt : ∀ j, t j ≠ s) (hb : 0 < b) (lt : b < D)
    (hx : FractionalMultiflow u v s t ![D,D,b] x)
    (bad : ¬ ∃ q : Routing u v s t, (∀ j, Supported x (q j)) ∧
      ∀ a, |routingLoad u v ![D,D,b] q a - x a| < D)
    (p : DirectedPath u v s (t 0)) (hp : Supported x p) :
    ∃ (r : DirectedPath u v s (t 0)) (a : A), Supported x r ∧
      (x a = D ∨ x a = D+b) ∧ r.flow a ≠ p.flow a := by
  obtain ⟨R,hR,hr⟩ := choose ac nt hb lt hx p hp
  have no : ¬ ∀ a, |routingLoad u v ![D,D,b] R a - x a| < D :=
    fun h => bad ⟨R,hR,h⟩
  obtain ⟨a,ha⟩ := not_forall.mp no
  obtain ⟨eq,f⟩ := (hr a).2 (le_antisymm (hr a).1 (le_of_not_gt ha))
  refine ⟨R 0,a,hR 0,?_,?_⟩
  · rcases (R 2).flow_eq_zero_or_one a with h|h
    · exact Or.inl (by simpa [h] using eq)
    exact Or.inr (by simpa [h] using eq)
  rcases f with ⟨h,_,l⟩|⟨h,_,l⟩ <;> simp [h,l]

theorem rigid (ac : Acyclic u v) (nt : ∀ j, t j ≠ s) (hb : 0 < b) (lt : b < D)
    (hx : FractionalMultiflow u v s t ![D,D,b] x)
    (agree : ∀ p r : DirectedPath u v s (t 0), Supported x p → Supported x r →
      ∀ a, (x a = D ∨ x a = D+b) → r.flow a = p.flow a) :
    ∃ q : Routing u v s t, (∀ j, Supported x (q j)) ∧
      ∀ a, |routingLoad u v ![D,D,b] q a - x a| < D := by
  have pos (i : Fin 3) : 0 < (![D,D,b] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  obtain ⟨p,hp,_⟩ := LastEvent.supported ac nt pos hx
  by_contra bad
  obtain ⟨r,a,hr,crit,ne⟩ := variable_arc ac nt hb lt hx bad (p 0) (hp 0)
  exact ne (agree (p 0) r (hp 0) hr a crit)

end Msverify.K3.Contacts
