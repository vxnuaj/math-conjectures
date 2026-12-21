module
public import PlanarCover.Quadratic
/-! A terminal problem in a prescribed interior. Potentials are in [0,1].
Only edges incident to the interior and inside the region are charged.
Both orientations are counted as in Voltage.E. -/
@[expose] public section
namespace Cover.Voltage.Five
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)

def active (U A B : Finset V) (x y : V) : Prop :=
  (x ∈ U ∧ (y ∈ U ∨ y ∈ A ∨ y ∈ B)) ∨ (y ∈ U ∧ (x ∈ A ∨ x ∈ B))

instance (U A B : Finset V) (x y : V) : Decidable (active U A B x y) := by
  unfold active
  infer_instance

def bill (U A B : Finset V) (f : V → ℚ) (x y : V) :=
  if active U A B x y then (f x - f y)^2 else 0

def Trial (U A B : Finset V) (M : ℚ) :=
  ∃ f : V → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ A, f x = 1) ∧
    (∀ x ∈ B, f x = 0) ∧ total G (bill U A B f) ≤ M

omit [Fintype V] in
lemma symm_active (U A B : Finset V) (x y : V) :
    active U A B x y ↔ active U A B y x := by unfold active; tauto

omit [Fintype V] in
lemma symm_bill (U A B : Finset V) (f : V → ℚ) (x y : V) :
    bill U A B f x y = bill U A B f y x := by
  unfold bill
  have e := symm_active U A B x y
  rw [sub_sq_comm (f x)]
  split_ifs <;> tauto

omit [Fintype V] in
lemma bill_nn (U A B : Finset V) (f : V → ℚ) (x y : V) :
    0 ≤ bill U A B f x y := by unfold bill; split <;> positivity

variable {U A B D : Finset V} {M N : ℚ}

lemma Trial.weaken {G : V → Finset V} (h : Trial G U A B M) (hm : M ≤ N) :
    Trial G U A B N := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨f,h₁,h₂,h₃,h₄.trans hm⟩

lemma Trial.swap {G : V → Finset V} (h : Trial G U A B M) : Trial G U B A M := by
  obtain ⟨f,hf,ha,hb,he⟩ := h
  refine ⟨fun x => 1-f x,fun x => ⟨by linarith [(hf x).2],by linarith [(hf x).1]⟩,
    fun x hx => by simp [hb x hx], fun x hx => by simp [ha x hx],?_⟩
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h' : active U B A x y ↔ active U A B x y := by unfold active; tauto
  unfold bill
  split_ifs <;> first | ring1 | tauto

omit [Fintype V] [DecidableEq V] in
lemma max_sq (a b c d : ℚ) : (max a b - max c d)^2 ≤ (a-c)^2 + (b-d)^2 := by
  have aux (i j k l : ℚ) (h : j ≤ i) (h' : k ≤ l) :
      (i-l)^2 ≤ (i-k)^2+(j-l)^2 := by
    rcases le_total i l with e|e
    · nlinarith [sq_nonneg (i-k)]
    · nlinarith [sq_nonneg (j-l)]
  rcases le_total a b with h|h <;> rcases le_total c d with e|e <;>
    simp only [max_eq_left h,max_eq_right h,max_eq_left e,max_eq_right e]
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [add_comm]; exact aux _ _ _ _ h e
  · exact aux _ _ _ _ h e
  · exact le_add_of_nonneg_right (sq_nonneg _)

omit [Fintype V] in
lemma bill_max_left {f g : V → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (ha : ∀ x ∈ A, f x = 1)
    (hd : ∀ x ∈ D, g x = 1)
    (x y : V) (ux : x ∈ U) :
    bill U (A ∪ D) B (fun i => max (f i) (g i)) x y ≤
      bill U A B f x y + bill U D B g x y := by
  have both (a : active U A B x y) (d : active U D B x y) :
      bill U (A ∪ D) B (fun i => max (f i) (g i)) x y ≤
      bill U A B f x y + bill U D B g x y := by
    unfold bill
    rw [if_pos a,if_pos d]
    split
    · exact max_sq _ _ _ _
    · positivity
  have mono (r s : ℚ) (hrs : r ≤ s) (hs : s ≤ 1) : (s-1)^2 ≤ (r-1)^2 := by
    nlinarith
  by_cases uy : y ∈ U
  · exact both (.inl ⟨ux,.inl uy⟩) (.inl ⟨ux,.inl uy⟩)
  by_cases by' : y ∈ B
  · exact both (.inl ⟨ux,.inr (.inr by')⟩) (.inl ⟨ux,.inr (.inr by')⟩)
  have le : max (f x) (g x) ≤ 1 := max_le (hf x).2 (hg x).2
  by_cases ay : y ∈ A
  · refine le_trans ?_ (le_add_of_nonneg_right (bill_nn U D B g x y))
    simp only [bill,active,ux,uy,mem_union,ay,true_or,or_true,true_and,if_true,ha y ay,
      max_eq_left (hg y).2]
    exact mono _ _ (le_max_left _ _) le
  by_cases dy : y ∈ D
  · refine le_trans ?_ (le_add_of_nonneg_left (bill_nn U A B f x y))
    simp only [bill,active,ux,uy,mem_union,dy,true_or,or_true,true_and,if_true,hd y dy,
      max_eq_right (hf y).2]
    exact mono _ _ (le_max_right _ _) le
  simp [bill,active,ux,uy,by',ay,dy]

lemma Trial.union {G : V → Finset V} (p : Trial G U A B M) (q : Trial G U D B N) :
    Trial G U (A ∪ D) B (M+N) := by
  obtain ⟨f,hf,ha,hb,ef⟩ := p
  obtain ⟨g,hg,hd,hb',eg⟩ := q
  refine ⟨fun i => max (f i) (g i),fun x =>
    ⟨(hf x).1.trans (le_max_left _ _),max_le (hf x).2 (hg x).2⟩,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with a|d
    · simp [ha x a, max_eq_left (hg x).2]
    · simp [hd x d, max_eq_right (hf x).2]
  · intro x hx; simp [hb x hx,hb' x hx]
  · refine le_trans ?_ (add_le_add ef eg)
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases ux : x ∈ U
    · exact bill_max_left hf hg ha hd x y ux
    by_cases uy : y ∈ U
    · rw [symm_bill _ _ _ _ x y,symm_bill _ A _ _ x y,symm_bill _ D _ _ x y]
      exact bill_max_left hf hg ha hd y x uy
    simp [bill,active,ux,uy]

lemma Trial.pair {G : V → Finset V} {a d : V} (p : Trial G U {a} B M)
    (q : Trial G U {d} B N) : Trial G U {a,d} B (M+N) := by
  simpa using p.union q


/-- Ordered contacts are counted on both sides of an undirected graph. -/
lemma contact_sum (S T : Finset V) :
    total G (tag S T) ≤ 2*(S.card:ℚ)*T.card := by
  let t := fun (I J : Finset V) (u v : V) => if u ∈ I ∧ v ∈ J then (1:ℚ) else 0
  have ct (I J : Finset V) : total G (t I J) ≤ (I.card:ℚ)*J.card := by
    calc
      _ ≤ ∑ u : V, ∑ v : V, t I J u v := sum_le_sum fun u _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by unfold t; split <;> simp)
      _ = _ := by simp [t,ite_and]
  have h : total G (tag S T) ≤ total G (t S T) + total G (t T S) := by
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    unfold tag t
    split_ifs <;> grind
  linarith [ct S T,ct T S]

omit [Fintype V] in
lemma bill_full {f : V → ℚ} (ha : ∀ u ∈ A, f u = 1) (hb : ∀ u ∈ B, f u = 0)
    {x y : V} (hx : x ∈ U ∨ x ∈ A ∨ x ∈ B) (hy : y ∈ U ∨ y ∈ A ∨ y ∈ B) :
    (f x - f y)^2 ≤ bill U A B f x y + tag A B x y := by
  by_cases h : active U A B x y
  · rw [bill,if_pos h]
    exact le_add_of_nonneg_right (by unfold tag; split <;> norm_num)
  rw [bill,if_neg h]
  unfold active at h
  have xx : x ∈ A ∨ x ∈ B := by tauto
  have yy : y ∈ A ∨ y ∈ B := by tauto
  rw [zero_add]
  rcases xx with a|a <;> rcases yy with b|b
  · rw [ha x a,ha y b]; unfold tag; split <;> norm_num
  · rw [ha x a,hb y b,tag,if_pos (.inl ⟨a,b⟩)]; norm_num
  · rw [hb x a,ha y b,tag,if_pos (.inr ⟨b,a⟩)]; norm_num
  · rw [hb x a,hb y b]; unfold tag; split <;> norm_num

omit [Fintype V] in
lemma paid_nn (U A B : Finset V) (f : V → ℚ) (x y : V) :
    0 ≤ bill U A B f x y + tag A B x y :=
  add_nonneg (bill_nn _ _ _ _ _ _) (by unfold tag; split <;> norm_num)

variable {X Y C : Finset V} {t : V}
def splice (C : Finset V) (t : V) (f g : V → ℚ) (x : V) :=
  if x ∈ C then (1+f x)/2 else if x = t then 1/2 else g x/2

omit [Fintype V] in
lemma pay_splice {f g : V → ℚ} {x y : V}
    (fa : ∀ z ∈ A, f z = 1) (ft : f t = 0)
    (gt : g t = 1) (gb : ∀ z ∈ B, g z = 0)
    (ct : t ∉ C)
    (lx : ∀ z, z ∈ C → z ∈ X ∨ z ∈ A)
    (ly : ∀ z, z ∈ U ∨ z ∈ A ∨ z ∈ B → z ∉ C → z ∈ Y ∨ z = t ∨ z ∈ B)
    (side : active U A B x y → (x ∈ C ∨ y ∈ C) →
        (x ∈ C ∨ x = t) ∧ (y ∈ C ∨ y = t)) :
    4*bill U A B (splice C t f g) x y ≤
    (bill X A {t} f x y + tag A {t} x y) +
    (bill Y {t} B g x y + tag {t} B x y) := by
  by_cases e : active U A B x y
  · rw [bill,if_pos e]
    by_cases inside : x ∈ C ∨ y ∈ C
    · have eq (z : V) (h : z ∈ C ∨ z = t) :
          z ∈ X ∨ z ∈ A ∨ z ∈ ({t} : Finset V) := by
        rcases h with a | rfl
        · exact (lx z a).imp_right .inl
        · exact .inr (.inr (mem_singleton_self _))
      have use (z : V) (h : z ∈ C ∨ z = t) : splice C t f g z = (1+f z)/2 := by
        rcases h with a | rfl
        · simp [splice,a]
        · simp [splice,ct,ft]
      obtain ⟨hx,hy⟩ := side e inside
      refine le_trans ?_ (le_add_of_nonneg_right (paid_nn _ _ _ _ _ _))
      rw [use x hx,use y hy]
      refine le_trans (le_of_eq ?_) (bill_full fa (by simpa using ft) (eq x hx) (eq y hy))
      ring
    · have eq (z : V) (h : z ∈ U ∨ z ∈ A ∨ z ∈ B) (nc : z ∉ C) :
          z ∈ Y ∨ z ∈ ({t} : Finset V) ∨ z ∈ B := by simpa using ly z h nc
      have use (z : V) (nc : z ∉ C) : splice C t f g z = g z/2 := by
        by_cases h : z = t
        · simp [splice,h,gt,ct]
        · simp [splice,nc,h]
      have hx : x ∉ C := fun h => inside (.inl h)
      have hy : y ∉ C := fun h => inside (.inr h)
      refine le_trans ?_ (le_add_of_nonneg_left (paid_nn _ _ _ _ _ _))
      rw [use x hx,use y hy]
      unfold active at e
      refine le_trans (le_of_eq ?_) (bill_full (by simpa using gt) gb
        (eq x (by tauto) hx) (eq y (by tauto) hy))
      ring
  · rw [bill,if_neg e,mul_zero]
    exact add_nonneg (paid_nn _ _ _ _ _ _) (paid_nn _ _ _ _ _ _)

lemma Trial.splice_bound {G : V → Finset V}
    (l : Trial G X A {t} M) (r : Trial G Y {t} B N)
    (ca : A ⊆ C) (cb : Disjoint C B) (tb : t ∉ B) (ct : t ∉ C)
    (lx : ∀ z, z ∈ C → z ∈ X ∨ z ∈ A)
    (ly : ∀ z, z ∈ U ∨ z ∈ A ∨ z ∈ B → z ∉ C → z ∈ Y ∨ z = t ∨ z ∈ B)
    (side : ∀ x y, y ∈ G x → active U A B x y → (x ∈ C ∨ y ∈ C) →
        (x ∈ C ∨ x = t) ∧ (y ∈ C ∨ y = t)) :
    Trial G U A B ((M+N+2*A.card+2*B.card)/4) := by
  obtain ⟨f,hf,fa,ft,ef⟩ := l
  obtain ⟨g,hg,gt,gb,eg⟩ := r
  refine ⟨splice C t f g,?_,?_,?_,?_⟩
  · intro x
    unfold splice
    split_ifs <;> constructor <;> linarith [(hf x).1,(hf x).2,(hg x).1,(hg x).2]
  · intro x hx; simp [splice,ca hx,fa x hx]
  · intro x hx; simp [splice,disjoint_left.mp cb.symm hx,show x ≠ t from by grind,gb x hx]
  · have le : 4*total G (bill U A B (splice C t f g)) ≤
        (total G (bill X A {t} f) + total G (tag A {t})) +
        (total G (bill Y {t} B g) + total G (tag {t} B)) := by
      unfold total
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun y e => pay_splice fa (ft _ (mem_singleton_self t))
        (gt _ (mem_singleton_self t)) gb ct lx ly (side _ _ e)
    have a := contact_sum G A {t}
    have b := contact_sum G {t} B
    simp only [card_singleton,Nat.cast_one] at a b
    linarith only [le,a,b,ef,eg]


lemma Trial.many (h : ∀ a ∈ A, Trial G U {a} B M) : Trial G U A B (A.card*M) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, by simp, by simp, ?_⟩
    simp [total,bill]
  | @insert a A ha ih =>
    have p := (h a (mem_insert_self ..)).union (ih (fun x hx => h _ (mem_insert_of_mem hx)))
    simpa [card_insert_of_notMem ha,add_mul,add_comm] using p

def BudgetOn (A B : Finset V) (M : ℚ) :=
  ∃ f, (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0) ∧ E G f ≤ M

omit [DecidableEq V] in
lemma BudgetOn.swap {G : V → Finset V} (p : BudgetOn G A B M) : BudgetOn G B A M := by
  obtain ⟨f,fa,fb,h⟩ := p
  exact ⟨_,fun x hx => by simp [fb x hx],fun x hx => by simp [fa x hx],(flip G f).trans_le h⟩

lemma BudgetOn.ofTrial (sym : ∀ u v, v ∈ G u ↔ u ∈ G v) {F H : Finset V}
    (dis : Disjoint A B) (fr : Rim G A ∅ F) (hr : Rim G B ∅ H)
    (p : Trial G (A ∪ B)ᶜ F H M) (bound : M + total G (tag A B) ≤ N) :
    BudgetOn G A B N := by
  obtain ⟨f,_,fa,fb,h⟩ := p
  let g (x : V) := if x ∈ A then (1:ℚ) else if x ∈ B then 0 else f x
  have ga : ∀ u ∈ A, g u = 1 := by intro u hu; simp [g,hu]
  have gb : ∀ u ∈ B, g u = 0 := by intro u hu; simp [g,disjoint_left.mp dis.symm hu,hu]
  refine ⟨g,ga,gb,le_trans ?_ ((add_le_add_left h _).trans bound)⟩
  unfold E total
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y e => ?_
  let U := (A ∪ B)ᶜ
  have all (z : V) : z ∈ U ∨ z ∈ A ∨ z ∈ B := by simp [U]; tauto
  refine le_trans (bill_full ga gb (all x) (all y)) ?_
  apply add_le_add_left
  have aux (u v : V) (hu : u ∈ U) (ev : v ∈ G u) :
      g u = f u ∧ g v = f v ∧ active U F H u v := by
    obtain ⟨na,nb⟩ := show u ∉ A ∧ u ∉ B by simpa [U] using hu
    refine ⟨by simp [g,na,nb],?_⟩
    rcases all v with hv|hv|hv
    · obtain ⟨nva,nvb⟩ := show v ∉ A ∧ v ∉ B by simpa [U] using hv
      exact ⟨by simp [g,nva,nvb],.inl ⟨hu,.inl hv⟩⟩
    · have t := fr v hv u ((sym _ _).mp ev) na (notMem_empty _)
      exact ⟨(ga _ hv).trans (fa _ t).symm,.inl ⟨hu,.inr (.inl t)⟩⟩
    · have t := hr v hv u ((sym _ _).mp ev) nb (notMem_empty _)
      exact ⟨(gb _ hv).trans (fb _ t).symm,.inl ⟨hu,.inr (.inr t)⟩⟩
  change bill U A B g x y ≤ bill U F H f x y
  by_cases act : active U A B x y
  · rw [bill,if_pos act]
    rcases act with ⟨hx,_⟩|⟨hy,_⟩
    · obtain ⟨h1,h2,h3⟩ := aux _ _ hx e
      rw [h1,h2,bill,if_pos h3]
    · obtain ⟨h1,h2,h3⟩ := aux _ _ hy ((sym _ _).mp e)
      rw [h1,h2,bill,if_pos ((symm_active _ _ _ _ _).mp h3)]
  · rw [bill,if_neg act]; exact bill_nn ..

end Cover.Voltage.Five
