import Covering.RareChange
import Covering.IdleSample

/-! A test concerns distinct labels, regardless of the number of
fillings carrying a particular label. Its restriction can depend on
the level and on a predicate of the tagged span. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
    [DecidableEq V] [Binary V] {q d a b l r R : ℕ} [NeZero q]
    {P Q A : Cell I q} {v : I → V} {D E : Finset I} {x y : I → Fin q}
    {e f : Fin d ↪ I} {g : Bool}

def central (a b : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (Idle.hits g D x l).filter fun P => level D (plain a P) ≤ b

def anchors (a : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (Idle.hits g D x l).filter (anchor a D)

def chosen (v : I → V) (a b : ℕ) (g : Bool) (F : Label V q → Prop)
    (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (central a b g D x l).filter fun P => F (label v (plain a P))

def testsOn (v : I → V) (a b : ℕ) (g : Bool) (F : Label V q → Prop)
    (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (chosen v a b g F D x l).image (hist a v)

lemma central_row (h : P ∈ central a b g D x l) : P ∈ row D x l :=
  Idle.hits_row _ _ _ _ (mem_filter.mp h).1

lemma equal_level (a : ℕ) (he : ∀ i, i ∈ D ↔ ∃ j, e j = i)
    (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i) (hw : cut e P = cut f Q) :
    level D (plain a P) = level E (plain a Q) := by
  have h : cut e (plain a P) = cut f (plain a Q) :=
    congrArg (plain a) hw
  rw [level,level,← cut_bottom he,← cut_bottom hf,card_map,card_map,h]

lemma test_subset (g : Bool) (F : Label V q → Prop) (h : anchor a D A) (h' : anchor a E A)
    (ha : A ∈ row D x l) (hb : A ∈ row E y l)
    (hc : E.card = d)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hr : actual (lower v (plain a A)) v e = actual (lower v (plain a A)) v f)
    (hu : cut e A = cut f A) :
    testsOn v a b g F D x l ⊆ testsOn v a b g F E y l := by
  intro Z hZ
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hZ
  obtain ⟨hP,hF⟩ := mem_filter.mp hP
  obtain ⟨hP,hm⟩ := mem_filter.mp hP
  obtain ⟨hp,hg⟩ := mem_filter.mp hP
  have hh : cut e P ∈ (row E y l).image (cut f) := by
    rw [cut_image hc hf]
    rw [mem_layer,← card_map (f := e),cut_stars he hp,(mem_row.mp hp).1]
  obtain ⟨Q,hq,eq⟩ := mem_image.mp hh
  have h1 := hist_eq h h' ha hb hp hq he hf hr hu eq.symm
  have h2 : label v (plain a P) = label v (plain a Q) := congrArg Prod.fst h1
  refine mem_image.mpr ⟨Q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨hq,Idle.good_move he hf eq.symm hg⟩,?_⟩,?_⟩,h1.symm⟩
  · rwa [equal_level a hf he eq]
  rwa [← h2]

variable [Fintype V] {F : Label V q → Prop} {M : ℝ}

def packet (v : I → V) (a b : ℕ) (g : Bool) (F : Label V q → Prop)
    (d l : ℕ) (M : ℝ) (A : Cell I q) :=
  ((univ : Finset (Finset I × (I → Fin q))).filter fun p =>
    p.1.card=d ∧ A ∈ row p.1 p.2 l ∧ anchor a p.1 A ∧
      Indep v (bottom (plain a A)) ∧ M ≤ (testsOn v a b g F p.1 p.2 l).card).image
    (fun p => testsOn v a b g F p.1 p.2 l)

omit [Fintype V] [Binary V] in
lemma mem_packet {U : Finset (LabelSet I V q)} :
    U ∈ packet v a b g F d l M A ↔
    ∃ (D : Finset I) (x : I → Fin q), D.card = d ∧ A ∈ row D x l ∧ anchor a D A ∧
      Indep v (bottom (plain a A)) ∧ U = testsOn v a b g F D x l ∧ M ≤ U.card := by
  rw [packet,mem_image]
  constructor
  · rintro ⟨⟨D,x⟩,hp,rfl⟩
    obtain ⟨hd,ha,hA,hi,hM⟩ := (mem_filter.mp hp).2
    exact ⟨D,x,hd,ha,hA,hi,rfl,hM⟩
  rintro ⟨D,x,hd,ha,hA,hi,rfl,hM⟩
  exact ⟨(D,x),mem_filter.mpr ⟨mem_univ _,hd,ha,hA,hi,hM⟩,rfl⟩

lemma count_lists (v : I → V) (A : Cell I q) (a b : ℕ) (g : Bool)
    (F : Label V q → Prop) (d l : ℕ) (M : ℝ) :
    (packet v a b g F d l M A).card ≤
      (pool (lower v (plain a A))).card^d*(q+1)^d := by
  let U := packet v a b g F d l M A
  have h (Y : ↥U) := mem_packet.mp Y.property
  choose D x hd ha ha' _ he _ using h
  choose e hE using fun Y => enumerate (hd Y)
  let K := pool (lower v (plain a A))
  let desc := fun Y : ↥U => ((fun j => (⟨actual (lower v (plain a A)) v (e Y) j,
      mem_image_of_mem _ (mem_univ _)⟩ : ↥K)), cut (e Y) A)
  have inj : Function.Injective desc := by
    intro Y Z eq
    have hu : cut (e Y) A = cut (e Z) A := congrArg Prod.snd eq
    have hw : actual (lower v (plain a A)) v (e Y) = actual (lower v (plain a A)) v (e Z) := by
      funext j
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst eq) j)
    apply Subtype.ext
    rw [he Y,he Z]
    exact Subset.antisymm
      (test_subset g F (ha' Y) (ha' Z) (ha Y) (ha Z) (hd Z) (hE Y) (hE Z) hw hu)
      (test_subset g F (ha' Z) (ha' Y) (ha Z) (ha Y) (hd Y) (hE Z) (hE Y) hw.symm hu.symm)
  have hc := Fintype.card_le_of_injective desc inj
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Cell,U,K] using hc

lemma list_bound (hV : Fintype.card V = 2^r)
    (hb : r + digits q ≤ R + (bottom (plain a A)).card) (l d : ℕ) :
    (packet v a b g F d l M A).card ≤ 2^((R + digits q)*d) := by
  rcases eq_empty_or_nonempty (packet v a b g F d l M A) with h|⟨Y,hY⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨_,_,_,_,_,hi,_,_⟩ := mem_packet.mp hY
  have hq : q+1 ≤ 2^digits q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  apply (count_lists ..).trans
  rw [pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Focus.pool_pow hi hV hb) d)
    (Nat.pow_le_pow_left hq d)

end Cube.Rare
