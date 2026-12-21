import Covering.FlatLimit

/-! Distinct binary boxes covering the ternary cube to arbitrary demand.
A word is identified with the box omitting its letters. -/
open Finset Filter Topology
noncomputable section
namespace Polar.Ternary

abbrev Word (d : ℕ) := Fin d → Fin 3
variable {d t k : ℕ}

def box (x : Word d) : Finset (Word d) := Fintype.piFinset fun i => univ.erase (x i)

lemma mem_box {x z : Word d} : z ∈ box x ↔ ∀ i, z i ≠ x i := by
  simp [box,Fintype.mem_piFinset]

lemma symm {x z : Word d} : z ∈ box x ↔ x ∈ box z :=
  mem_box.trans ((forall_congr' fun _ => ne_comm).trans mem_box.symm)

lemma box_card (x : Word d) : (box x).card = 2^d := by
  rw [box,Fintype.card_piFinset]
  simp [card_erase_of_mem]

def Meets (S : Finset (Word d)) (t : ℕ) : Prop := ∀ x, t ≤ (S ∩ box x).card

def code (i : Fin 3) : Plane :=
  (if i = 1 then 1 else 0,if i = 2 then 1 else 0)

def embed (x : Word d) : V d := fun i => code (x i)

lemma inj : Function.Injective (embed (d := d)) := by
  have hh : ∀ a b, code a = code b → a = b := by decide +kernel
  intro x z h
  exact funext fun i => hh _ _ (congrFun h i)

lemma singular (x : Word d) : embed x ∈ points d := by
  apply point.mpr
  exact sum_eq_zero fun i _ => (by decide +kernel :
    ∀ z, (code z).1*(code z).2 = 0) (x i)

lemma triple (a x y z : Fin 3) (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) :
    ∃ u, u ≠ a ∧ code u = code x + code y + code z :=
  (by decide +kernel : ∀ a x y z, x ≠ a → y ≠ a → z ≠ a →
    ∃ u, u ≠ a ∧ code u = code x + code y + code z) a x y z hx hy hz

theorem flat (x : Word d) : Flat ((box x).image embed) := by
  refine ⟨(card_image_of_injective _ inj).trans (box_card x),?_,?_⟩
  · intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact singular y
  intro a ha b hb c hc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  choose z hz he using fun i => triple (x i) (u i) (v i) (w i)
    (mem_box.mp hu i) (mem_box.mp hv i) (mem_box.mp hw i)
  exact mem_image.mpr ⟨z,mem_box.mpr hz,funext he⟩

lemma words (d) : (univ : Finset (Word d)).card = 3^d := by
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

lemma restrict {S : Finset (V d)} (hs : Cover S t) :
    ∃ T : Finset (Word d), Meets T t ∧ (points d).card * T.card ≤ 3^d * S.card := by
  obtain ⟨T,_,hc,h⟩ := transfer (univ : Finset (Word d)) embed (fun _ _ => singular _) hs
  rw [words] at hc
  exact ⟨T,fun x => h _ (subset_univ _) ⟨_,Subset.rfl,flat x⟩,hc⟩

theorem count {S : Finset (Word d)} (h : Meets S t) : 3^d * t ≤ 2^d * S.card := by
  have hs (x : Word d) : (S ∩ box x).card = ∑ z ∈ S, if x ∈ box z then 1 else 0 := by
    have he : S ∩ box x = S.filter (fun z => x ∈ box z) := by ext; simp only [mem_inter,mem_filter,symm (x := x)]
    rw [he,card_filter]
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [hs] at hh
  rw [sum_const,smul_eq_mul,words,sum_comm] at hh
  simpa [sum_ite_mem,box_card,mul_comm] using hh

theorem power_two (hd : k ≤ d) :
    ∃ S : Finset (Word d), Meets S (2^k) ∧ (2^d+1)*S.card ≤ 3^d*(2^k+1) := by
  obtain ⟨T,ht,he⟩ := dyadic hd
  obtain ⟨S,hs,hc⟩ := restrict ht
  refine ⟨S,hs,Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^d by positivity)⟩
  have h := Nat.mul_le_mul_left 2 hc
  rw [← mul_assoc,size,mul_left_comm 2 (3^d),he] at h
  rw [← mul_assoc,mul_left_comm (2^d) (3^d)]
  exact h

theorem multiple (ht : 0 < t) (hu : t ≤ 2^d) :
    ∃ S : Finset (Word d), Meets S t ∧ ((2:ℝ)^d+1)*S.card ≤ 3^d*allowance t := by
  obtain ⟨T,ht',he⟩ := Polar.multiple ht hu
  obtain ⟨S,hs,hc⟩ := restrict ht'
  exact ⟨S,hs,by simpa using transfer_cost hc he⟩

def number (d t : ℕ) := minimum (fun S : Finset (Word d) => Meets S t)
def ratio (d t : ℕ) : ℝ := 2^d * number d t / ((t:ℝ)*3^d)

theorem bounds (ht : 0 < t) (hu : t ≤ 2^d) :
    1 ≤ ratio d t ∧ ratio d t ≤ overhead t := by
  obtain ⟨S,hs,hc⟩ := multiple ht hu
  obtain ⟨⟨T,ht',he⟩,hm⟩ := optimal (H := fun T => Meets T t) hs
  change T.card = number d t at he
  change number d t ≤ S.card at hm
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  rw [ratio,le_div_iff₀ (by positivity),one_mul,overhead,
    div_le_div_iff₀ (by positivity) hp]
  constructor
  · rw [mul_comm (t:ℝ),← he]
    exact_mod_cast count ht'
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (number d t:ℝ) ≤ S.card)
    (show 0 ≤ (2:ℝ)^d by positivity)
  rw [mul_left_comm (allowance t),mul_comm _ (t:ℝ),mul_comm (allowance t)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

theorem sharp (d t : ℕ → ℕ)
    (hf : ∀ᶠ i in atTop, t i ≤ 2^(d i)) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ratio (d i) (t i)) atTop (𝓝 1) := by
  have h := (ht.eventually_ge_atTop 1).and hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (overhead_lim.comp ht) (h.mono fun _ hh => (bounds hh.1 hh.2).1)
      (h.mono fun _ hh => (bounds hh.1 hh.2).2)

end Polar.Ternary
