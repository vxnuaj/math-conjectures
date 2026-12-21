import Covering.TraceLimit

/-! Even induced subgraphs. An adjacency matrix is symmetric, binary,
and zero on the diagonal. The empty vertex set is included. -/
open Finset
noncomputable section
namespace Polar.Graph
open Ternary

abbrev Adj (d : ℕ) := Fin d → Fin d → F
abbrev Vec (d : ℕ) := Fin d → F
variable {d : ℕ}

def Simple (G : Adj d) := (∀ i j, G i j = G j i) ∧ ∀ i, G i i = 0
def act (G : Adj d) (x : Vec d) (i : Fin d) : F := ∑ j, G i j * x j
def liftVec (G : Adj d) (x : Vec d) : V d := fun i => (x i, act G x i)
def plane (G : Adj d) := univ.image (liftVec G)
def degree (G : Adj d) (S : Finset (Fin d)) (i : Fin d) :=
  (S.filter fun j => G i j = 1).card
open Classical in
def evenSets (G : Adj d) :=
  (univ : Finset (Fin d)).powerset.filter (fun S => ∀ i ∈ S, 2 ∣ degree G S i)

def vector (S : Finset (Fin d)) : Vec d := fun i => if i ∈ S then 1 else 0
def supp (x : Vec d) := univ.filter fun i => x i = 1

variable {G : Adj d}

lemma vector_supp (x : Vec d) : vector (supp x) = x := by
  funext i
  rcases casesF (x i) with h|h <;> simp [vector,supp,h]
lemma supp_vector (S : Finset (Fin d)) : supp (vector S) = S := by
  ext i; simp [supp,vector]
lemma vector_inj : Function.Injective (vector (d := d)) :=
  Function.LeftInverse.injective supp_vector
lemma lift_inj (G : Adj d) : Function.Injective (liftVec G) := by
  intro x y h
  exact funext fun i => congrArg Prod.fst (congrFun h i)
lemma lift_add (G : Adj d) (x y : Vec d) : liftVec G (x+y) = liftVec G x + liftVec G y := by
  funext i
  exact Prod.ext rfl (by simp [liftVec,act,mul_add,sum_add_distrib])

lemma zero_quad (h : Simple G) (x : Vec d) : q (liftVec G x) = 0 := by
  let f := fun a : Fin d × Fin d => x a.1 * (G a.1 a.2 * x a.2)
  have he : q (liftVec G x) = ∑ a, f a := by
    rw [Fintype.sum_prod_type]
    simp only [q,liftVec,act,mul_sum,f]
  rw [he]
  apply sum_involution (fun (a : Fin d × Fin d) _ => a.swap)
  · rintro ⟨i,j⟩ _
    have hh : f (j,i) = f (i,j) := by change x j * (G j i*x i) = x i*(G i j*x j); rw [h.1 j i]; ring
    change f (i,j) + f (j,i) = 0
    rw [hh,double]
  · rintro ⟨i,j⟩ _ hf eq
    have e : j = i := congrArg Prod.fst eq
    exact hf (by simp [e,f,h.2])
  · exact fun _ _ => mem_univ _
  exact fun a _ => Prod.swap_swap a

theorem flat (h : Simple G) : Flat (plane G) := by
  constructor
  · rw [plane,card_image_of_injective _ (lift_inj G),card_univ,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact point.mpr (zero_quad h x)
  intro a ha b hb c hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨x+y+z,mem_univ _,by rw [lift_add,lift_add]⟩

lemma act_zero (G : Adj d) (S : Finset (Fin d)) (i) :
    act G (vector S) i = 0 ↔ 2 ∣ degree G S i := by
  have he : act G (vector S) i = (degree G S i : F) := by
    simp only [act,vector,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,degree,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rcases casesF (G i j) with h|h <;> simp [h]
  rw [he,ZMod.natCast_eq_zero_iff]

lemma ternary (z : V d) :
    z ∈ (univ : Finset (Word d)).image embed ↔ ∀ i, (z i).1*(z i).2 = 0 := by
  constructor
  · intro hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact fun i => (by decide +kernel : ∀ a, (code a).1 * (code a).2 = 0) (w i)
  intro h
  have he : ∀ a : Plane, a.1*a.2 = 0 → ∃ x, code x = a := by decide +kernel
  choose x hx using fun i => he _ (h i)
  exact mem_image.mpr ⟨x,mem_univ _,funext hx⟩

lemma yes (G : Adj d) (S : Finset (Fin d)) :
    liftVec G (vector S) ∈ (univ : Finset (Word d)).image embed ↔ S ∈ evenSets G := by
  classical
  rw [ternary,evenSets,mem_filter,mem_powerset]
  simp only [subset_univ,true_and,liftVec]
  constructor
  · intro h i hi
    have he := h i
    rw [show vector S i = 1 by simp [vector,hi],one_mul,act_zero] at he
    exact he
  intro h i
  by_cases hi : i ∈ S
  · rw [(act_zero ..).mpr (h i hi),mul_zero]
  simp [vector,hi]

theorem trace_even (G : Adj d) : (trace (plane G)).card = (evenSets G).card := by
  have he : (trace (plane G)).image embed =
      (evenSets G).image (fun S => liftVec G (vector S)) := by
    ext z
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hw).2
      refine mem_image.mpr ⟨supp x,(yes _ _).mp ?_,by rwa [vector_supp]⟩
      rw [vector_supp,hx]
      exact mem_image_of_mem _ (mem_univ w)
    intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨w,_,hw⟩ := mem_image.mp ((yes _ _).mpr hs)
    refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,hw⟩
    rw [hw]
    exact mem_image_of_mem _ (mem_univ _)
  have hm := congrArg Finset.card he
  rw [card_image_of_injective _ inj,card_image_of_injective _
    (show Function.Injective (fun S => liftVec G (vector S)) from (lift_inj G).comp vector_inj)] at hm
  exact hm

theorem even_bound (h : Simple G) :
    2-loss^d ≤ 2^d*((evenSets G).card:ℝ)/3^d := by
  rw [← trace_even]
  exact barrier (flat h)

end Polar.Graph
