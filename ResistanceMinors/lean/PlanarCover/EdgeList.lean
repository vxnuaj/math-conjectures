module
public import PlanarCover.Dirichlet
public import PlanarCover.Tails
/-! Real walk energies and graphs specified by an injective list of edges. -/
@[expose] public section
noncomputable section
namespace Cover
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)

def dir (f : V → ℝ) := Voltage.realE G f / 2
def vol := ∑ x, ((G x).card : ℝ)
def lap (f : V → ℝ) (x : V) := (G x).card * f x - ∑ y ∈ G x, f y

omit [DecidableEq V] in
lemma dir_nonneg (f : V → ℝ) : 0 ≤ dir G f := div_nonneg (Voltage.realE_nn _) (by norm_num)

omit [DecidableEq V] in
lemma reverse_sum (sym : Voltage.Five.Sym G) (f : V → V → ℝ) :
    ∑ x, ∑ y ∈ G x, f y x = ∑ x, ∑ y ∈ G x, f x y := by
  classical
  have eq (x) (g : V → ℝ) : (∑ y ∈ G x, g y) = ∑ y, if y ∈ G x then g y else 0 := by
    rw [← sum_filter]; simp
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (sym y x) rfl rfl

omit [DecidableEq V] in
lemma pairing (sym : Voltage.Five.Sym G) (g f : V → ℝ) :
    (∑ x, ∑ y ∈ G x, (g x - g y)*(f x - f y)) = 2 * ∑ x, g x * lap G f x := by
  have e (x) : g x * lap G f x = ∑ y ∈ G x, g x * (f x-f y) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]; rfl
  simp_rw [e]
  conv_rhs =>
    rw [two_mul]
    rhs
    rw [← reverse_sum G sym (fun x y => g x * (f x-f y))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma dir_eq (sym : Voltage.Five.Sym G) (f : V → ℝ) :
    dir G f = ∑ x, f x * lap G f x := by
  unfold dir Voltage.realE
  simp only [sq,pairing G sym,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

omit [DecidableEq V] in
lemma edge_bound (f : V → ℝ) {x y : V} (h : y ∈ G x) :
    (f x - f y)^2 ≤ 2*dir G f := by
  rw [dir,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (single_le_sum (f := fun y => (f x-f y)^2) (fun _ _ => sq_nonneg _) h).trans
    (single_le_sum (f := fun x => ∑ y ∈ G x, (f x-f y)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ _))

namespace EdgeList
variable {I : Type} [Fintype I] (a b : I → V)

def dart : Bool × I → V × V
  | (false,e) => (a e,b e)
  | (true,e) => (b e,a e)

def nb (x : V) := univ.filter fun y => (x,y) ∈ univ.image (dart a b)

lemma mem {x y : V} : y ∈ nb a b x ↔ ∃ e, a e = x ∧ b e = y ∨ b e = x ∧ a e = y := by
  simp only [nb,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨⟨i,e⟩,h⟩
    cases i
    · exact ⟨e,.inl (Prod.mk.inj h)⟩
    · exact ⟨e,.inr (Prod.mk.inj h)⟩
  · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨(false,e),rfl⟩
    · exact ⟨(true,e),rfl⟩

lemma sym : Voltage.Five.Sym (nb a b) := by
  intro x y
  rw [mem,mem]
  exact exists_congr fun e => by tauto

lemma no_loop (ok : Function.Injective (dart a b)) (x : V) : x ∉ nb a b x := by
  intro h
  obtain ⟨e,h⟩ := (mem a b).mp h
  have eq : a e = b e := by grind
  have t := ok (show dart a b (false,e) = dart a b (true,e) by simp [dart,eq])
  simp at t

lemma sum_edges (ok : Function.Injective (dart a b)) (f : V × V → ℝ) :
    ∑ x, ∑ y ∈ nb a b x, f (x,y) = ∑ e, (f (a e,b e) + f (b e,a e)) := by
  let S := univ.image (dart a b)
  have left : ∑ x, ∑ y ∈ nb a b x, f (x,y) = ∑ z ∈ S, f z := by
    calc
      _ = ∑ z ∈ (univ ×ˢ univ).filter (· ∈ S), f z := by
        simp only [sum_filter,sum_product,nb,S]
      _ = _ := by simp
  rw [left]
  unfold S
  rw [sum_image ok.injOn,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,add_comm]
  rfl

lemma dir_edges (ok : Function.Injective (dart a b)) (f : V → ℝ) :
    dir (nb a b) f = ∑ e, (f (a e)-f (b e))^2 := by
  have h := sum_edges a b ok (fun z => (f z.1-f z.2)^2)
  unfold dir Voltage.realE
  rw [h,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun e _ => by ring

lemma volume (ok : Function.Injective (dart a b)) :
    vol (nb a b) = 2*(Fintype.card I : ℝ) := by
  simpa [vol,mul_comm,one_add_one_eq_two] using sum_edges a b ok (fun _ => 1)

end EdgeList
end Cover
end
