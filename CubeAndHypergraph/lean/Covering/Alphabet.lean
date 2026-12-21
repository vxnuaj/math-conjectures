import Covering.Vertex

/-! A product bound for vertices. The larger alphabet need only map onto
the product. Translation averages over possibly unequal fibers. -/
noncomputable section
open Finset
namespace Cube.Alphabet

def take {A B : Type} [Fintype A] [AddGroup B] [DecidableEq B]
    (f : A → B) (S : Finset B) (z : B) :=
  univ.filter fun x => z + f x ∈ S

theorem average {A B : Type} [Fintype A] [AddGroup B] [Fintype B] [DecidableEq B]
    (f : A → B) (S : Finset B) {p : ℝ} (hp : (S.card:ℝ) ≤ p * Fintype.card B) :
    ∃ z, ((take f S z).card:ℝ) ≤ p * Fintype.card A := by
  have aux (x : A) : (∑ z : B, if z + f x ∈ S then (1:ℝ) else 0) = S.card := by
    rw [Fintype.sum_equiv (Equiv.addRight (f x)) (fun z => if z + f x ∈ S then (1:ℝ) else 0)
      (fun y => if y ∈ S then (1:ℝ) else 0) (fun _ => rfl), sum_boole]
    simp
  have e (z : B) : ((take f S z).card:ℝ) = ∑ x, if z + f x ∈ S then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  have h : (∑ z : B, ((take f S z).card:ℝ)) ≤ ∑ _z : B, p * Fintype.card A := by
    simp_rw [e]
    rw [sum_comm]
    simp_rw [aux]
    rw [sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨z,hz⟩

variable {q n d r k u v : ℕ}

lemma surjection (h : r*k ≤ q) [NeZero r] [NeZero k] :
    ∃ f : Fin q → Fin r × Fin k, Function.Surjective f := by
  have hh : Fintype.card (Fin r × Fin k) ≤ q := by simpa
  let g := (Fintype.equivFin (Fin r × Fin k)).toEmbedding.trans (Fin.castLEEmb hh)
  exact ⟨_,Function.invFun_surjective g.injective⟩

def split (f : Fin q → Fin r × Fin k) (x : Word n q) : Word n r × Word n k :=
  (fun i => (f (x i)).1,fun i => (f (x i)).2)

variable [NeZero r] [NeZero k]

lemma hits {f : Fin q → Fin r × Fin k} (hf : Function.Surjective f)
    {S : Finset (Word n r)} {T : Finset (Word n k)} (hs : vertexHits S d u)
    (ht : vertexHits T d v) (z : Word n r × Word n k) :
    vertexHits (take (split f) (S ×ˢ T) z) d (u*v) := by
  intro D hd x
  let F := fun y => z + split f y
  let A := S ∩ face D (F x).1
  let B := T ∩ face D (F x).2
  have h : u*v ≤ (A ×ˢ B).card := by
    rw [card_product]; exact Nat.mul_le_mul (hs D hd _) (ht D hd _)
  apply h.trans
  apply card_le_card_of_surjOn F
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨sa,fa⟩ := mem_inter.mp ha
  obtain ⟨sb,fb⟩ := mem_inter.mp hb
  choose g hg using hf
  let y : Word n q := fun i => if i ∈ D then g (a i - z.1 i, b i - z.2 i) else x i
  have ey : F y = (a,b) := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ D
      · change z.1 i + (f (y i)).1 = a i
        simp [y,hi,hg]
      rw [onFace.mp fa i hi]
      change z.1 i + (f (y i)).1 = z.1 i + (f (x i)).1
      simp [y,hi]
    · funext i
      by_cases hi : i ∈ D
      · change z.2 i + (f (y i)).2 = b i
        simp [y,hi,hg]
      rw [onFace.mp fb i hi]
      change z.2 i + (f (y i)).2 = z.2 i + (f (x i)).2
      simp [y,hi]
  refine ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
    onFace.mpr (fun i hi => if_neg hi)⟩,ey⟩
  change F y ∈ S ×ˢ T
  rw [ey]
  exact mem_product.mpr ⟨sa,sb⟩

variable [NeZero q]

theorem product {p s : ℝ} (h : r*k ≤ q)
    (ha : affordable (Fin n) r d 0 u p) (hb : affordable (Fin n) k d 0 v s) :
    affordable (Fin n) q d 0 (u*v) (p*s) := by
  obtain ⟨f,hf⟩ := surjection h
  obtain ⟨S,hs,hS⟩ := affordable_zero.mp ha
  obtain ⟨T,ht,hT⟩ := affordable_zero.mp hb
  have hst : ((S ×ˢ T).card:ℝ) ≤ p*s*Fintype.card (Word n r × Word n k) := by
    simp only [Word,card_product,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul hS hT (by positivity) ((Nat.cast_nonneg _).trans hS)).trans_eq (by ring)
  obtain ⟨z,hz⟩ := average (split f) _ hst
  exact affordable_zero.mpr ⟨_,hits hf hs ht z,by simpa [Word,Fintype.card_fun] using hz⟩

end Cube.Alphabet
