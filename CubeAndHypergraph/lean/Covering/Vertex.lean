import Covering.Few

/-! Vertices, covering arrays, slicing and fixed star sets. -/
open Finset Real
noncomputable section
namespace Cube

variable {q d a n l s t : ℕ} [NeZero q] {p : ℝ}

def plain (x : Word n q) : Cell (Fin n) q := fun i => some (x i)

omit [NeZero q] in
@[simp] lemma stars_plain (x : Word n q) : stars (plain x) = ∅ := by ext; simp [plain]
@[simp] lemma read_plain (x : Word n q) : read (plain x) = x := by ext; simp [read,plain]
lemma plain_inj : Function.Injective (plain (n := n) (q := q)) :=
  Function.LeftInverse.injective read_plain

omit [NeZero q] in
lemma plain_row (D : Finset (Fin n)) (x y : Word n q) :
    plain y ∈ row D x 0 ↔ y ∈ face D x := by simp [plain,face,stars]

lemma num_zero (q d : ℕ) : number q d 0 = q^d := by simp [number]

theorem affordable_zero :
    affordable (Fin n) q d 0 t p ↔
      ∃ S : Finset (Word n q), vertexHits S d t ∧ (S.card:ℝ) ≤ p*(q:ℝ)^n := by
  constructor
  · intro h
    obtain ⟨S,_,hs,hc⟩ := h.export_bound
    refine ⟨S ∅,?_,?_⟩
    · intro D hd x
      simpa using hs D hd x
    simpa [total,num_zero] using hc
  rintro ⟨S,hs,hc⟩
  refine ⟨S.image plain,?_,?_,?_⟩
  · intro P hp; obtain ⟨x,_,rfl⟩ := mem_image.mp hp; simp
  · intro D hd x
    apply (hs D hd x).trans
    rw [← card_image_of_injective _ plain_inj]
    apply card_le_card
    intro P hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).1,
      (plain_row D x y).mpr (mem_inter.mp hy).2⟩
  rwa [card_image_of_injective _ plain_inj,layer_card,num_zero,Fintype.card_fin,Nat.cast_pow]

theorem affordable.slice (h : affordable (Fin n) q a 0 s p) (ha : a ≤ d) :
    affordable (Fin n) q d 0 (q^(d-a)*s) p := by
  obtain ⟨S,hs,hc⟩ := affordable_zero.mp h
  exact affordable_zero.mpr ⟨S,Cube.slice (NeZero.pos _) S ha hs,hc⟩

def ArrayStrength (S : Finset (Word n q)) (r t : ℕ) :=
  ∀ B : Finset (Fin n), B.card = r → ∀ y : B → Fin q,
    t ≤ (S.filter fun x => ∀ i : B, x i.val = y i).card

lemma toArray {S : Finset (Word n q)} (h : vertexHits S d t) (hd : d ≤ n) :
    ArrayStrength S (n-d) t := by
  intro B hb y
  let x := fun i => if hi : i ∈ B then y ⟨i,hi⟩ else 0
  apply (h Bᶜ (by rw [card_compl,Fintype.card_fin,hb]; omega) x).trans
  apply card_le_card
  intro z hz
  obtain ⟨hs,hz⟩ := mem_inter.mp hz
  refine mem_filter.mpr ⟨hs,fun i => ?_⟩
  rw [onFace.mp hz i.val (by simp [i.property])]
  simp [x,i.property]

theorem covering_array (hq : 2 ≤ q) (hd : 0 < d) (hn : d ≤ n) :
    ∃ S : Finset (Word n q), ArrayStrength S (n-d) 1 ∧
      (S.card:ℝ) ≤ 52*(d:ℝ)^2*(1+log q/log 2)*(q:ℝ)^(n-d) := by
  have ht : 1 ≤ number q d 0 := number_pos (Nat.zero_le _)
  have ha := (density_bound hn (Nat.zero_le _) ht).mp
    (small hq hn hd le_rfl (by decide) (by simp))
  obtain ⟨S,hs,hc⟩ := affordable_zero.mp ha
  refine ⟨S,toArray hs hn,?_⟩
  apply hc.trans
  rw [num_zero,Nat.cast_pow,show (q:ℝ)^n = (q:ℝ)^d * (q:ℝ)^(n-d) by
    rw [← pow_add,Nat.add_sub_of_le hn],← mul_assoc,div_mul_cancel₀ _ (by
      have : (0:ℝ) < q := Nat.cast_pos.mpr (by omega); positivity)]

end Cube
