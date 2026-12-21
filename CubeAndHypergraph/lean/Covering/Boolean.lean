import Covering.CubeLimit

/-! The binary vertex theorem on the Boolean lattice. Distinct sets form
the cover. Its intersection with an interval counts distinct vertices. -/
open Finset Filter Topology
noncomputable section
namespace Cube.Boolean

variable {n d t : ℕ}

def support (x : Word n 2) := univ.filter fun i => x i ≠ 0
def word (A : Finset (Fin n)) : Word n 2 := fun i => if i ∈ A then 1 else 0

@[simp] lemma support_word (A : Finset (Fin n)) : support (word A) = A := by
  ext i; by_cases hi : i ∈ A <;> simp [support,word,hi]

@[simp] lemma word_support (x : Word n 2) : word (support x) = x := by
  funext i
  by_cases hi : x i = 0
  · simp [word,support,hi]
  have h : x i = 1 := (by decide +kernel : ∀ v : Fin 2, v ≠ 0 → v = 1) _ hi
  simp [word,support,h]

lemma support_inj : Function.Injective (support (n := n)) :=
  Function.LeftInverse.injective word_support
lemma word_inj : Function.Injective (word (n := n)) :=
  Function.LeftInverse.injective support_word

def interval (S D : Finset (Fin n)) := D.powerset.image (fun Y => S ∪ Y)

def covers (A : Finset (Finset (Fin n))) (d t : ℕ) :=
  ∀ S D : Finset (Fin n), Disjoint S D → D.card = d → t ≤ (A ∩ interval S D).card

lemma support_face (D : Finset (Fin n)) (x : Word n 2) :
    (face D x).image support = interval (support x \ D) D := by
  ext A
  constructor
  · intro ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have he : support y \ D = support x \ D := by
      ext i
      by_cases hi : i ∈ D
      · simp [hi]
      simp [support,hi,onFace.mp hy i hi]
    exact mem_image.mpr ⟨support y ∩ D,mem_powerset.mpr inter_subset_right,by
      rw [← he,sdiff_union_inter]⟩
  intro ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨word _,onFace.mpr (fun i hi => ?_),support_word _⟩
  have hn : i ∉ Y := fun h => hi (mem_powerset.mp hy h)
  have he := congrFun (word_support x) i
  simpa [word,hi,hn] using he

lemma cover_iff (T : Finset (Word n 2)) :
    vertexHits T d t ↔ covers (T.image support) d t := by
  constructor
  · intro h S D hsd hd
    have he := h D hd (word S)
    rw [← card_image_of_injective _ support_inj,image_inter _ _ support_inj,
      support_face,support_word,sdiff_eq_self_of_disjoint hsd] at he
    exact he
  intro h D hd x
  have he := h (support x \ D) D disjoint_sdiff.symm hd
  rwa [← support_face,← image_inter _ _ support_inj,card_image_of_injective _ support_inj] at he

def g (n d t : ℕ) := density 2 n d 0 t

theorem minimum {p : ℝ} (hn : d ≤ n) (ht : t ≤ 2^d) :
    g n d t ≤ p ↔ ∃ A : Finset (Finset (Fin n)), covers A d t ∧
      (A.card:ℝ) ≤ p*(2:ℝ)^n := by
  rw [g,density_bound hn (Nat.zero_le _) (by rwa [num_zero]),affordable_zero,Nat.cast_ofNat]
  constructor
  · rintro ⟨S,hs,hc⟩
    exact ⟨S.image support,(cover_iff S).mp hs,by rwa [card_image_of_injective _ support_inj]⟩
  rintro ⟨A,ha,hc⟩
  refine ⟨A.image word,(cover_iff _).mpr ?_,by rwa [card_image_of_injective _ word_inj]⟩
  simpa [image_image,Function.comp_def] using ha

theorem asymptotic (n d t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 0 < d i ∧ d i ≤ n i ∧ 0 < t i ∧ t i ≤ 2^(d i))
    (ht : Tendsto (fun i => (t i:ℝ)/(d i:ℝ)^2) atTop atTop) :
    Tendsto (fun i => g (n i) (d i) (t i) / ((t i:ℝ)/2^(d i))) atTop (𝓝 1) := by
  have hh := sharp_limit (le_refl 2) n d (fun _ => 0) t
    (by simpa only [num_zero] using h) ht
  simpa only [g,quotient,frac_zero,Nat.cast_ofNat] using hh

theorem unrestricted :
    ∃ C : ℝ, 0 < C ∧ ∀ n d t : ℕ, d ≤ n → 1 ≤ t → t ≤ 2^d →
      (t:ℝ)/2^d ≤ g n d t ∧ g n d t ≤ C*((t:ℝ)+(d:ℝ)^2)/2^d := by
  obtain ⟨C,hC,h⟩ := all_cube (le_refl 2)
  refine ⟨max C 1,lt_of_lt_of_le hC (le_max_left ..),fun n d t hn ht hu => ?_⟩
  by_cases hd : 0 < d
  · obtain ⟨lo,hi⟩ := h n d 0 t hd hn ht (by rwa [num_zero])
    constructor
    · simpa only [g,num_zero,Nat.cast_pow,Nat.cast_ofNat] using lo
    apply le_trans (b := C * ((t:ℝ)+d^2)/2^d)
    · simpa only [g,num_zero,Nat.cast_pow,Nat.cast_ofNat] using hi
    gcongr
    exact le_max_left ..
  have : d = 0 := by omega
  subst d
  rw [pow_zero] at hu
  have : t = 1 := by omega
  subst t
  have ho : 1 ≤ number 2 0 0 := by simp [number]
  have lo := density_ge hn (le_refl _) ho
  have hi := (density_bound hn (le_refl _) ho).mpr (full (Fin n) ho)
  constructor
  · simpa [number,g] using lo
  · simpa [g] using hi.trans (le_max_right C 1)

end Cube.Boolean

namespace Cube
variable {q n d l t : ℕ} [NeZero q]

theorem density_diag (hl : l ≤ d) (ht : t ≤ number q d l) :
    density q d d l t = (t:ℝ) / number q d l := by
  refine le_antisymm ((density_bound (le_refl _) hl ht).mpr ?_)
    (density_ge (le_refl _) hl ht)
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr (show t ≤ (layer (Fin d) q l).card by
    rwa [layer_card,Fintype.card_fin])
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  refine ⟨S,hs,?_,?_⟩
  · intro D hd x
    have he : D = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hd])
    rw [he,show row univ x l = layer (Fin d) q l from by simp [row],inter_eq_left.mpr hs,hc]
  · have hp : (0:ℝ) < number q d l := by exact_mod_cast number_pos hl
    rw [hc,layer_card,Fintype.card_fin,div_mul_cancel₀ _ hp.ne']

theorem density_full (hn : d ≤ n) (hl : l ≤ d) :
    density q n d l (number q d l) = 1 := by
  have hp : (0:ℝ) < number q d l := by exact_mod_cast number_pos hl
  refine le_antisymm ((density_bound hn hl (le_refl _)).mpr (full _ (le_refl _))) ?_
  simpa only [div_self hp.ne'] using density_ge hn hl (le_refl (number q d l))

end Cube
