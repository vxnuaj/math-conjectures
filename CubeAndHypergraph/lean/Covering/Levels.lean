import Covering.Frames

/-! The two incidence counts use the same fibers. One can allow every
nonzero symbol at a fixed position or prescribe a single one there. -/
open Finset
noncomputable section
namespace Cube

def size (q d l h : ℕ) := d.choose h * (d-h).choose l * (q-1)^h
def links (d l h j : ℕ) := j.choose h * (d-h).choose l

variable {I : Type} [Fintype I] [DecidableEq I] {q l h : ℕ} [NeZero q]
    {P A : Cell I q} {D C F B : Finset I} {x : I → Fin q}

lemma bottom_read (hi : i ∈ bottom P) : read P i ≠ 0 := by
  intro e
  apply (fixed.mp hi).1
  rw [← some_read (mem_sdiff.mp hi).2,e]

def makeCell (D C B : Finset I) (x : I → Fin q) (y : ↥C → Fin q) : Cell I q :=
  fun i => if hi : i ∈ C then some (y ⟨i,hi⟩) else if i ∈ B then none
    else if i ∈ D then some 0 else some (x i)

omit [Fintype I] in
lemma make_read (D C B : Finset I) (x : I → Fin q) (y : ↥C → Fin q) (i : ↥C) :
    read (makeCell D C B x y) i.val = y i := by simp [read,makeCell,i.property]

lemma make_spec (x : I → Fin q) (hc : C ⊆ D) (hb : B ⊆ D \ C) (y : ↥C → Fin q)
    (hy : ∀ i, y i ≠ 0) :
    makeCell D C B x y ∈ row D x B.card ∧ D ∩ bottom (makeCell D C B x y) = C ∧
      stars (makeCell D C B x y) = B := by
  have e : stars (makeCell D C B x y) = B := by
    ext i
    by_cases h : i ∈ C
    · have hn : i ∉ B := fun he => (mem_sdiff.mp (hb he)).2 h
      simp [makeCell,h,hn]
    by_cases hi : i ∈ B <;> by_cases hd : i ∈ D <;> simp [makeCell,h,hi,hd]
  refine ⟨mem_row.mpr ⟨by rw [e],fun i hi => ?_⟩,?_,e⟩
  · have hn : i ∉ B := fun he => hi (mem_sdiff.mp (hb he)).1
    simp [makeCell,hi,mt (@hc i) hi,hn]
  ext i
  by_cases h : i ∈ C
  · simp [makeCell,h,hc h,hy]
  by_cases hi : i ∈ B <;> by_cases hd : i ∈ D <;> simp [makeCell,h,hi,hd]

lemma make_back (ha : A ∈ row D x l) :
    makeCell D (D ∩ bottom A) (stars A) x (fun i => read A i.val) = A := by
  funext i
  by_cases hd : i ∈ D
  · by_cases hb : i ∈ bottom A
    · simp [makeCell,hd,hb,some_read (mem_sdiff.mp hb).2]
    by_cases hs : i ∈ stars A
    · simp [makeCell,hd,hb,hs,star.mp hs]
    have hz : A i = some 0 := by
      by_contra hn; exact hb (mem_sdiff.mpr ⟨active.mpr hn,hs⟩)
    simp [makeCell,hd,hb,hs,hz]
  have hn : i ∉ stars A := fun hi => hd (stars_sub ha hi)
  simp [makeCell,hd,hn,(mem_row.mp ha).2 i hd]

set_option maxHeartbeats 800000 in
lemma class_card (R : Finset (Cell I q)) (Y : I → Finset (Fin q)) {r : ℕ}
    (hf : F ⊆ D) (hy : ∀ i ∈ F, 0 ∉ Y i ∧ (Y i).card = r)
    (hs : ∀ A, A ∈ R ↔ A ∈ part D x l h ∧ D ∩ bottom A ⊆ F ∧
      ∀ i ∈ D ∩ bottom A, read A i ∈ Y i) :
    R.card = F.card.choose h * ((D.card-h).choose l * r^h) := by
  have ht : Set.MapsTo (fun A => D ∩ bottom A) (R : Set (Cell I q)) ↑(F.powersetCard h) :=
    fun A ha => mem_powersetCard.mpr ⟨((hs A).mp ha).2.1,(mem_part.mp ((hs A).mp ha).1).2⟩
  rw [card_eq_sum_card_fiberwise ht,← card_powersetCard]
  apply sum_const_nat
  intro C hc
  obtain ⟨hcf,hc'⟩ := mem_powersetCard.mp hc
  have hd := hcf.trans hf
  let T := R.filter (fun A => D ∩ bottom A = C)
  have ht' : Set.MapsTo stars (T : Set (Cell I q)) ↑((D \ C).powersetCard l) := by
    intro A ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have hh := (mem_part.mp ((hs A).mp ha).1).1
    refine mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr ⟨stars_sub hh hi,?_⟩,(mem_row.mp hh).1⟩
    rw [← he]
    exact fun hi' => (mem_sdiff.mp (mem_inter.mp hi').2).2 hi
  rw [card_eq_sum_card_fiberwise ht',← hc',← card_sdiff_of_subset hd,← card_powersetCard]
  apply sum_const_nat
  intro B hb
  obtain ⟨hb,hb'⟩ := mem_powersetCard.mp hb
  have ey : r^C.card = (univ : Finset ((i : ↥C) → ↥(Y i.val))).card := by
    rw [card_univ,Fintype.card_pi]
    simp_rw [Fintype.card_coe]
    rw [prod_congr rfl (g := fun _ => r) (fun i _ => (hy _ (hcf i.property)).2),
      prod_const,card_univ,Fintype.card_coe]
  rw [ey]
  symm
  apply card_bij (fun y _ => makeCell D C B x fun i => (y i).val)
  · intro y _
    have hh := make_spec x hd hb (fun i => (y i).val) fun i he =>
      (hy _ (hcf i.property)).1 (he ▸ (y i).property)
    rw [hb'] at hh
    obtain ⟨hh,he,he'⟩ := hh
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(hs _).mpr ⟨mem_part.mpr ⟨hh,?_⟩,?_,?_⟩,he⟩,he'⟩
    · rw [level,he,hc']
    · rwa [he]
    rw [he]; intro i hi
    rw [make_read D C B x _ ⟨i,hi⟩]
    exact (y ⟨i,hi⟩).property
  · intro y _ z _ he
    funext i
    apply Subtype.ext
    simpa only [make_read] using congrArg (fun P => read P i.val) he
  intro A ha
  obtain ⟨ha,he'⟩ := mem_filter.mp ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨hap,_,ha'⟩ := (hs A).mp ha
  subst C; subst B
  exact ⟨fun i => ⟨_,ha' _ i.property⟩,mem_univ _,make_back (mem_part.mp hap).1⟩

theorem part_card (D : Finset I) (x : I → Fin q) (l h : ℕ) :
    (part D x l h).card = size q D.card l h := by
  rw [size,mul_assoc]
  apply class_card _ (fun _ => univ.erase 0) (Subset.rfl : D ⊆ D) _ (x := x) (h := h) (l := l)
  · intro A
    exact ⟨fun ha => ⟨ha,inter_subset_left,fun i hi => mem_erase.mpr
      ⟨bottom_read (mem_inter.mp hi).2,mem_univ _⟩⟩,And.left⟩
  intro i _
  simp [card_erase_of_mem]

theorem links_card (hp : P ∈ row D x l) (h : ℕ) :
    ((part D x l h).filter (fun A => P ∈ cont D A l)).card = links D.card l h (level D P) := by
  have hh : ∀ i ∈ D ∩ bottom P, 0 ∉ ({read P i} : Finset (Fin q)) ∧
      ({read P i} : Finset (Fin q)).card = 1 :=
    fun _ hi => ⟨by simpa using (bottom_read (mem_inter.mp hi).2).symm,card_singleton _⟩
  rw [class_card _ _ inter_subset_left hh (x := x) (h := h) (l := l),one_pow,mul_one]
  · rfl
  intro A
  rw [mem_filter,and_congr_right_iff]
  intro ha
  rw [cont_iff (mem_part.mp ha).1 hp]
  constructor
  · intro he
    refine ⟨fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,?_⟩,fun i hi => ?_⟩
    · rw [fixed,he i hi]; exact fixed.mp (mem_inter.mp hi).2
    simp [read,he i hi]
  rintro ⟨hs,he⟩ i hi
  rw [← some_read (mem_sdiff.mp (mem_inter.mp hi).2).2,mem_singleton.mp (he i hi),
    some_read (mem_sdiff.mp (mem_inter.mp (hs hi)).2).2]

end Cube
