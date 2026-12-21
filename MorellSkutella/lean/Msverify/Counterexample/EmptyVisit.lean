/- Empty visits in asymmetric two-sided copies of the complemented gadget.
The local model and the scope of the count restriction are in EmptyVisit.md. -/
import Msverify.Question

namespace Msverify.EmptyVisit

/-- The demand d has its long arc on this side and its short arc on the
opposite side. Its fractional long load is l. The middle and visit loads
on this side are f and v. All quantities are normalized by the largest demand. -/
structure Side where
  d : ℝ
  l : ℝ
  f : ℝ
  v : ℝ
  hd : 0 < d
  hu : d ≤ 1
  hl : 0 ≤ l
  hld : l ≤ d
  hf : 0 ≤ f
  hv : 0 ≤ v

namespace Side

def cross (p : Side) := p.l + p.f
def stem (p : Side) := p.cross + p.v
def start (p q : Side) := p.stem + (q.d - q.l)

/-- For an empty pair of visits, x is the long load on p, y the long
load on q, and z the middle load on p. Check all seven arcs on p. -/
def safe (p q : Side) (x y z : ℝ) : Prop :=
  |x + z + (q.d - y) - p.start q| ≤ 1 ∧
  |(q.d - y) - (q.d - q.l)| ≤ 1 ∧
  |x + z - p.stem| ≤ 1 ∧
  |x + z - p.cross| ≤ 1 ∧
  |x - p.l| ≤ 1 ∧
  |z - p.f| ≤ 1 ∧
  |0 - p.v| ≤ 1

def oriented (p q : Side) (M : ℝ) : Prop :=
  ∃ x y : ℝ, (x = 0 ∨ x = p.d) ∧ (y = 0 ∨ y = q.d) ∧
    p.safe q x y M ∧ q.safe p y x 0

def fits (p q : Side) (M : ℝ) : Prop := p.oriented q M ∨ q.oriented p M

def tight (p q : Side) (M : ℝ) : Prop :=
  1 + M < p.start q ∧ 1 < p.stem ∧ p.cross < p.d + M - 1

variable {p q : Side} {M : ℝ}

private theorem safe_of_rows {x y z : ℝ} (hx : x = 0 ∨ x = p.d) (hy : y = 0 ∨ y = q.d)
    (hf : p.f ≤ 1) (hv : p.v ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h₁ : x + z + (q.d - y) - p.start q ≤ 1)
    (h₂ : p.start q - (x + z + (q.d - y)) ≤ 1)
    (h₃ : x + z - p.cross ≤ 1) (h₄ : p.stem - (x + z) ≤ 1) :
    p.safe q x y z := by
  have hp : p.cross ≤ p.stem := le_add_of_nonneg_right p.hv
  have bounds {r : Side} {w : ℝ} (hw : w = 0 ∨ w = r.d) :
      0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ r.l ∧ r.l ≤ 1 := by
    rcases hw with rfl|rfl <;> exact ⟨by linarith [r.hd],by linarith [r.hu],r.hl,r.hld.trans r.hu⟩
  obtain ⟨hx₀,hx₁,hl₀,hl₁⟩ := bounds hx
  obtain ⟨hy₀,hy₁,hm₀,hm₁⟩ := bounds hy
  unfold safe
  simp only [abs_le]
  split_ands <;> linarith [p.hf,p.hv,hz.1,hz.2]

private theorem impossible (ht : p.tight q M) (hu : q.tight p M) :
    ¬ p.oriented q M := by
  rintro ⟨x,y,hx,hy,ha,hb⟩
  rcases hx with rfl|rfl
  · rcases hy with rfl|rfl
    · linarith [(abs_le.mp hb.2.2.1).1,hu.2.1]
    · linarith [(abs_le.mp ha.1).1,ht.1]
  · linarith [(abs_le.mp ha.2.2.2.1).2,ht.2.2]

private theorem start_large (hM : p.f + q.f = M) (hm : M ≤ 1)
    (hv : p.v + q.v ≤ 1) (h : ¬ p.fits q M) : 1 + M < p.start q := by
  by_contra! he
  apply h
  by_cases ht : q.stem ≤ 1 + q.d
  · refine Or.inl ⟨0,q.d,Or.inl rfl,Or.inr rfl,?_,?_⟩ <;>
      apply safe_of_rows (by first | exact Or.inl rfl | exact Or.inr rfl)
        (by first | exact Or.inl rfl | exact Or.inr rfl) <;>
      simp only [start,stem,cross] at * <;> (try constructor) <;>
      linarith [p.hd,p.hu,p.hl,p.hld,p.hf,p.hv,q.hd,q.hu,q.hl,q.hld,q.hf,q.hv]
  right
  by_cases ha : q.start p ≤ 1 + q.d + M
  · refine ⟨q.d,p.d,Or.inr rfl,Or.inr rfl,?_,?_⟩ <;>
      apply safe_of_rows (Or.inr rfl) (Or.inr rfl) <;>
      simp only [start,stem,cross] at * <;> (try constructor) <;>
      linarith [p.hd,p.hu,p.hl,p.hld,p.hf,p.hv,q.hd,q.hu,q.hl,q.hld,q.hf,q.hv]
  · refine ⟨q.d,0,Or.inr rfl,Or.inl rfl,?_,?_⟩ <;>
      apply safe_of_rows (by first | exact Or.inl rfl | exact Or.inr rfl)
        (by first | exact Or.inl rfl | exact Or.inr rfl) <;>
      simp only [start,stem,cross] at * <;> (try constructor) <;>
      linarith [p.hd,p.hu,p.hl,p.hld,p.hf,p.hv,q.hd,q.hu,q.hl,q.hld,q.hf,q.hv]

private theorem cross_small (hM : p.f + q.f = M) (hm : M ≤ 1)
    (hv : p.v + q.v ≤ 1) (h : ¬ p.fits q M) : p.cross < p.d + M - 1 := by
  have hp := start_large hM hm hv h
  have hq := start_large (p := q) (q := p) ((add_comm _ _).trans hM) hm
    ((add_comm _ _).trans_le hv) (fun h' => h (Or.symm h'))
  by_contra! hc
  apply h
  refine Or.inl ⟨p.d,q.d,Or.inr rfl,Or.inr rfl,?_,?_⟩ <;>
    apply safe_of_rows (Or.inr rfl) (Or.inr rfl) <;>
    simp only [start,stem,cross] at * <;> (try constructor) <;>
      linarith [p.hd,p.hu,p.hl,p.hld,p.hf,p.hv,q.hd,q.hu,q.hl,q.hld,q.hf,q.hv]

private theorem both_tight (hM : p.f + q.f = M) (hm : M ≤ 1)
    (hv : p.v + q.v ≤ 1) (h : ¬ p.fits q M) : p.tight q M := by
  have hp := start_large hM hm hv h
  have hq := start_large (p := q) (q := p) ((add_comm _ _).trans hM) hm
    ((add_comm _ _).trans_le hv) (fun h' => h (Or.symm h'))
  have hc := cross_small (p := q) (q := p) ((add_comm _ _).trans hM) hm
    ((add_comm _ _).trans_le hv) (fun h' => h (Or.symm h'))
  refine ⟨hp,?_,cross_small hM hm hv h⟩
  · by_contra! ht
    apply h
    refine Or.inr ⟨0,0,Or.inl rfl,Or.inl rfl,?_,?_⟩ <;>
      apply safe_of_rows (Or.inl rfl) (Or.inl rfl) <;>
      simp only [start,stem,cross] at * <;> (try constructor) <;>
      linarith [p.hd,p.hu,p.hl,p.hld,p.hf,p.hv,q.hd,q.hu,q.hl,q.hld,q.hf,q.hv]

/-- Exact condition for failure of all eight local choices when no
visitor is sent and the two fractional visits sum to at most one. -/
theorem criterion (hM : p.f + q.f = M) (hm : M ≤ 1) (hv : p.v + q.v ≤ 1) :
    ¬ p.fits q M ↔ p.tight q M ∧ q.tight p M := by
  constructor
  · intro h
    exact ⟨both_tight hM hm hv h, both_tight ((add_comm _ _).trans hM) hm
      ((add_comm _ _).trans_le hv) (fun h' => h (Or.symm h'))⟩
  · rintro ⟨hp,hq⟩ (ho|ho)
    · exact impossible hp hq ho
    · exact impossible hq hp ho

theorem visit_floor (hM : p.f + q.f = M) (hm : M ≤ 1) (h : ¬ p.fits q M) :
    (2 : ℝ) / 3 < p.v + q.v := by
  by_cases hv : p.v + q.v ≤ 1
  · obtain ⟨⟨hp,ht,hc⟩,⟨hq,hu,hd⟩⟩ := (criterion hM hm hv).mp h
    simp only [start,stem,cross] at *
    have ha : M < p.v + q.v := by linarith [p.hu,q.hu]
    have hb : 2 - 2*M < p.v + q.v := by linarith [p.hu,q.hu]
    linarith
  · linarith

/-- Normalized four-copy input. -/
noncomputable def strictSide : Side := ⟨1,10/32,11/32,12/32,by norm_num,by norm_num,
  by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Normalized three-copy input. -/
noncomputable def equalitySide : Side := ⟨1,1/3,1/3,1/3,by norm_num,by norm_num,
  by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem strict_test : ¬ strictSide.fits strictSide (22/32) := by
  apply (criterion (by norm_num [strictSide]) (by norm_num) (by norm_num [strictSide])).mpr
  norm_num [tight,start,stem,cross,strictSide]

theorem equality_test : equalitySide.fits equalitySide (2/3) := by
  refine Or.inl ⟨0,0,Or.inl rfl,Or.inl rfl,?_,?_⟩ <;>
    norm_num [safe,start,stem,cross,equalitySide]

end Side

/-- A count restriction for the pigeonhole construction only. There
are three distinct local demands per copy and m central demands. -/
theorem count_floor {n m : ℕ} (p q : Fin n → Side) (z : Fin m → ℝ)
    (hm : ∀ i, (p i).f + (q i).f ≤ 1) (hz : ∀ j, z j ≤ 1)
    (he : ∑ i, ((p i).v + (q i).v) = ∑ j, z j)
    (h : ∀ i, ¬ (p i).fits (q i) ((p i).f + (q i).f)) (hc : m < n) :
    4 ≤ n ∧ 3 ≤ m ∧ 15 ≤ 3*n + m := by
  have hsum : ∑ _ : Fin n, (2 : ℝ) / 3 < ∑ i, ((p i).v + (q i).v) := by
    have hn : 0 < n := by omega
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0,hn⟩,Finset.mem_univ _⟩
      (fun i _ => Side.visit_floor rfl (hm i) (h i))
  rw [he] at hsum
  have hu := hsum.trans_le (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hz j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  have hlt : 2 * n < 3 * m := by
    exact_mod_cast (show 2 * (n:ℝ) < 3 * (m:ℝ) by linarith)
  omega

end Msverify.EmptyVisit
