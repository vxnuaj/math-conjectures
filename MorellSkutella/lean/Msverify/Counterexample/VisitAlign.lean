/- Align the signs of three partial sums. See VisitSplit.md. -/
import Msverify.Counterexample.VisitModel

namespace Msverify.VisitSplit

def Aligned (X Y Z : ℝ) : Prop :=
  (0 ≤ X+Z ∧ X+Z ≤ 1 ∧ 0 ≤ Y+Z ∧ Y+Z ≤ 1 ∧ 0 ≤ X+Y+Z ∧ X+Y+Z ≤ 1) ∨
  (-1 ≤ X+Z ∧ X+Z ≤ 0 ∧ -1 ≤ Y+Z ∧ Y+Z ≤ 0 ∧ -1 ≤ X+Y+Z ∧ X+Y+Z ≤ 0)

/-- Each of the three decisions has two possible errors enclosing zero
and at distance at most one. Coordinatewise nearest choices need not work. -/
theorem align {P Q R S U V : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : P+Q ≤ 1) (hy : R+S ≤ 1) (hz : U+V ≤ 1) :
    ∃ X Y Z : ℝ, (X = -P ∨ X = Q) ∧ (Y = -R ∨ Y = S) ∧
      (Z = -U ∨ Z = V) ∧ Aligned X Y Z := by
  by_cases h : V ≤ P ∧ V ≤ R
  · by_cases hl : P+R ≤ 1+V
    · exact ⟨-P,-R,V,.inl rfl,.inl rfl,.inr rfl,.inr (by split_ands <;> linarith)⟩
    exact ⟨Q,S,V,.inr rfl,.inr rfl,.inr rfl,.inl (by split_ands <;> linarith)⟩
  by_cases h' : U ≤ Q ∧ U ≤ S
  · by_cases hl : Q+S ≤ 1+U
    · exact ⟨Q,S,-U,.inr rfl,.inr rfl,.inl rfl,.inl (by split_ands <;> linarith)⟩
    exact ⟨-P,-R,-U,.inl rfl,.inl rfl,.inl rfl,.inr (by split_ands <;> linarith)⟩
  by_cases h1 : P ≤ V ∧ S + V ≤ 1
  · exact ⟨-P,S,V,.inl rfl,.inr rfl,.inr rfl,.inl (by split_ands <;> linarith)⟩
  have h2 : R ≤ V ∧ Q+V ≤ 1 := by
    push Not at h h' h1
    constructor
    · by_contra! hr'
      have pp : P < V := lt_of_not_ge (fun hp' => (h hp').not_ge hr'.le)
      linarith [h1 pp.le]
    · by_contra! hq'
      have qs : U ≤ Q := by linarith
      have ps : P ≤ V := by linarith
      linarith [h1 ps,h' qs]
  exact ⟨Q,-R,V,.inr rfl,.inl rfl,.inr rfl,.inl (by split_ands <;> linarith)⟩

open EmptyVisit (Side)

def Rows (X Y Z a b : ℝ) : Prop :=
  |X+Z| ≤ 1 ∧ |Y+Z| ≤ 1 ∧ |X+Z+a| ≤ 1 ∧ |Y+Z-b| ≤ 1 ∧
    |X+Y+Z+a| ≤ 1 ∧ |X+Y+Z-b| ≤ 1 ∧ |a| ≤ 1 ∧ |b| ≤ 1

/-- Realization in the original local test, preserving the chosen visit loads. -/
theorem realize {p q : Side} {M r s X Y Z : ℝ}
    (hM : p.f + q.f = M) (hm : M ≤ 1)
    (hx : X = -p.l ∨ X = p.d-p.l) (hy : Y = -(q.d-q.l) ∨ Y = q.l)
    (hz : Z = -p.f ∨ Z = q.f) (h : Rows X Y Z (r-p.v) (s-q.v)) :
    Fits p q M r s := by
  have hX : (X + p.l = 0 ∨ X + p.l = p.d) ∧ |X| ≤ 1 := by
    rcases hx with rfl|rfl
    · exact ⟨.inl (by ring),abs_le.mpr (by constructor <;> linarith [p.hu,p.hl,p.hld])⟩
    exact ⟨.inr (by ring),abs_le.mpr (by constructor <;> linarith [p.hu,p.hl,p.hld])⟩
  have hY : (q.l-Y = 0 ∨ q.l-Y = q.d) ∧ |Y| ≤ 1 := by
    rcases hy with rfl|rfl
    · exact ⟨.inr (by ring),abs_le.mpr (by constructor <;> linarith [q.hu,q.hl,q.hld])⟩
    exact ⟨.inl (by ring),abs_le.mpr (by constructor <;> linarith [q.hu,q.hl,q.hld])⟩
  have hZ : (Z+p.f = 0 ∨ Z+p.f = M) ∧ |Z| ≤ 1 := by
    rcases hz with rfl|rfl
    · exact ⟨.inl (by ring),abs_le.mpr (by constructor <;> linarith [p.hf,q.hf])⟩
    exact ⟨.inr (by linarith),abs_le.mpr (by constructor <;> linarith [p.hf,q.hf])⟩
  refine ⟨X+p.l,q.l-Y,Z+p.f,hX.1,hY.1,hZ.1,?_⟩
  simp only [Rows,Safe,Side.start,Side.stem,Side.cross,abs_le] at h hX hY hZ ⊢
  split_ands <;> linarith

theorem mixed {p q : Side} {M r s r' s' : ℝ} (hM : p.f+q.f = M) (hm : M ≤ 1)
    (hr : -1 ≤ r-p.v ∧ r-p.v ≤ 0) (hs : 0 ≤ s-q.v ∧ s-q.v ≤ 1)
    (hr' : 0 ≤ r'-p.v ∧ r'-p.v ≤ 1) (hs' : -1 ≤ s'-q.v ∧ s'-q.v ≤ 0) :
    Fits p q M r s ∨ Fits p q M r' s' := by
  obtain ⟨X,Y,Z,hx,hy,hz,h⟩ := align p.hl (sub_nonneg.mpr p.hld)
    (sub_nonneg.mpr q.hld) q.hl p.hf q.hf (by linarith [p.hu]) (by linarith [q.hu])
    (by linarith)
  rcases h with h|h
  · left
    apply realize hM hm hx hy hz
    simp only [Rows,abs_le]
    split_ands <;> linarith
  right
  apply realize hM hm hx hy hz
  simp only [Rows,abs_le]
  split_ands <;> linarith

end Msverify.VisitSplit
