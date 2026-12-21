/- Splitting assigned visits between the two sides of a complemented copy.
   See VisitSplit.md. -/
import Msverify.Counterexample.VisitAlign

namespace Msverify.VisitSplit
open EmptyVisit (Side)
variable {p q : Side} {M r s : ℝ}

theorem empty (hM : p.f+q.f = M) (hm : M ≤ 1) (h : p.v + q.v ≤ 2/3) :
    Fits p q M 0 0 := by
  have hf : p.fits q M := by_contra fun hn => (Side.visit_floor hM hm hn).not_ge h
  rcases hf with ⟨x,y,hx,hy,hp,hq⟩ | ⟨y,x,hy,hx,hq,hp⟩
  · refine ⟨x,y,M,hx,hy,.inr rfl,?_,?_⟩
    · simpa [Safe,Side.safe] using hp
    simpa [Safe,Side.safe] using hq
  refine ⟨x,y,0,hx,hy,.inl rfl,?_,?_⟩
  · simpa [Safe,Side.safe] using hp
  simpa [Safe,Side.safe] using hq

def less (p : Side) (r : ℝ) (hr : r ≤ p.v) : Side :=
  {p with v := p.v-r, hv := sub_nonneg.mpr hr}

def flip (p q : Side) (r : ℝ) (hr : p.v ≤ r) : Side where
  d := p.d
  l := p.d-p.l
  f := q.f
  v := r-p.v
  hd := p.hd
  hu := p.hu
  hl := sub_nonneg.mpr p.hld
  hld := sub_le_self _ p.hl
  hf := q.hf
  hv := sub_nonneg.mpr hr

theorem less_safe {x y z : ℝ} {hr : r ≤ p.v} {hs : s ≤ q.v}
    (h : Safe (less p r hr) (less q s hs) x y z 0) :
    Safe p q x y z r := by
  simp only [Safe,Side.start,Side.stem,Side.cross,less,abs_le] at h ⊢
  split_ands <;> linarith

theorem flip_safe {x y z : ℝ} {hr : p.v ≤ r} {hs : q.v ≤ s}
    (hM : p.f + q.f = M) (h : Safe (flip p q r hr) (flip q p s hs) x y z 0) :
    Safe p q (p.d-x) (q.d-y) (M-z) r := by
  simp only [Safe,Side.start,Side.stem,Side.cross,flip,abs_le] at h ⊢
  split_ands <;> linarith

theorem under (hM : p.f+q.f = M) (hm : M ≤ 1)
    (hr : r ≤ p.v) (hs : s ≤ q.v) (h : p.v+q.v-(r+s) ≤ 2/3) :
    Fits p q M r s := by
  obtain ⟨x,y,z,hx,hy,hz,hp,hq⟩ := empty (p := less p r hr) (q := less q s hs) hM hm
    (by simp only [less]; linarith)
  exact ⟨x,y,z,hx,hy,hz,less_safe hp,less_safe hq⟩

theorem overshoot (hM : p.f+q.f = M) (hm : M ≤ 1)
    (hr : p.v ≤ r) (hs : q.v ≤ s) (h : (r+s)-(p.v+q.v) ≤ 2/3) :
    Fits p q M r s := by
  obtain ⟨x,y,z,hx,hy,hz,hp,hq⟩ := empty (p := flip p q r hr) (q := flip q p s hs)
    ((add_comm _ _).trans hM) hm (by simp only [flip]; linarith)
  have other := flip_safe ((add_comm _ _).trans hM) hq
  rw [sub_sub_cancel] at other
  refine ⟨p.d-x,q.d-y,M-z,?_,?_,?_,flip_safe hM hp,?_⟩
  · rcases hx with rfl|rfl <;> simp [flip]
  · rcases hy with rfl|rfl <;> simp [flip]
  · rcases hz with rfl|rfl <;> simp
  rw [sub_sub_cancel]
  exact other

variable {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ)

def left (B : Fin m → Bool) := ∑ j ∈ S, if B j then w j else 0
def right (B : Fin m → Bool) := ∑ j ∈ S, if B j then 0 else w j

theorem total (B : Fin m → Bool) : left S w B + right S w B = ∑ j ∈ S, w j := by
  unfold left right
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

theorem singleton (hM : p.f+q.f = M) (hm : M ≤ 1)
    (hu : ∀ j, w j ≤ 1) (h : p.v + q.v ≤ ∑ j ∈ S, w j) (hS : S.card ≤ 1) :
    ∃ B, Fits p q M (left S w B) (right S w B) := by
  let Z := ∑ j ∈ S, w j
  have hZ : Z ≤ 1 := by
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := Finset.sum_le_sum fun j _ => hu j
      _ = (S.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hS
  change p.v + q.v ≤ Z at h
  have hp := p.hv
  have hq := q.hv
  rcases mixed (r := 0) (s := Z) (r' := Z) (s' := 0) hM hm
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith) with h0|h1
  · exact ⟨fun _ => false, by simpa [left,right,Z] using h0⟩
  exact ⟨fun _ => true, by simpa [left,right,Z] using h1⟩

theorem split (hM : p.f+q.f = M) (hm : M ≤ 1)
    (hu : ∀ j, w j ≤ 1) (lo : -(2/3 : ℝ) ≤ (∑ j ∈ S, w j) - (p.v+q.v))
    (hi : (∑ j ∈ S, w j) - (p.v+q.v) ≤ 2/3) :
    ∃ B, Fits p q M (left S w B) (right S w B) := by
  let Z := ∑ j ∈ S, w j
  let T := max p.v (Z-q.v)
  let choices := Finset.univ.filter fun B => left S w B ≤ T
  have ne : choices.Nonempty := by
    refine ⟨fun _ => false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa [left,T] using p.hv.trans (le_max_left p.v (Z-q.v))
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image choices (left S w) ne
  have le := (Finset.mem_filter.mp hB).2
  have hsum := total S w B
  by_cases h : right S w B ≤ q.v ∧ left S w B ≤ p.v
  · exact ⟨B,under hM hm h.2 h.1 (by linarith)⟩
  by_cases k : q.v ≤ right S w B ∧ p.v ≤ left S w B
  · exact ⟨B,overshoot hM hm k.2 k.1 (by linarith)⟩
  have hl : left S w B < p.v := by
    by_contra! ha
    have hb := lt_of_not_ge fun hh => k ⟨hh,ha⟩
    have hc := lt_of_not_ge fun hh => h ⟨hb.le,hh⟩
    exact (max_lt hc (show Z-q.v < left S w B by unfold Z; linarith)).not_ge le
  have hr : q.v < right S w B := lt_of_not_ge fun hh => h ⟨hh,hl.le⟩
  have hpos := lt_of_le_of_lt q.hv hr
  have hex : ∃ i ∈ S, 0 < (if B i then (0 : ℝ) else w i) := by
    by_contra! hall
    exact hpos.not_ge (Finset.sum_nonpos hall)
  obtain ⟨i,hiS,hwi⟩ := hex
  have hb : B i = false := by
    cases ha : B i with
    | false => rfl
    | true => simp [ha] at hwi
  have hwi' : 0 < w i := by simpa [hb] using hwi
  let C := Function.update B i true
  have delta : left S w C = left S w B + w i := by
    calc
      _ = ∑ j ∈ S, ((if B j then w j else 0) + if j = i then w i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = i
        · subst j; simp [C,hb]
        simp [C,he]
      _ = _ := by simp [Finset.sum_add_distrib,hiS,left]
  have lt : T < left S w C := by
    by_contra! ha
    have hle := hmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    linarith
  obtain ⟨hu1,hu2⟩ := max_lt_iff.mp lt
  unfold Z at hu2
  have hd := total S w C
  have hw := hu i
  rcases mixed (r := left S w B) (s := right S w B)
      (r' := left S w C) (s' := right S w C) hM hm
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith) with h0|h1
  · exact ⟨B,h0⟩
  exact ⟨C,h1⟩

theorem solution : Local := by
  intro m p q M S w hM hm _ hu err
  by_cases he : (∑ j ∈ S, w j) - (p.v + q.v) ≤ 2/3
  · exact split S w hM hm hu err.1 he
  exact singleton S w hM hm hu (by linarith) (err.2.2.resolve_left he)

end Msverify.VisitSplit
