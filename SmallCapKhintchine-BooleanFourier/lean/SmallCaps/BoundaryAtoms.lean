import SmallCaps.BoundaryMerge

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-- The surviving candidates consist of j copies of n. -/
def Atom (j n : ℕ) := 2 ≤ n ∧ (j ≤ 1 ∨ n=2 ∧ j ≤ 3 ∨ n=3 ∧ j ≤ 2)

def reduces (h B a u : ℝ) :=
  ∃ j n : ℕ, Atom j n ∧ 1 ≤ j ∧
    quoteOdd h B (j*charge n) (j*response n) ≤ quoteOdd h B a u

theorem reduces.use (hj : 1 ≤ j) (he : Atom j n) (h B : ℝ) :
    reduces h B (j*charge n) (j*response n) := ⟨j,n,he,hj,le_rfl⟩

theorem reduces.mono (he : reduces h B a u) (hh : quoteOdd h B a u ≤ quoteOdd h B b v) :
    reduces h B b v := by
  obtain ⟨j,n,hj,hp,hc⟩ := he
  exact ⟨j,n,hj,hp,hc.trans hh⟩

theorem atom_small (he : Atom j n) (hn : n=2 ∨ n=3) (h : ℝ) (hb : 0 ≤ B) :
    reduces h B ((j+1:ℝ)*charge n) ((j+1:ℝ)*response n) := by
  by_cases hp : Atom (j+1) n
  · simpa only [Nat.cast_add,Nat.cast_one] using reduces.use (by omega : 1 ≤ j+1) hp h B
  unfold Atom at he hp
  rcases hn with rfl|rfl
  · have he' : j=3 := by omega
    subst j
    have ht : Merge (3*charge 2) (3*response 2) (charge 2) (response 2)
        (charge 3) (response 3) := by
      constructor <;> norm_num [charge,response,leverage]
    rcases ht.cost h hb with hl|hl
    · refine ⟨3,2,by unfold Atom; omega,by decide,?_⟩
      push_cast
      convert hl using 2 <;> ring
    refine ⟨1,3,by unfold Atom; omega,by decide,?_⟩
    push_cast
    convert hl using 2 <;> ring
  have he' : j=2 := by omega
  subst j
  have ht : Merge (2*charge 3) (2*response 3) (charge 3) (response 3)
      (charge 4) (response 4) := by
    constructor <;> norm_num [charge,response,leverage]
  rcases ht.cost h hb with hl|hl
  · refine ⟨2,3,by unfold Atom; omega,by decide,?_⟩
    push_cast
    convert hl using 2 <;> ring
  refine ⟨1,4,by unfold Atom; omega,by decide,?_⟩
  push_cast
  convert hl using 2 <;> ring

theorem pair_sorted (hn : 2 ≤ n) (hm : 2 ≤ m) (he : m ≤ n)
    (hl : m ≠ n ∨ 4 ≤ n) (h : ℝ) (hb : 0 ≤ B) :
    ∃ k, 2 ≤ k ∧ quoteOdd h B (charge k) (response k) ≤
      quoteOdd h B (charge n+charge m) (response n+response m) := by
  have ht : ∃ k, n ≤ k ∧ Merge (charge n) (response n) (charge m) (response m)
      (charge k) (response k) := by
    rcases lt_or_ge n 5 with he'|he'
    · have hc : n=3 ∧ m=2 ∨ n=4 := by omega
      rcases hc with ⟨rfl,rfl⟩|rfl
      · exact ⟨4,by decide,by constructor <;> norm_num [charge,response,leverage]⟩
      refine ⟨5,by decide,?_⟩
      interval_cases m <;> constructor <;> norm_num [charge,response,leverage]
    exact merge_large he' hm he
  obtain ⟨k,hk,ht⟩ := ht
  exact (ht.cost h hb).elim (fun H => ⟨n,hn,H⟩) (fun H => ⟨k,hn.trans hk,H⟩)


theorem atom_add (he : Atom j n) (hm : 2 ≤ m) (h : ℝ) (hb : 0 ≤ B) :
    reduces h B (j*charge n+charge m) (j*response n+response m) := by
  induction j generalizing m with
  | zero =>
    simpa using reduces.use (j:=1) le_rfl (n:=m) ⟨hm,Or.inl le_rfl⟩ h B
  | succ j ih =>
    have hn := he.1
    have ha : Atom j n := by unfold Atom at *; omega
    by_cases hs : m=n ∧ (n=2 ∨ n=3)
    · obtain ⟨rfl,hc⟩ := hs
      simpa only [add_mul,one_mul] using atom_small he hc h hb
    let C := B+j*response n
    have hc : 0 ≤ C := add_nonneg hb (mul_nonneg (by positivity) (response_pos hn).le)
    obtain ⟨k,hk,hq⟩ : ∃ k, 2 ≤ k ∧ quoteOdd h C (charge k) (response k) ≤
        quoteOdd h C (charge n+charge m) (response n+response m) := by
      rcases le_total m n with ht|ht
      · exact pair_sorted hn hm ht (by omega) h hc
      rw [add_comm (charge n),add_comm (response n)]
      exact pair_sorted hm hn ht (by omega) h hc
    apply (ih ha hk).mono
    unfold quoteOdd
    unfold quoteOdd C at hq
    push_cast
    rw [show B+(j*response n+response k)=B+j*response n+response k by ring,
      show B+(((j:ℝ)+1)*response n+response m)=B+j*response n+(response n+response m) by ring]
    linarith only [hq]

end SmallCaps.Grid

