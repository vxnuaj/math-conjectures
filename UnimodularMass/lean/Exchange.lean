import FourCopies

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Four
variable {r n : ℕ}
def av (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (g : FourVec n → ℝ) := ∑ v ∈ pool A l u b, g v * weight p a v

def rev (q : FourVec n) : FourVec n := (q.1.swap,q.2.swap)
def flip (q : FourVec n) := q.swap
def cross (q : FourVec n) : FourVec n := ((q.1.1,q.2.1),(q.1.2,q.2.2))
def alt (q : FourVec n) : FourVec n := ((q.1.1,q.2.2),(q.2.1,q.1.2))

theorem avPerm (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (g : FourVec n → ℝ) (f : FourVec n → FourVec n)
    (mem : ∀ q, q ∈ pool A l u b → f q ∈ pool A l u b)
    (inv : ∀ q, f (f q) = q) (wt : ∀ q, weight p a (f q) = weight p a q) :
    av A p l u b a g = av A p l u b a (fun q => g (f q)) := by
  symm
  apply sum_bij' (fun q _ => f q) (fun q _ => f q) mem mem
    (fun q _ => inv q) (fun q _ => inv q)
  intro q _
  rw [wt]


theorem Wsplit (p : Fin n → Law) (a : Param n) (q : Pair n) :
    W p a q = tilt p a q.1 * tilt p a q.2 := Wtilt _ _ _ _

theorem avrev (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (g : FourVec n → ℝ) :
    av A p l u b a g = av A p l u b a (fun q => g (rev q)) := by
  apply avPerm
  · intro q h
    simp only [pool,mem_filter,pairs,mem_product,rev,merge,Prod.fst_swap,Prod.snd_swap] at *
    exact ⟨by tauto, by convert h.2 using 2; abel⟩
  · intro q; rfl
  · intro q
    simp only [weight,rev,Prod.fst_swap,Prod.snd_swap,Wsplit]
    ring

theorem avflip (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (g : FourVec n → ℝ) :
    av A p l u b a g = av A p l u b a (fun q => g (flip q)) := by
  apply avPerm
  · intro q h
    simp only [pool,mem_filter,pairs,mem_product,flip,merge,Prod.fst_swap,Prod.snd_swap] at *
    exact ⟨by tauto, by convert h.2 using 2; abel⟩
  · intro q; rfl
  · intro q
    simp only [weight,flip,Prod.fst_swap,Prod.snd_swap,Wsplit]
    ring

theorem avcross (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (g : FourVec n → ℝ) :
    av A p l u b a g = av A p l u b a (fun q => g (cross q)) := by
  apply avPerm
  · intro q h
    simp only [pool,mem_filter,pairs,mem_product,cross,merge] at *
    exact ⟨by tauto, by convert h.2 using 2; abel⟩
  · intro q; rfl
  · intro q
    simp only [weight,cross,Wsplit]
    ring

theorem avalt (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (g : FourVec n → ℝ) :
    av A p l u b a g = av A p l u b a (fun q => g (alt q)) := by
  apply avPerm
  · intro q h
    simp only [pool,mem_filter,pairs,mem_product,alt,merge] at *
    exact ⟨by tauto, by convert h.2 using 2; abel⟩
  · intro q; rfl
  · intro q
    simp only [weight,alt,Wsplit]
    ring

theorem cloneBox {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u) :
    SupportBox (clone p) (pack (l,l)) (pack (u,u)) := by
  constructor <;> intro j <;> simp only [clone,pack,joinVec,Function.comp_apply] <;>
    cases finSumFinEquiv.symm j <;> first | exact h.site _ | exact h.outside _

end Mass.Four
namespace Mass.SupportBox
variable {r n : ℕ} {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h
theorem varianceFromCenter (tu : A.IsTotallyUnimodular)
    (pos : 0 < ∑ q ∈ halves A l u b, W p a q)
    (i : Fin n)
    (ct : ∑ q ∈ halves A l u b, Trunc.x (p i) (q.1 i) * W p a q = 0) :
    ∑ q ∈ halves A l u b, Trunc.x (p i) (q.1 i)^2 * W p a q ≤
      (p i).variance * ∑ q ∈ halves A l u b, W p a q := by
  let Z := ∑ q ∈ halves A l u b, W p a q
  have hp : 0 < Z := pos
  let f := marginal A p l u b a i
  let s := Icc (l i) (u i)
  have norm : ∑ k ∈ s, f k = Z := by
    simpa only [one_mul] using marginalSum A p l u b a i (fun _ => 1)
  have one : ∑ k ∈ s, f k / Z = ∑ k ∈ s, (p i).p k := by
    rw [← sum_div,norm,div_self hp.ne',h.coord]
  have fm : ∑ k ∈ s, Trunc.x (p i) k * (f k / Z) = 0 := by
    simp only [← mul_div_assoc,← sum_div,f,s,marginalSum,ct,zero_div]
  have gm := (Trunc.centered (p i)).tsum_eq
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [Trunc.m1,h.outside i k hk])] at gm
  have cmp := centeredCross s _ _ (p i).mean one fm gm (fun mean =>
    tiltedComparison (tagTU tu i) (taggedSite h a i) (target b) (direction r) (-log Z) 0
      s _ _ (h.positive i) (by
        intro k _
        rw [show f k = _ from marginalCount A p l u b a i k,zero_mul,add_zero,
          exp_neg,exp_log hp]
        ring) one mean)
  have v : (p i).variance = ∑ k ∈ s, ((k:ℝ) - (p i).mean)^2 * (p i).p k :=
    tsum_eq_sum fun k hk => by simp [h.outside i k hk]
  simp only [← mul_div_assoc,← sum_div,← v] at cmp
  rw [← marginalSum A p l u b a i (fun k => Trunc.x (p i) k ^ 2)]
  exact (div_le_iff₀ hp).mp cmp
end Mass.SupportBox
