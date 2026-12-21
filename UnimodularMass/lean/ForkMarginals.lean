import ForkPairs

/-! Identify the split marginals of the quota law with the shared-offset
law. This does not identify the joint law of all splits. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ} {q : Finset I → ℝ}

def sample (e : Fork I) (y : I → ℤ) := (read y (e.1 ∪ e.2),read y e.1)

def common (z : I → ℝ) (e : Fork I) :=
  observe (value z (e.1 ∪ e.2)) (value z e.1)

omit [Fintype I] in
theorem pairDecode (d : Disjoint U V) (z : I → ℝ) (X : Finset I) :
    pairBits (value z (U ∪ V)) (value z U) (sample (U,V) (decode z X)) = halves z U V X := by
  simp only [pairBits,sample,value_union d,read_union d,add_sub_cancel_left,halves,state]

theorem stateMean (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i) (A : Finset I) :
    ∑ X ∈ assigned tag z d F, q X * (state z X A:ℝ) = frac (value z A) := by
  simp only [state,Int.cast_sub,mul_sub,sum_sub_distrib,← sum_mul,hq.norm,one_mul,
    nodeMean hq e A,frac]

theorem keeps (hw : Cuts S w) (t : Tree univ F) (h : exactOn S w z univ F)
    (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i)
    (k : Fork I) (a : k ∈ F) :
    push (assigned tag z d F) q (sample k ∘ decode z) = push S w (common z k) := by
  obtain ⟨U,V⟩ := k
  obtain ⟨u,v,p,c,_⟩ := t.children a
  dsimp only at *
  let y := value z (U ∪ V)
  let x := value z U
  have sub : y-x = value z V := by rw [show y = value z _ from rfl,value_union c]; exact add_sub_cancel_left _ _
  have δ : delta y x = carry z U V := by rw [delta,sub]; rfl
  have e₁ : pairBits y x ∘ sample (U,V) ∘ decode z = halves z U V :=
    funext (pairDecode c z)
  apply recover hq y x
  rw [e₁]
  have hm := stepMean hw.law (h _ p) (h _ u)
  apply sameThree (c := delta y x) (δ.symm ▸ carryTwo c z) hq hw.law
  · intro X hX
    have g := (mem_paths.mp (mem_filter.mp hX).1).2.2
    rw [δ,mem_choices,divides c]
    exact ⟨⟨g _ u,g _ v⟩,g _ p⟩
  · exact fun s hs => step_mem _ _ (hw.range s hs)
  · exact (stateMean hq e U).trans hm.1.symm
  · exact (stateMean hq e V).trans ((congrArg frac sub.symm).trans hm.2.1.symm)

end Mass.Hierarchy
