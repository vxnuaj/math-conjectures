import RayLaw
import UniqueProduct
noncomputable section
open Finset Real Matrix
namespace Mass.Rays
open Counting

/-- The intervals in the entropy formula are bounded or rays. The empty
interval is allowed here and automatically excluded by feasibility. -/
def allowed (J : Set ℤ) :=
  (∃ l u, J = Set.Icc l u) ∨ (∃ l, J = Set.Ici l) ∨ ∃ u, J = Set.Iic u

def bracket (J : Set ℤ) (z : ℝ) := ∃ l ∈ J, ∃ u ∈ J, (l:ℝ) ≤ z ∧ z ≤ u

theorem connected {J : Set ℤ} (h : allowed J) : J.OrdConnected := by
  rcases h with ⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> infer_instance

theorem finiteSite {l u : ℤ} {z : ℝ} (lo : (l:ℝ) ≤ z) (hi : z ≤ (u:ℝ)) :
    ∃ p a G, Fit (Set.Icc l u) z p a G := by
  let L0 : Vec 1 := fun _ => l
  let U0 : Vec 1 := fun _ => u
  let Z : Param 1 := fun _ => z
  have m : Z ∈ Set.Icc (liftV L0) (liftV U0) := ⟨fun _ => lo,fun _ => hi⟩
  obtain ⟨L,U,le,ge,h,ends⟩ := trim m
  obtain ⟨p,G,a,hp,me,e⟩ := fit h
  have mean : (p 0).mean = z := congrFun me 0
  have pos (x : ℤ) (nx : (p 0).p x ≠ 0) : x ∈ Icc (L 0) (U 0) :=
    Classical.byContradiction fun bad => nx (hp.outside _ _ bad)
  refine ⟨p 0,a 0,G,mean,fun x nx => ?_,fun x nx => ?_,?_⟩
  · exact ⟨(le 0).trans (mem_Icc.mp (pos x nx)).1,(mem_Icc.mp (pos x nx)).2.trans (ge 0)⟩
  · have t := e (fun _ => x) (Fintype.mem_piFinset.mpr (by
      intro i; fin_cases i; exact pos x nx))
    simpa [joint,Fin.sum_univ_one,Trunc.x,mean] using t
  intro x hx n
  have out : (fun _ : Fin 1 => x) ∉ Icc L U := by
    intro mem
    exact ((hp.site 0).pos x ((mem_Icc.mp mem).1 _) ((mem_Icc.mp mem).2 _)).ne' n
  obtain ⟨i,t⟩ := ends _ (mem_Icc.mpr ⟨fun _ => hx.1,fun _ => hx.2⟩) out
  change (z = l ∧ l < x) ∨ (z = u ∧ x < u) at t
  rcases t with ⟨rfl,lt⟩|⟨rfl,lt⟩
  · exact Or.inl ⟨Int.cast_lt.mpr lt,fun _ hy => Int.cast_le.mpr hy.1⟩
  exact Or.inr ⟨Int.cast_lt.mpr lt,fun _ hy => Int.cast_le.mpr hy.2⟩

theorem mixedSite {J : Set ℤ} {z : ℝ} (h : allowed J) (hz : bracket J z) :
    ∃ p a G, Fit J z p a G := by
  obtain ⟨x,hx,y,hy,lo,hi⟩ := hz
  rcases h with ⟨l,u,rfl⟩|⟨l,rfl⟩|⟨u,rfl⟩
  · exact finiteSite ((Int.cast_le.mpr hx.1).trans lo) (hi.trans (Int.cast_le.mpr hy.2))
  · have le : (l:ℝ) ≤ z := (Int.cast_le.mpr hx).trans lo
    obtain ⟨p,a,_⟩ := fitRay l (d := 1) (Or.inl rfl) (sub_nonneg.mpr le)
    rw [show {x : ℤ | 0 ≤ 1*(x-l)} = Set.Ici l by ext; simp,Int.cast_one,one_mul,
      add_sub_cancel] at a
    exact ⟨_,_,_,a⟩
  have le : z ≤ (u:ℝ) := hi.trans (Int.cast_le.mpr hy)
  obtain ⟨p,a,_⟩ := fitRay u (d := -1) (Or.inr rfl) (sub_nonneg.mpr le)
  rw [show {x : ℤ | 0 ≤ -1*(x-u)} = Set.Iic u by ext; simp,
    show (u:ℝ) + (↑(-1:ℤ):ℝ)*((u:ℝ)-z) = z by push_cast; ring] at a
  exact ⟨_,_,_,a⟩

end Mass.Rays
