import BoxRound

noncomputable section
open Finset Real Filter Matrix
open scoped Matrix Topology
namespace Mass.Counting
variable {n r : ℕ} {l u : Vec n} {z : Param n}

def interiorAt (l u : Vec n) (z : Param n) := ∀ i,
    ((l i:ℝ) < z i ∧ z i < (u i:ℝ)) ∨ (l i = u i ∧ z i = l i)

theorem trim (hz : z ∈ Set.Icc (liftV l) (liftV u)) :
    ∃ L U, l ≤ L ∧ U ≤ u ∧ interiorAt L U z ∧
      ∀ x ∈ Icc l u, x ∉ Icc L U → ∃ i,
        (z i = l i ∧ l i < x i) ∨ (z i = u i ∧ x i < u i) := by
  let L i := if z i = (u i:ℝ) then u i else l i
  let U i := if z i = (l i:ℝ) then l i else u i
  have lo (i) : (l i:ℝ) ≤ z i := hz.1 i
  have hi (i) : z i ≤ (u i:ℝ) := hz.2 i
  have le (i) := Int.cast_le.mp ((lo i).trans (hi i))
  refine ⟨L,U,fun i => ?_,fun i => ?_,fun i => ?_,?_⟩
  · unfold L; split; exact le i; exact le_rfl
  · unfold U; split; exact le i; exact le_rfl
  · unfold L U
    split <;> split
    · right; constructor <;> first | assumption | exact_mod_cast (by grind : (u i:ℝ) = l i)
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inr ⟨rfl,by assumption⟩
    exact Or.inl ⟨(lo i).lt_of_ne (Ne.symm (by assumption)),(hi i).lt_of_ne (by assumption)⟩
  intro x hx no
  by_contra! e
  apply no
  refine mem_Icc.mpr ⟨fun i => ?_,fun i => ?_⟩
  · unfold L; split
    · rename_i h; exact (e i).2 h
    exact (mem_Icc.mp hx).1 i
  unfold U; split
  · rename_i h; exact (e i).1 h
  exact (mem_Icc.mp hx).2 i

def tiltZ (z a : Param n) (x : Vec n) := exp (a ⬝ᵥ (liftV x-z))

theorem fit (int : interiorAt l u z) :
    ∃ (p : Fin n → Law) (G : ℝ) (a : Param n), SupportBox p l u ∧ means p = z ∧
      ∀ x ∈ Icc l u, log (joint p x) = (∑ i, a i * Trunc.x (p i) (x i)) - G := by
  let T := Icc l u
  let F : Param n →ₗ[ℝ] (T → ℝ) := {
    toFun := fun a x => a ⬝ᵥ (liftV x.val-z)
    map_add' := fun a c => funext fun x => add_dotProduct _ _ _
    map_smul' := fun d a => funext fun x => smul_dotProduct d a _ }
  have g (x : T) : ∃ d : ℝ, 0 < d ∧ ∀ a : Param n, ∀ B : ℝ,
      (∀ j, F a j ≤ B) → -d * F a x ≤ B := by
    obtain ⟨d,hd,e⟩ := reflectBox int x.property
    refine ⟨d,hd,fun a B H => ?_⟩
    have tu : (0 : Mat 1 n).IsTotallyUnimodular := rowTU _ (fun _ => ⟨.zero,rfl⟩)
    have X : z + d • (z-liftV x.val) ∈ boxFiber (0 : Mat 1 n) l u 0 :=
      ⟨e,by ext; simp [liftA,liftV]⟩
    have E := affineBound tu a z B (fun y hy => H ⟨y,(mem_filter.mp hy).1⟩) X
    rw [add_sub_cancel_left,dotProduct_smul,smul_eq_mul,← neg_sub (liftV x.val),
      dotProduct_neg,mul_neg,← neg_mul] at E
    exact E
  obtain ⟨a,h⟩ := expMin F (fun _ => 1) (fun _ => one_pos) g
  have m (t) : ∑ x ∈ T, tiltZ z a x ≤ ∑ x ∈ T, tiltZ z t x := by
    rw [← sum_attach,← sum_attach (f := tiltZ z t)]
    simp only [one_mul] at h
    exact h t
  have statZ (i) : ∑ x ∈ T, ((x i:ℝ)-z i) * tiltZ z a x = 0 := by
    let f (x : Vec n) (t : ℝ) := exp (a ⬝ᵥ (liftV x-z) + t*((x i:ℝ)-z i))
    have der (x) : HasDerivAt (f x) (((x i:ℝ)-z i) * tiltZ z a x) 0 := by
      have d := (((hasDerivAt_id' (0:ℝ)).mul_const ((x i:ℝ)-z i)).const_add
        (a ⬝ᵥ (liftV x-z))).exp
      convert d using 1; first | rfl | (simp [tiltZ]; ring)
    have H (t : ℝ) : ∑ x ∈ T, f x t = ∑ x ∈ T, tiltZ z (a + Pi.single i t) x := by
      apply sum_congr rfl
      intro x _
      simp [f,tiltZ,add_dotProduct,liftV]; ring
    have loc : IsLocalMin (fun t => ∑ x ∈ T, f x t) 0 := by
      filter_upwards with t
      change (∑ x ∈ T, f x 0) ≤ ∑ x ∈ T, f x t
      rw [H,H,Pi.single_zero,add_zero]
      exact m _
    exact loc.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u := T) (A := f) fun x _ => der x)
  have sit (i : Fin n) : Site (fun _ => 1) (l i) (u i) :=
    ⟨by intros; norm_num,by intros; norm_num⟩
  have le : l ≤ u := centerLe (A := (0 : Mat 1 n)) (b := 0) ⟨z,by ext; simp [liftA,liftV],int⟩
  obtain ⟨p,Z,pp,hp,e⟩ := tiltProduct (A := (1 : Mat n n)) (w := fun _ _ => 1) sit le 0 a
  let B := Z / exp (a ⬝ᵥ z)
  have bp : 0 < B := div_pos pp (exp_pos _)
  have eq (x) (hx : x ∈ T) : tiltZ z a x = joint p x * B := by
    unfold B; rw [tiltZ,dotProduct_sub,exp_sub,← mul_div_assoc,← e x hx]
    simp [raw,wt,out,show liftV (0 : Vec n) = 0 by ext; simp [liftV]]
  have me : means p = z := by
    funext i
    have t := statZ i
    rw [sum_congr rfl (g := fun x => (((x i:ℝ)-z i) * joint p x)*B)
      (fun x hx => by rw [eq x hx,mul_assoc]),← sum_mul] at t
    have d := (mul_eq_zero.mp t).resolve_right bp.ne'
    simp only [T,sub_mul,sum_sub_distrib,← mul_sum,hp.norm,mul_one] at d
    rw [hp.single i (fun j => (j:ℝ))] at d
    exact sub_eq_zero.mp d
  refine ⟨p,log B,a,hp,me,fun x hx => ?_⟩
  rw [show joint p x = tiltZ z a x / B from (eq_div_iff bp.ne').mpr (eq _ hx).symm,
    tiltZ,log_div (exp_pos _).ne' bp.ne',log_exp,← me]
  rfl
end Mass.Counting
