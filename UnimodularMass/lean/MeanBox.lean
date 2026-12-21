import SharpUpper
noncomputable section
open Finset Real Filter Matrix
open scoped Matrix Topology
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r}

def Center (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  ∃ z : Param n, liftA A *ᵥ z = liftV b ∧ ∀ i,
    ((l i:ℝ) < z i ∧ z i < (u i:ℝ)) ∨ (l i = u i ∧ z i = l i)

theorem reflectBox {z : Param n} (int : ∀ i,
    ((l i:ℝ) < z i ∧ z i < (u i:ℝ)) ∨ (l i = u i ∧ z i = l i))
    {x : Vec n} (hx : x ∈ Icc l u) :
    ∃ d : ℝ, 0 < d ∧ z + d • (z-liftV x) ∈ Set.Icc (liftV l) (liftV u) := by
  have near (i : Fin n) : ∀ᶠ d : ℝ in 𝓝[>] 0,
      (z + d • (z - liftV x)) i ∈ Set.Icc (liftV l i) (liftV u i) := by
    rcases int i with hi|⟨e,m⟩
    · have c : Continuous (fun d : ℝ => (z + d • (z - liftV x)) i) := by fun_prop
      have H := (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (Ioo_mem_nhds (a := liftV l i) (b := liftV u i) (by simpa [liftV] using hi.1)
          (by simpa [liftV] using hi.2))
      exact H.mono fun d hd => Set.Ioo_subset_Icc_self hd
    have xi := mem_Icc.mp hx
    have a := le_antisymm (xi.2 i) (e ▸ xi.1 i : u i ≤ x i)
    filter_upwards with d
    simp [liftV,a,m,e]
  obtain ⟨d,hd,H⟩ := (eventually_mem_nhdsWithin.and (eventually_all.mpr near)).exists
  exact ⟨d,hd,fun i => (H i).1,fun i => (H i).2⟩

def out (A : Mat r n) (b : Vec r) (a : Param r) (x : Vec n) :=
  a ⬝ᵥ (liftV (A *ᵥ x) - liftV b)

def raw (A : Mat r n) (w : Fin n → ℤ → ℝ) (b : Vec r) (a : Param r) (x : Vec n) :=
  wt w x * exp (out A b a x)

theorem opt (hc : Center A l u b) {w : Fin n → ℤ → ℝ}
    (s : ∀ i, Site (w i) (l i) (u i)) :
    ∃ a, ∀ t, ∑ x ∈ Icc l u, raw A w b a x ≤ ∑ x ∈ Icc l u, raw A w b t x := by
  obtain ⟨z,hz,int⟩ := hc
  let T := Icc l u
  let F : Param r →ₗ[ℝ] (T → ℝ) := {
    toFun := fun a x => out A b a x.val
    map_add' := fun a c => funext fun x => add_dotProduct _ _ _
    map_smul' := fun d a => funext fun x => smul_dotProduct d a _ }
  have g (x : T) : ∃ d : ℝ, 0 < d ∧ ∀ a : Param r, ∀ B : ℝ,
      (∀ j, F a j ≤ B) → -d * F a x ≤ B := by
    obtain ⟨d,hd,e⟩ := reflectBox int x.property
    refine ⟨d,hd,fun a B H => ?_⟩
    have eq (x : Vec n) : (a ᵥ* liftA A) ⬝ᵥ (liftV x-z) = out A b a x := by
      rw [← dotProduct_mulVec,mulVec_sub,liftAction,hz]
      rfl
    have tu : (0 : Mat 1 n).IsTotallyUnimodular :=
      rowTU _ (fun _ => ⟨.zero,rfl⟩)
    have X : z + d • (z-liftV x.val) ∈ boxFiber (0 : Mat 1 n) l u 0 :=
      ⟨e,by ext; simp [liftA,liftV]⟩
    have E := affineBound tu (a ᵥ* liftA A) z B
      (fun y hy => by rw [eq]; exact H ⟨y,(mem_filter.mp hy).1⟩) X
    rw [add_sub_cancel_left,dotProduct_smul,smul_eq_mul,← neg_sub (liftV x.val),
      dotProduct_neg,mul_neg,← neg_mul,eq] at E
    exact E
  obtain ⟨a,h⟩ := expMin F (fun x => wt w x.val)
    (fun x => prod_pos fun i _ => (s i).pos _ ((mem_Icc.mp x.property).1 i)
      ((mem_Icc.mp x.property).2 i)) g
  refine ⟨a,fun t => ?_⟩
  rw [← sum_attach,← sum_attach (f := raw A w b t)]
  exact h t

theorem stat {a : Param r} {w : Fin n → ℤ → ℝ}
    (m : ∀ t, ∑ x ∈ Icc l u, raw A w b a x ≤ ∑ x ∈ Icc l u, raw A w b t x)
    (i : Fin r) :
    ∑ x ∈ Icc l u, (((A *ᵥ x) i:ℝ) - b i) * raw A w b a x = 0 := by
  let f (x : Vec n) (t : ℝ) := wt w x *
    exp (out A b a x + t * (((A *ᵥ x) i:ℝ) - b i))
  have der (x) : HasDerivAt (f x) ((((A *ᵥ x) i:ℝ) - b i) * raw A w b a x) 0 := by
    have d := ((((hasDerivAt_id' (0:ℝ)).mul_const (((A *ᵥ x) i:ℝ) - b i)).const_add
      (out A b a x)).exp).const_mul (wt w x)
    convert d using 1 <;> first | rfl | (simp [raw]; ring)
  have H (t : ℝ) : ∑ x ∈ Icc l u, f x t = ∑ x ∈ Icc l u, raw A w b (a + Pi.single i t) x := by
    apply sum_congr rfl
    intro x _
    simp [f,raw,out,add_dotProduct,liftV]
    left; ring
  have loc : IsLocalMin (fun t => ∑ x ∈ Icc l u, f x t) 0 := by
    filter_upwards with t
    change (∑ x ∈ Icc l u, f x 0) ≤ ∑ x ∈ Icc l u, f x t
    rw [H,H,Pi.single_zero,add_zero]
    exact m _
  exact loc.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u := Icc l u) (A := f) fun x _ => der x)

end Mass.Counting
