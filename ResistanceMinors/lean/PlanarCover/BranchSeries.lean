module
public import PlanarCover.ParallelLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! A minor-free network can be repeated in series with the same
distance to resistance ratio. The overlap consists of a single point. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five Strip Sum
variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {G : V → Finset V} {a b : V} {k d e : ℕ} {m : ℚ}

omit [Fintype V] in
lemma loop_limits (l : Thin G k) (b : V) : Limits G b b k 0 := by
  have co (A : Finset V) (c : conn (aug G b b) A) : conn G A := by
    intro f h
    apply c f
    intro x y u v ed
    rcases aug_mem.mp ed with p|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h x y u v p
    · rfl
    · rfl
  have contact {A : Finset V} {x} (u : x ∉ A) (t : adj (aug G b b) A x) : adj G A x := by
    obtain ⟨y,hy,p⟩ := t
    rcases aug_mem.mp p with z|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,hy,z⟩
    · exact (u hy).elim
    · exact (u hy).elim
  constructor
  · intro A B T ca cb w h
    refine l _ _ _ (co A ca) (co B cb) w ?_
    intro x hx
    obtain ⟨p,q,i,j⟩ := h _ hx
    exact ⟨p,q,contact p i,contact q j⟩
  · intro A B T _ _ w _ h
    rcases h with ⟨p,q⟩|⟨p,q⟩ <;> exact (disjoint_left.mp w p q).elim

lemma join_exists (G : V → Finset V) (b : V) (H : U → Finset U) (c : U)
    (v : V → ℕ) (w : U → ℕ) (vb : v b = 0) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (K : W → Finset W) (f : V → W) (g : U → W) (u : W → ℕ),
      Merge G b b H c c K f g ∧ (∀ x, u (f x) = v x + w c) ∧ ∀ x, u (g x) = w x := by
  classical
  let W := V ⊕ {y : U // y ≠ c}
  let f : V → W := inl
  let g (y : U) : W := if yc : y = c then inl b else inr ⟨y,yc⟩
  let K (x : W) := univ.filter fun y => embeddedEdge G f x y ∨ embeddedEdge H g x y
  let u : W → ℕ := Sum.elim (fun x => v x + w c) (fun y => w y)
  refine ⟨W,inferInstance,inferInstance,K,f,g,u,⟨inl_injective,?_,by simp [g,f],
    by simp [g,f],?_,?_,by simp [K]⟩,fun _ => rfl,?_⟩
  · intro i j z
    unfold g at z
    split_ifs at z <;> simp_all [W]
  · intro x y z
    unfold f g at z
    split_ifs at z
    simp_all [W]
  · rintro (x|⟨y,p⟩)
    · exact Or.inl (ran_point _ _)
    · exact Or.inr (mem_ran.mpr ⟨y,by simp [g,p]⟩)
  · intro x
    unfold g
    split_ifs <;> simp_all [u,W]

lemma cost_add {x y z A B m d e : ℚ} (p : 0 < m) (u : 0 < d) (v : 0 < e)
    (h : 2*m*(x-y)^2 ≤ d*A) (j : 2*m*(y-z)^2 ≤ e*B) :
    2*m*(x-z)^2 ≤ (d+e)*(A+B) := by
  apply le_of_mul_le_mul_left _ (mul_pos u v)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e*(d+e)),
    mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ d*(d+e)),
    mul_nonneg p.le (sq_nonneg (e*(x-y)-d*(y-z)))]

def Series (k d : ℕ) (m : ℚ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : V → Finset V) (a b : V) (v : V → ℕ),
    SimpleConnected G ∧ Thin G k ∧ v a = d ∧ v b = 0 ∧
    (∀ x y, y ∈ G x → v y ≤ v x + 1) ∧
    ∀ z : V → ℚ, 2*m*(z a-z b)^2 ≤ (d:ℚ)*E G z

theorem Series.join (h : Series k d m) (j : Series k e m) (two : 2 ≤ k)
    (p : 0 < m) (u : 0 < d) (v : 0 < e) : Series k (d+e) m := by
  obtain ⟨V,_,_,G,a,b,x,s,t,xa,xb,xl,xz⟩ := h
  obtain ⟨U,_,_,H,c,r,y,l,o,yc,yr,yl,yz⟩ := j
  obtain ⟨W,_,_,K,f,g,w,i,hf,hg⟩ := join_exists G b H c x y xb
  have thin := (i.compose s l (loop_limits t b) (loop_limits o c) two two).original
  simp only [max_self,zero_add,max_eq_left (Nat.zero_le _)] at thin
  refine ⟨W,inferInstance,inferInstance,K,f a,g r,w,i.connected s l,thin,by rw [hf,xa,yc],by rw [hg,yr],?_,?_⟩
  · intro q r link
    rcases (i.edges q r).mp link with ⟨j,n,en,rfl,rfl⟩|⟨j,n,en,rfl,rfl⟩
    · rw [hf,hf]
      have z := xl j n en
      omega
    · rw [hg,hg]
      exact yl j n en
  · intro z
    rw [i.energy_if s (s.1 b),Nat.cast_add]
    have a' := xz (z ∘ f)
    simp only [Function.comp_apply,i.start] at a'
    exact cost_add p (by positivity) (by positivity) a' (yz (z ∘ g))

lemma Series.repeat_mul (h : Series k d m) (two : 2 ≤ k) (p : 0 < m) (u : 0 < d)
    (i : ℕ) (hi : 0 < i) : Series k (d*i) m := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simpa
    | succ i =>
      rw [Nat.mul_succ]
      exact (ih (by omega)).join h two p (by positivity) u

lemma Series.scaled (h : Series k d m) (two : 2 ≤ k) (hd : 2 ≤ d) :
    Scaled (k+k) k (d-2) m := by
  classical
  obtain ⟨V,_,_,G,a,b,x,s,t,xa,xb,xl,xz⟩ := h
  refine ⟨V,inferInstance,inferInstance,G,a,b,s,general_limits s.2.1 t two a b,?_,?_⟩
  · have bound (n : ℕ) (y : V) (hy : y ∈ ball G b n) : x y ≤ n := by
      induction n generalizing y with
      | zero => rw [zero_ball hy,xb]
      | succ n ih =>
        rw [ball.eq_2] at hy
        rcases mem_union.mp hy with h|h
        · exact Nat.le_succ_of_le (ih _ h)
        obtain ⟨_,v,q,e⟩ := mem_filter.mp h
        exact (xl v y e).trans (Nat.succ_le_succ (ih v q))
    intro bad
    have v := bound _ _ bad
    omega
  · intro z ha hb
    have v := xz z
    rw [ha,hb,sub_zero,one_pow,mul_one] at v
    refine v.trans (mul_le_mul_of_nonneg_right ?_ (nn G z))
    exact_mod_cast (show d ≤ d-2+10 by omega)

omit [DecidableEq V] in
lemma scaled_cost (G : V → Finset V) {d : ℕ} (w : (m:ℝ) ≤ (d:ℝ)*capacity G a b)
    (z : V → ℚ) : 2*m*(z a-z b)^2 ≤ (d:ℚ)*E G z := by
  by_cases h : z a - z b = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (nn G z)
  let u := fun x => z x - z b
  have e : E G u = E G z := by simp only [E,u,sub_sub_sub_cancel_right]
  have c := cap_le (G := G) (a := a) (b := b) (f := fun i => u i / (z a-z b))
    (div_self h) (by simp [u])
  rw [scale,e] at c
  have i : (2:ℝ)*m ≤ (d:ℝ)*((E G z / (z a-z b)^2:ℚ):ℝ) := by
    linarith only [w,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) d)]
  have j : 2*m ≤ (d:ℚ)*(E G z / (z a-z b)^2) := by exact_mod_cast i
  rwa [← mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero h)] at j

theorem series_available (hk : 0 < k) (v : (m:ℝ) < optimum k) :
    ∃ d, 0 < d ∧ Series k d m := by
  by_contra! z
  apply v.not_ge
  apply (valid_iff hk).mp
  intro V _ _ G sc ex a b ne
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ (capacity_pos sc ne)]
  by_contra! u
  apply z _ (distance_pos sc ne)
  exact ⟨V,inferInstance,inferInstance,G,a,b,fun i => distance G i b,sc,
    thin_of_excludes sc.2.1 ex,rfl,Nat.eq_zero_of_le_zero ((Slabs.within sc).mp (center G b 0)),
    fun _ _ h => Slabs.next_dist sc h b,scaled_cost G u.le⟩

end Cover.Voltage.Parallel
end
