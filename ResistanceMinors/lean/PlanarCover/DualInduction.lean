module
public import PlanarCover.DualMarks
public import PlanarCover.OrderLimit
/-! A marked voltage test for every ordered pair, stable under insertion. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d e : Net V}
    {k : ℕ} {L M : List (V × V)} {x y w : V} {C : ℝ}

def Controls (d : Net V) (L : List (V × V)) (C : ℝ) :=
  ∀ r : V → ℕ, (∀ a b, b ∈ d.G a → r a ≤ r b+1) →
  ∀ a ∈ d.live, ∀ b ∈ d.live, ∃ f, (r a:ℝ)-r b ≤ C*price d L f a b

omit [Fintype V] [DecidableEq V] in
private lemma interpolate {u v p q t : ℝ} (c : 8 ≤ C) (i : u ≤ C*p) (j : v ≤ C*q)
    (h : (p+q)/2+1/8 ≤ t) {a : ℝ} (m : a ≤ u+1) (n : a ≤ v+1) :
    a ≤ C*t := by
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ C by linarith only [c]),i,j,m,n,c]

omit [DecidableEq V] in
lemma price_zero (d : Net V) (L : List (V × V)) (a b : V) :
    price d L (fun _ => 0) a b = 0 := by
  have h : toll (fun _ => 0) L = 0 := by
    induction L with
    | nil => rfl
    | cons u L ih => simp [toll,ih]
  simp [price,marked,E,h]

lemma Controls.grow (h : Controls d ((x,y)::L) C) (c : 8 ≤ C)
    (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live)
    (g : e.G = plus d.G x y w) (l : e.live = insert w d.live) :
    Controls e ((x,w)::(y,w)::L) C := by
  intro r lip a ha b hb
  have z : Ear d.G e.G x y w := g.symm ▸ new_ear s nw
  have ij := endpoints s
  have old := h r (fun u v i => lip u v ((z.mem u v).mpr (.inl i)))
  have lip' (u v) (j : v ∈ e.G u) : (r u:ℝ) ≤ r v + 1 := by exact_mod_cast lip u v j
  have wx : x ∈ e.G w := (z.mem _ _).mpr (.inr (.inl ⟨rfl,.inl rfl⟩))
  have wy : y ∈ e.G w := (z.mem _ _).mpr (.inr (.inl ⟨rfl,.inr rfl⟩))
  rw [l,mem_insert] at ha hb
  rcases ha with rfl|ha <;> rcases hb with hb|hb
  · subst b
    exact ⟨fun _ => 0,by simp [price_zero]⟩
  · obtain ⟨f,p⟩ := old x ij.1 b hb
    obtain ⟨j,q⟩ := old y ij.2 b hb
    obtain ⟨m,t⟩ := inserted_price s nw g hb f j
    refine ⟨m,interpolate c p q (by simpa using (Rat.cast_le (K := ℝ)).mpr t) ?_ ?_⟩
    · linarith only [lip' _ _ wx]
    · linarith only [lip' _ _ wy]
  · subst b
    obtain ⟨f,p⟩ := old a ha x ij.1
    obtain ⟨j,q⟩ := old a ha y ij.2
    obtain ⟨m,t⟩ := inserted_price s nw g ha (fun v => -f v) (fun v => -j v)
    rw [price_flip,price_flip] at t
    refine ⟨fun v => -m v,?_⟩
    rw [price_flip]
    refine interpolate c p q (by simpa using (Rat.cast_le (K := ℝ)).mpr t) ?_ ?_
    · linarith only [lip' _ _ ((e.sym _ _).mp wx)]
    · linarith only [lip' _ _ ((e.sym _ _).mp wy)]
  · obtain ⟨f,p⟩ := old a ha b hb
    obtain ⟨j,i,_,t⟩ := marked_lift s nw g f 0
    refine ⟨j,?_⟩
    simpa only [price,t,i _ ha,i _ hb,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
      using p

theorem Raised.control (hk : 2 ≤ k) (c : 8 ≤ C)
    (base : ∀ (e : Net V) (p : V → V) (l : List V), l.Nodup →
      e.live.card ≤ k → (∀ x ∈ l.toFinset, p x ∈ e.G x) → Controls e (stars p l) C)
    (h : Raised k d L) : Controls d L C := by
  induction h with
  | base p l j u z => exact base _ p l j u z
  | shuffle _ p ih =>
    intro r lip a ha b hb
    obtain ⟨f,i⟩ := ih r lip a ha b hb
    exact ⟨f,by simpa only [price,marked,toll_perm _ p] using i⟩
  | @discard d x y L _ ih =>
    intro r lip a ha b hb
    obtain ⟨f,i⟩ := ih r lip a ha b hb
    refine ⟨f,i.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [c]))⟩
    apply Rat.cast_le.mpr
    simp only [price,marked,toll]
    linarith only [sq_nonneg (f x-f y)]
  | grow h nw g l ih => exact ih.grow c (h.safe hk) nw g l

end Cover.Voltage.Strip
