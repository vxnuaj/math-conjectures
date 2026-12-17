import IntervalCover.Checker

namespace IntervalCover
variable {n d r s : ℕ} {l u : Classes} {P Q : ℕ → Prop}

def lift (d r : ℕ) (c : Class) : Class := (d*c.1+r,d*c.2)
def expand (d r : ℕ) (l : Classes) := l.map (lift d r)

lemma hit_lift (hr : r < d) (c : Class) (x : ℕ) :
    Hits (lift d r c) x ↔ x%d = r ∧ Hits c (x/d) := by
  change x % (d*c.2) = d*c.1+r ↔ _ ∧ x/d % c.2 = c.1
  have hd : 0 < d := by omega
  constructor
  · intro he
    constructor
    · rw [← Nat.mod_mul_right_mod x d c.2, he, Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    · rw [← Nat.mod_mul_right_div_self, he, Nat.mul_add_div hd,Nat.div_eq_of_lt hr,Nat.add_zero]
  · rintro ⟨hx,hy⟩
    have he := Nat.div_add_mod (x % (d*c.2)) d
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,hx,hy] at he
    exact he.symm

structure Part (n : ℕ) (l : Classes) (P : ℕ → Prop) : Prop where
  valid : Valid n l
  exactOn : ∀ x < n, P x → ∃! c, c ∈ l ∧ Hits c x
  onlyOn : ∀ x < n, ∀ c ∈ l, Hits c x → P x

lemma whole (hd : 2 ≤ d) (hr : r < d) (hn : r+d < n) :
    Part n [(r,d)] (fun x => x%d = r) := by
  constructor
  · refine ⟨by simpa using And.intro hd hr, by simp, ?_⟩
    rintro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨r,r+d,by omega,hn,Nat.mod_eq_of_lt hr,by simp [Hits,Nat.mod_eq_of_lt hr]⟩
  · exact fun _ _ hx => ⟨_,⟨List.mem_singleton_self _,hx⟩,fun _ h => List.mem_singleton.mp h.1⟩
  · intro x _ c hc
    obtain rfl := List.mem_singleton.mp hc
    exact id

lemma Part.append (h : Part n l P) (g : Part n u Q)
    (dis : ∀ c ∈ l, ∀ b ∈ u, c.2 ≠ b.2) (sep : ∀ x, P x → Q x → False) :
    Part n (l ++ u) (fun x => P x ∨ Q x) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro c hc
      exact (List.mem_append.mp hc).elim (h.valid.1 c) (g.valid.1 c)
    · rw [List.map_append,List.nodup_append]
      refine ⟨h.valid.2.1,g.valid.2.1,?_⟩
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact dis x hx y hy
    · intro c hc
      exact (List.mem_append.mp hc).elim (h.valid.2.2 c) (g.valid.2.2 c)
  · intro x hx hp
    rcases hp with hp|hp
    · obtain ⟨c,⟨hc,he⟩,hu⟩ := h.exactOn x hx hp
      refine ⟨c,⟨List.mem_append_left _ hc,he⟩,?_⟩
      rintro b ⟨hb,hb'⟩
      rcases List.mem_append.mp hb with hb|hb
      · exact hu b ⟨hb,hb'⟩
      · exact (sep x hp (g.onlyOn x hx b hb hb')).elim
    · obtain ⟨c,⟨hc,he⟩,hu⟩ := g.exactOn x hx hp
      refine ⟨c,⟨List.mem_append_right _ hc,he⟩,?_⟩
      rintro b ⟨hb,hb'⟩
      rcases List.mem_append.mp hb with hb|hb
      · exact (sep x (h.onlyOn x hx b hb hb') hp).elim
      · exact hu b ⟨hb,hb'⟩
  · intro x hx c hc he
    exact (List.mem_append.mp hc).imp (fun ha => h.onlyOn x hx c ha he)
      (fun hb => g.onlyOn x hx c hb he)

lemma Part.full (h : Part n l P) (hp : ∀ x, P x) : Cover n l :=
  ⟨h.valid,fun x hx => h.exactOn x hx (hp x)⟩

lemma lifted (hr : r < d) (hc : Cover s l) (size : ∀ y, d*y+r < n ↔ y < s) :
    Part n (expand d r l) (fun x => x%d = r) := by
  have hd : 0 < d := by omega
  have go (c : Class) (x : ℕ) (h : Hits c x) : Hits (lift d r c) (d*x+r) := by
    rw [hit_lift hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hd,
      Nat.div_eq_of_lt hr, Nat.add_zero]
    exact ⟨rfl,h⟩
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro c hc'
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hm,hat⟩ := hc.1.1 a ha
      have h1 := Nat.mul_le_mul_left d hm
      have h2 := Nat.mul_le_mul_left d (show a.1+1 ≤ a.2 from hat)
      rw [Nat.mul_add, Nat.mul_one] at h2
      simp only [lift]; omega
    · have h := hc.1.2.1.map (f := fun m => d*m) (fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he)
      rw [List.map_map] at h
      rw [expand,List.map_map]
      exact h
    · intro c hc'
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc'
      obtain ⟨x,y,hxy,hy,h1,h2⟩ := hc.1.2.2 a ha
      exact ⟨_,_,Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hd) r,
        (size y).mpr hy,go a x h1,go a y h2⟩
  · intro x hx he
    have hy := (size (x/d)).mp (by rw [← he,Nat.div_add_mod]; exact hx)
    obtain ⟨c,⟨ha,hb⟩,hu⟩ := hc.2 _ hy
    refine ⟨lift d r c, ⟨List.mem_map.mpr ⟨c,ha,rfl⟩,(hit_lift hr _ _).mpr ⟨he,hb⟩⟩,?_⟩
    rintro b ⟨hb,hb'⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact congrArg (lift d r) (hu a ⟨ha,((hit_lift hr _ _).mp hb').2⟩)
  · intro x _ c hc' he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc'
    exact ((hit_lift hr _ _).mp he).1

end IntervalCover
