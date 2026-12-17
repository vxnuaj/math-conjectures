import IntervalCover.Lift
import IntervalCover.Seeds

namespace IntervalCover

theorem coprime (n : ℕ) (hn : 41 ≤ n) : A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 82
    · exact coprimeSeeds n hn hs
    obtain ⟨l,hc,hm,_⟩ := ih (n/2) (by omega) (by omega)
    have ho := lifted (n := n) (show 1 < 2 by decide) hc (by intro y; omega)
    have he := whole (n := n) (d := 2) (r := 0) (by decide) (by decide) (by omega)
    have hall := he.append ho (by
      intro a ha c hc'
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc'
      have := (hc.1.1 b hb).1
      simp only [lift]; omega) (by intro x; omega)
    refine ⟨_,hall.full (by intro x; omega),?_,fun _ => by simp [Present]⟩
    intro c h
    rcases List.mem_append.mp h with h|h
    · obtain rfl := List.mem_singleton.mp h; decide
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      have := hm b hb
      simp only [lift]; omega

private lemma align : ∀ a : Fin 3, ∀ b : Fin 2, ∃ y : Fin 6,
    y.val % 3 = a.val ∧ y.val % 2 = b.val := by decide

-- Choose residue zero for the recursive 3-class, one for the 2-class
-- and two for the new whole class. The order is then automatic.
theorem multiple (n : ℕ) (hn : 162 ≤ n) : B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 486
    · exact multipleSeeds n hn hs
    obtain ⟨l,hc,hp,hm⟩ := ih ((n+2)/3) (by omega) (by omega)
    obtain ⟨u,hg,hu,ht⟩ := coprime ((n+1)/3) (by omega)
    have h0 := lifted (n := n) (show 0 < 3 by decide) hc (by intro y; omega)
    have h1 := lifted (n := n) (show 1 < 3 by decide) hg (by intro y; omega)
    have h2 := whole (n := n) (d := 3) (r := 2) (by decide) (by decide) (by omega)
    have h01 := h0.append h1 (by
      intro a ha b hb
      obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      have := hm c hc'
      have := hu e he
      simp only [lift]; omega) (by intro x; omega)
    have hall := h01.append h2 (by
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
        have := (hc.1.1 c hc').1
        simp only [lift]; omega
      · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
        have := (hg.1.1 c hc').1
        simp only [lift]; omega) (by intro x; omega)
    refine ⟨_,hall.full (by intro x; omega),?_,?_⟩
    · obtain ⟨_,_,_,_,a,ha,ha',_⟩ := hp
      obtain ⟨b,hb,hb'⟩ := List.mem_map.mp (ht (by omega))
      obtain ⟨y,hy,hy'⟩ := align ⟨a.1,by have := (hc.1.1 a ha).2; omega⟩
        ⟨b.1,by have := (hg.1.1 b hb).2; omega⟩
      change y.val % 3 = a.1 at hy
      change y.val % 2 = b.1 at hy'
      refine ⟨3*y.val,by omega,⟨lift 3 0 a,?_,?_,?_⟩,⟨lift 3 1 b,?_,?_,?_⟩,⟨(2,3),?_,rfl,?_⟩⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
      · simp [lift,ha']
      · rw [hit_lift (by decide : 0 < 3), Hits, ha']; omega
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
      · simp [lift,hb']
      · rw [hit_lift (by decide : 1 < 3), Hits, hb']; omega
      · simp
      · simp [Hits]
    · intro c h
      rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h <;>
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp h <;> exact dvd_mul_right _ _
      · obtain rfl := List.mem_singleton.mp h; exact dvd_refl _

theorem allLengths963 (n : ℕ) (hn : 25 ≤ n) : ∃ l, Cover n l ∧ Has963 n l := by
  by_cases h : n < 162
  · obtain ⟨l,hc,_,hp⟩ := (show Small n from smallSeeds n (by omega) h)
    exact ⟨l,hc,hp hn⟩
  · obtain ⟨l,hc,hp,_⟩ := multiple n (by omega)
    exact ⟨l,hc,hp⟩

theorem allMultiplesOfThree963 (n : ℕ) (hn : 162 ≤ n) :
    ∃ l, Cover n l ∧ Has963 n l ∧ (∀ c ∈ l, 3 ∣ c.2) :=
  multiple n hn

theorem allLengthsWithoutTwo (n : ℕ) (hn : 17 ≤ n) :
    ∃ l, Cover n l ∧ (∀ c ∈ l, 3 ≤ c.2) := by
  by_cases h : n < 162
  · obtain ⟨l,hc,hm,_⟩ := (show Small n from smallSeeds n hn h)
    exact ⟨l,hc,hm⟩
  · obtain ⟨l,hc,_,hm⟩ := multiple n (by omega)
    refine ⟨l,hc,fun c ha => ?_⟩
    have := hm c ha
    have := (hc.1.1 c ha).1
    omega
end IntervalCover
