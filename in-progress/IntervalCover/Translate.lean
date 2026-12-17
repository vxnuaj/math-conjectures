import IntervalCover.Theorems

namespace IntervalCover
def shift (b : ℤ) (c : Class) : Class := (((b+c.1)%c.2).toNat,c.2)
def ZHits (c : Class) (x : ℤ) := x % c.2 = c.1
def ZCover (b : ℤ) (n : ℕ) (l : Classes) :=
  (∀ c ∈ l, 2 ≤ c.2 ∧ c.1 < c.2) ∧ (l.map Prod.snd).Nodup ∧
  (∀ x : ℤ, b ≤ x → x < b+n → ∃! c, c ∈ l ∧ ZHits c x) ∧
  (∀ c ∈ l, ∃ x y : ℤ, b ≤ x ∧ x < y ∧ y < b+n ∧ ZHits c x ∧ ZHits c y)
def ZLabel (l : Classes) (x : ℤ) (m : ℕ) := ∃ c ∈ l, c.2 = m ∧ ZHits c x
def Z963 (b : ℤ) (n : ℕ) (l : Classes) :=
  ∃ x : ℤ, b ≤ x ∧ x+2 < b+n ∧ ZLabel l x 9 ∧ ZLabel l (x+1) 6 ∧ ZLabel l (x+2) 3

lemma shift_hit (b : ℤ) (c : Class) (hc : c.1 < c.2) (x : ℕ) :
    ZHits (shift b c) (b+x) ↔ Hits c x := by
  have h0 : 0 < (c.2:ℤ) := by omega
  have he : b + (x:ℤ) - (b+c.1) = x - (c.1:ℤ) := by omega
  unfold ZHits Hits shift
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'), Int.emod_eq_emod_iff_emod_sub_eq_zero, he]
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ c.1)
    (by omega : (c.1:ℤ) < c.2), ← Int.natCast_emod]
  omega

theorem translate {n : ℕ} {l : Classes} (h : Cover n l) (b : ℤ) :
    ZCover b n (l.map (shift b)) ∧ ((l.map (shift b)).map Prod.snd = l.map Prod.snd) ∧
    (Has963 n l → Z963 b n (l.map (shift b))) := by
  have hm : (l.map (shift b)).map Prod.snd = l.map Prod.snd := by rw [List.map_map]; rfl
  have hit (c) (hc : c ∈ l) := shift_hit b c (h.1.1 c hc).2
  refine ⟨⟨?_, hm.symm ▸ h.1.2.1, ?_, ?_⟩,hm,?_⟩
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have := (h.1.1 d hd).1
    have := Int.emod_lt_of_pos (b+d.1) (show (0:ℤ) < d.2 by omega)
    unfold shift; dsimp; omega
  · intro x hx hx'
    let y := (x-b).toNat
    have ey : b+y = x := by unfold y; omega
    rw [← ey]
    obtain ⟨c,⟨hc,he⟩,hu⟩ := h.2 y (by omega)
    refine ⟨_,⟨List.mem_map.mpr ⟨c,hc,rfl⟩,(hit c hc y).mpr he⟩,?_⟩
    rintro d ⟨hd,he'⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact congrArg (shift b) (hu a ⟨ha,(hit a ha y).mp he'⟩)
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨x,y,hxy,hy,hx',hy'⟩ := h.1.2.2 a ha
    exact ⟨b+x,b+y,by omega,by omega,by omega,(hit a ha x).mpr hx',(hit a ha y).mpr hy'⟩
  · have go (x m : ℕ) (hl : LabelAt l x m) : ZLabel (l.map (shift b)) (b+x) m := by
      obtain ⟨c,hc,he,hx⟩ := hl
      exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,he,(hit c hc x).mpr hx⟩
    rintro ⟨x,hx,h1,h2,h3⟩
    refine ⟨b+x,by omega,by omega,go _ _ h1,?_,?_⟩
    · rw [show b+x+1 = b+↑(x+1 : ℕ) by omega]; exact go _ _ h2
    · rw [show b+x+2 = b+↑(x+2 : ℕ) by omega]; exact go _ _ h3

theorem integer_intervals (b : ℤ) (n : ℕ) :
    (25 ≤ n → ∃ l, ZCover b n l ∧ Z963 b n l) ∧
    (162 ≤ n → ∃ l, ZCover b n l ∧ Z963 b n l ∧ ∀ c ∈ l, 3 ∣ c.2) ∧
    (17 ≤ n → ∃ l, ZCover b n l ∧ ∀ c ∈ l, 3 ≤ c.2) := by
  refine ⟨fun hn => ?_,fun hn => ?_,fun hn => ?_⟩
  · obtain ⟨l,h,hp⟩ := allLengths963 n hn
    exact ⟨_,(translate h b).1,(translate h b).2.2 hp⟩
  · obtain ⟨l,h,hp,hm⟩ := allMultiplesOfThree963 n hn
    refine ⟨_,(translate h b).1,(translate h b).2.2 hp,?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact hm d hd
  · obtain ⟨l,h,hm⟩ := allLengthsWithoutTwo n hn
    refine ⟨_,(translate h b).1,?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact hm d hd
end IntervalCover
