import SmallCaps.PinelisLarge
import SmallCaps.BinomialCertificate

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

theorem upper_le_one (a : Vec n) (t : ℝ) : upperTail a t ≤ 1 :=
  (E_le (g := fun _ => (1:ℝ)) (f := fun x => if t ≤ lin a x then 1 else 0)
    (fun x => by split <;> norm_num)).trans_eq (E_const n 1)

theorem flat_dom (hm : 0 < m) (t : ℝ) : upperTail (equalRow m) t ≤ maxTail false true t := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro r ⟨n,a,_,_,rfl⟩
    exact upper_le_one a t
  exact ⟨m,equalRow m,equalRow_unit hm,fun _ => rfl,rfl⟩

theorem Best.maximum {p q a : ℕ} (H : Best p q a m) (hm : 0 < m) :
    maxTail false true (threshold p q) = (a:ℝ)/2^m := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,m,equalRow m,equalRow_unit hm,fun _ => rfl,rfl⟩
    rintro r ⟨n,b,hb,he,rfl⟩
    rw [he rfl]
    exact H.2 n (unit_size hb)
  exact H.1.ge.trans (flat_dom hm _)

theorem beats_test (hn : 0 < n) (hm : 0 < m)
    (h : (n+1)*2^m ≤ count (numer n) n m * 2^(n+1)) :
    pinMass n ≤ maxTail false true (pinLevel n) := by
  apply le_trans _ (flat_dom hm _)
  rw [pinLevel,row_count (by unfold numer; omega) hn hm,pinMass,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

set_option maxRecDepth 4096 in
theorem pin_classification (hn : 3 ≤ n) :
    maxTail false true (pinLevel n) < upperTail (pinRow n) (pinLevel n) ↔ 8 ≤ n ∧ n ≤ 12 := by
  rw [pin_prob hn]
  constructor
  · intro h
    by_contra! hc
    have hl : n < 21 := by
      by_contra! hg
      exact h.not_ge ((large_lose hg).trans (flat_dom (by omega) _))
    apply h.not_ge
    have he : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact beats_test (m := 2) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 2) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 3) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 4) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 5) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 35) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 39) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 43) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 24) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 25) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 26) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 27) (by decide) (by decide) (by decide +kernel)
    · exact beats_test (m := 28) (by decide) (by decide) (by decide +kernel)
  rintro ⟨hl,hu⟩
  have he : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl
  · rw [pinLevel,show numer 8 = 44 by decide,best8.maximum (by decide)]
    norm_num [pinMass]
  · rw [pinLevel,show numer 9 = 58 by decide,best9.maximum (by decide)]
    norm_num [pinMass]
  · rw [pinLevel,show numer 10 = 74 by decide,best10.maximum (by decide)]
    norm_num [pinMass]
  · rw [pinLevel,show numer 11 = 92 by decide,best11.maximum (by decide)]
    norm_num [pinMass]
  · rw [pinLevel,show numer 12 = 112 by decide,best12.maximum (by decide)]
    norm_num [pinMass]

end SmallCaps.Binomial

