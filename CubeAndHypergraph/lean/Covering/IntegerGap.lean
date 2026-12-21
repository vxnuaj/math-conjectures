import Covering.Visible
/-! Integral improvement over counting when a balanced quotient carries
bounded effective demand. -/
open Finset Real Filter Topology
noncomputable section
namespace Covers.Product
open Classical Lower Chart

def roundUp (t n : ℕ) := (t-1) / n + 1

lemma round_spec {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    (roundUp t n - 1)*n < t ∧ t ≤ roundUp t n*n := by
  have h := Nat.lt_mul_div_succ (t-1) hn
  rw [mul_comm] at h
  unfold roundUp
  rw [Nat.add_sub_cancel]
  exact ⟨lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega),by omega⟩

lemma round_lt {t n k : ℕ} (ht : 0 < t) (hn : 0 < n)
    (h : t ≤ (k-1)*n) : roundUp t n < k := by
  have w := Nat.lt_of_mul_lt_mul_right ((round_spec ht hn).1.trans_le h)
  omega

lemma excess {u h b k : ℕ} (hu : 0 < u) (hh : 0 < h) (hb : 0 < b)
    (cp : h.Coprime b) (hU : u < h^k) :
    b^k*u+1 ≤ roundUp (b^k*u) (h^k)*h^k := by
  have hp : 0 < b^k*u := Nat.mul_pos (Nat.pow_pos hb) hu
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_ne (round_spec hp (Nat.pow_pos hh)).2
  intro e
  apply hU.not_ge
  apply Nat.le_of_dvd hu
  exact (cp.pow k k).dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left _ _)

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J] (G : J → Finset W)
  {d t k n h m r : ℕ} (inj : Function.Injective G) (rank : ∀ j, (G j).card = r)
  (g : W → W) (hg : proper G g) (bal : balanced (edges G g) m)
  (sz : Fintype.card J = h*m)

include inj rank hg bal sz

/-- Two nested roundings. The visible palette has n vertices per coordinate.
The other coordinates retain just the h quotient labels. -/
theorem integer_bound (hn : Fintype.card W ≤ n) (hr : r ≤ n) (hk : k ≤ d)
    (ht : 0 < t) (ht' : t ≤ Fintype.card J ^ d) :
    (roundUp (n.choose r^k * roundUp t (m^d)) (h^k) : ℝ) ≤
      ((n.choose r^k * h^(d-k) : ℕ) : ℝ) * delta (factors G d) (d*r) t := by
  have hh : 0 < h := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_eq sz)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq sz)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin n)
    (by rw [Fintype.card_fin]; exact hn)
  let f := i ∘ g
  have fe (j) : edges G f j = (edges G g j).map i := (Multiset.map_map ..).symm
  have hf : ∀ j, (edges G f j).Nodup := by
    intro j
    rw [fe]
    exact Multiset.Nodup.map i.injective (hg j)
  have bf : balanced (edges G f) m := by
    intro j
    simpa only [count_eq,fe,(Multiset.map_injective i.injective).eq_iff] using bal j
  have sf : (univ.image (edges G f)).card = h :=
    Nat.mul_right_cancel hm ((Chart.size bf).symm.trans sz)
  let S := univ.map (Fin.castLEEmb hk)
  have sc : S.card = k := by simp [S]
  have bp := Nat.choose_pos hr
  have up : 0 < roundUp t (m^d) := Nat.succ_pos _
  have hi := (round_spec (Nat.mul_pos (Nat.pow_pos (n := k) bp) up) (Nat.pow_pos (n := k) hh)).1
  have he := chart G f i inj rank hf bf S ht' (round_spec ht (Nat.pow_pos hm)).1
    (v := roundUp (n.choose r^k * roundUp t (m^d)) (h^k)) (by rw [sc,sf,Fintype.card_fin]; exact hi)
  rwa [sc,sf,Fintype.card_fin] at he

omit inj rank hg bal sz in
lemma relative_gap {a b c m u v t : ℕ} {D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m) (ht : 0 < t)
    (h : (v : ℝ) ≤ ((b*c : ℕ) : ℝ) * D)
    (hs : b*u + 1 ≤ v*a) (hu : u ≤ a) (htu : t ≤ u*m) :
    1+1/((b:ℝ)*a) ≤ D / ((t:ℝ) / (a*c*m)) := by
  push_cast at h
  have h1 : (b:ℝ)*u+1 ≤ (v:ℝ)*a := by exact_mod_cast hs
  have h2 : (u:ℝ) ≤ a := by exact_mod_cast hu
  have h3 : (t:ℝ) ≤ u*(m:ℝ) := by exact_mod_cast htu
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity))
    (by positivity : 0 ≤ 1+1/((b:ℝ)*a))).trans
  have k := h1.trans (mul_le_mul_of_nonneg_right h (by positivity))
  have p : ((b:ℝ)*u+1)*a ≤ (b*c*D*a)*a :=
    mul_le_mul_of_nonneg_right k (by positivity)
  field_simp
  nlinarith

theorem integer_gap (hn : Fintype.card W ≤ n) (hr : r ≤ n) (hk : k ≤ d)
    (cp : h.Coprime (n.choose r))
    (ht : 0 < t) (ht' : t ≤ Fintype.card J ^ d) (small : t ≤ (h^k-1)*m^d) :
    1+1/((n.choose r:ℝ)^k*h^k) ≤
      delta (factors G d) (d*r) t / ((t:ℝ)/(Fintype.card J:ℝ)^d) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_eq sz)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_eq sz)
  have h1 := integer_bound G inj rank g hg bal sz hn hr hk ht ht'
  have lt := round_lt ht (Nat.pow_pos hm) small
  have h2 := excess (k := k) (u := roundUp t (m^d)) (Nat.succ_pos _) hh (Nat.choose_pos hr) cp lt
  have h3 := relative_gap (Nat.pow_pos hh) (Nat.pow_pos (Nat.choose_pos hr))
    (Nat.pow_pos hh) (Nat.pow_pos hm) ht h1 h2 lt.le (round_spec ht (Nat.pow_pos hm)).2
  push_cast at h3
  rw [sz,Nat.cast_mul,mul_pow,show (h:ℝ)^d = (h:ℝ)^k*h^(d-k) by
    rw [← pow_add,Nat.add_sub_of_le hk]]
  exact h3
end Covers.Product
