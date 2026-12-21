module
public import PlanarCover.Spread
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)
variable (sym : ∀ u v, v ∈ G u ↔ u ∈ G v)
variable {k : ℕ} (thin : Thin G k) (hk : 1 ≤ k)

omit [DecidableEq V] in
lemma scale (f : V → ℚ) (r : ℚ) :
    E G (fun x => f x / r) = E G f / r^2 := by
  simp only [E, ← sub_div,div_pow]
  simp only [div_eq_mul_inv,← sum_mul]

lemma initial : ∃ m : ℕ, Budget G m := by
  refine ⟨∑ u, (G u).card,?_⟩
  intro a b h
  refine ⟨fun x => if x = a then 1 else 0, by simp, by simp [h.symm],?_⟩
  rw [Nat.cast_sum]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ _v ∈ G u, (1:ℚ) := sum_le_sum fun v _ => by simp only; split <;> split <;> norm_num
    _ = _ := by simp

include sym thin hk in
lemma lower_budget (m : ℕ) (bd : Budget G m) (ht : 8*k^3+1 < m) :
    Budget G ((m-1 : ℕ) : ℚ) := by
  intro a b ne
  let n := 2*k^2
  have kn : (1:ℚ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℚ) < k := by linarith
  have hn : (n:ℚ) = 2*(k:ℚ)^2 := by unfold n; push_cast; rfl
  have np : (0:ℚ) < n := by rw [hn]; exact mul_pos (by norm_num) (pow_pos kp _)
  have small (j : ℕ) (hj : j < n) : (j:ℚ)^2 ≤ ((n:ℚ)-1)^2 := by
    have he : (j:ℚ)+1 ≤ n := by exact_mod_cast hj
    nlinarith [Nat.cast_nonneg (α := ℚ) j]
  have fr : Front G b {a} {a} := ⟨Subset.rfl,fun _ h _ _ _ _ => h⟩
  obtain ⟨f,hb,hf,ef,sf⟩ := stairs G sym thin (Nat.cast_nonneg m) bd b
    (fun _ => {b}) (by simp) (fun _ => one G b) (fun _ => Subset.rfl)
    (by simp) (((n:ℚ)-1)^2) (sq_nonneg _) n (fun j hj _ _ _ => small j hj)
    {a} {a} (one G a) fr (by simpa using hk) (by simp [ne]) (by simp)
  have fa := hf a (mem_singleton_self _)
  refine ⟨fun x => f x / n,by simp only [fa,div_self np.ne'],by simp [hb],?_⟩
  have su : ∑ u ∈ G b, (f u)^2 ≤ n*k*((n:ℚ)-1)^2+(n:ℚ)^2 := by
    rw [sdiff_singleton_eq_erase] at sf
    by_cases h : a ∈ G b
    · rw [← sum_erase_add _ _ h,fa]; exact add_le_add sf le_rfl
    · rw [erase_eq_of_notMem h] at sf
      exact sf.trans (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : (2:ℚ) ≤ n := by rw [hn]; nlinarith
  have gain : (n:ℚ)*k*((n:ℚ)-1)^2 + (n:ℚ)^2 ≤ (n:ℚ)*k*n^2 := by
    have e : (n:ℚ) ≤ k*(2*(n:ℚ)-1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e np.le]
  rw [scale,div_le_iff₀ (pow_pos np _),restore G sym b f hb,Nat.cast_sub (by omega),Nat.cast_one]
  have hm : 8*(k:ℚ)^3+2 ≤ m := by exact_mod_cast (by omega : 8*k^3+2 ≤ m)
  have hx : (n:ℚ)*k^2*m = (n:ℚ)^2*m/2 := by rw [hn]; ring
  have hy : 2*((n:ℚ)*k*n^2) = (n:ℚ)^2*(4*(k:ℚ)^3) := by rw [hn]; ring
  linarith only [hx,hy,ef,su,gain,mul_le_mul_of_nonneg_left hm (sq_nonneg (n:ℚ))]

include sym thin hk in
theorem bounded : Budget G (9*(k:ℚ)^3) := by
  obtain ⟨m,bd⟩ := initial G
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 8*k^3+1 < m
    · exact ih (m-1) (by omega) (lower_budget G sym thin hk m bd h)
    intro a b ne
    obtain ⟨f,hf,hb,ef⟩ := bd a b ne
    refine ⟨f,hf,hb,ef.trans ?_⟩
    have he : 1 ≤ k^3 := Nat.one_le_pow 3 k hk
    exact_mod_cast (by omega : m ≤ 9*k^3)

open Classical
noncomputable def ball (b : V) : ℕ → Finset V
  | 0 => {b}
  | n+1 => ball b n ∪ univ.filter (adj G (ball b n))

lemma center (b : V) (n : ℕ) : b ∈ ball G b n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => rw [ball]; exact mem_union_left _ ih

lemma ball_conn (b : V) (n : ℕ) : conn G (ball G b n) := by
  induction n with
  | zero => exact one G b
  | succ n ih =>
    rw [ball]
    exact grow G _ _ ih fun v hv => (mem_filter.mp hv).2

lemma larger (b : V) (n : ℕ) : ball G b n ⊆ ball G b (n+1) := by
  rw [ball.eq_2]
  exact subset_union_left

lemma absorb {b u v : V} (n : ℕ) (hu : u ∈ ball G b n) (hv : v ∈ G u) :
    v ∈ ball G b (n+1) := by
  rw [ball.eq_2]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,hu,hv⟩)

/- Rational Dirichlet witness for R(a,b) ≥ d/(10 k^5), where the
ball hypothesis is exactly that no walk of length < d joins b to a. -/
include sym thin hk in
theorem comparison (a b : V) (d : ℕ) (_hd : 0 < d) (ha : a ∉ ball G b (d-1)) :
    ∃ f, f a = 1 ∧ f b = 0 ∧ (d:ℚ)*E G f ≤ 20*(k:ℚ)^5 := by
  have bd := bounded G sym thin hk
  have kn : (1:ℚ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℚ) < k := by linarith
  have k3 : (k:ℚ)^3 ≤ (k:ℚ)^5 := by
    have h : 1 ≤ (k:ℚ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (pow_pos kp 3).le]
  by_cases h : d ≤ 2
  · obtain ⟨f,h1,h0,he⟩ := bd a b (by rintro rfl; exact ha (center G _ _))
    refine ⟨f,h1,h0,?_⟩
    have ht : (d:ℚ) ≤ 2 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right ht (nn G f),pow_pos kp 5]
  let n := d-1
  let B := fun j => ball G b (j-1)
  have dn : d = n+1 := by unfold n; omega
  have ha' : a ∉ ball G b n := ha
  have n2 : 2 ≤ n := by omega
  have avoid (v) (hv : v ∈ G a) (he : v ∈ B n) : v = b := by
    have h' := absorb G (n-1) he ((sym _ _).mp hv)
    rw [Nat.sub_add_cancel (by omega)] at h'
    contradiction
  have step (i : ℕ) : B i ⊆ B (i+1) := by
    cases i with
    | zero => exact Subset.rfl
    | succ i => exact larger G b i
  have thick (i : ℕ) (v) (hv : v ∈ B i) (hn : v ≠ b) : G v ⊆ B (i+1) := by
    cases i with
    | zero => exact (hn (mem_singleton.mp hv)).elim
    | succ i => exact fun _ h => absorb G i hv h
  have sm (j : ℕ) (_ : j < n) (u) (hu : u ∈ G b) (he : u ∉ B (j+1)) : (j:ℚ)^2 ≤ 1 := by
    cases j with
    | zero => norm_num
    | succ j => exact (he (absorb G j (center G b j) hu)).elim
  have sg (he : a ∈ G b) : (n:ℚ)^2 ≤ 1 := by
    have ht := absorb G (n-1) (center G b _) he
    rw [Nat.sub_add_cancel (by omega)] at ht
    contradiction
  obtain ⟨f,hf,hb,ef⟩ := profile G sym thin
    (mul_nonneg (by norm_num) (pow_pos kp 3).le) bd hk a b B
    (fun _ => center G _ _) (fun _ => ball_conn G _ _) step thick 1 zero_le_one n sm
    (fun h => ha' (by
      have := larger G b (n-1) h
      rwa [Nat.sub_add_cancel (by omega)] at this)) avoid sg
  have hn : (2:ℚ) ≤ n := by exact_mod_cast n2
  have np : (0:ℚ) < n := by linarith
  refine ⟨fun x => f x / n,by simp only [hf,div_self np.ne'],by simp [hb],?_⟩
  have k5 : (k:ℚ) ≤ (k:ℚ)^5 := by nlinarith [mul_le_mul_of_nonneg_left (show (1:ℚ) ≤ (k:ℚ)^2 by nlinarith) kp.le]
  have aux : E G f ≤ 13*(n:ℚ)*k^5 := by
    have hnk : 1 ≤ (n:ℚ)*k := by nlinarith
    linarith [mul_le_mul_of_nonneg_left k5 np.le]
  have hd' : 13*(d:ℚ) ≤ 20*n := by rw [dn,Nat.cast_succ]; linarith
  rw [scale,← mul_div_assoc,div_le_iff₀ (pow_pos np _)]
  linarith only [mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α := ℚ) d),
    mul_le_mul_of_nonneg_right hd' (mul_pos np (pow_pos kp 5)).le]
end Cover.Voltage
