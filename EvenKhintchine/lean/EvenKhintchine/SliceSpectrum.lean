import EvenKhintchine.LatticeBase

/-! Extracting the symmetric Fourier coefficients of a function of the walk.
The recursion works on the whole cube, including empty layers. -/
noncomputable section
namespace EK.Slice
open Lattice Cube Real

def smooth (f : ℝ → ℝ) (x : ℝ) := (f (1+x)+f (-1+x))/2
def delta (f : ℝ → ℝ) (x : ℝ) := (f (1+x)-f (-1+x))/2
def iter (j : ℕ) (f : ℝ → ℝ) := delta^[j] f
def expect (n : ℕ) (f : ℝ → ℝ) := avg (fun s : Signs n => f (walk s))

def Spectrum (n : ℕ) (f : ℝ → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ (m j : ℕ), n=m+j → expect m (iter j f) = v j

def spike (k x : ℝ) := if x=k then (1:ℝ) else 0
def mass (n : ℕ) (k : ℝ) := expect n (spike k)
def coefficient (n : ℕ) (k : ℝ) (j : ℕ) := expect (n-j) (iter j (spike k))

theorem spectrum (n : ℕ) (k : ℝ) : Spectrum n (spike k) (coefficient n k) := by
  intro m j h
  unfold coefficient
  rw [show n-j=m by omega]

variable {n m : ℕ} {f : ℝ → ℝ} {v : ℕ → ℝ}

theorem expect_step (n : ℕ) (f : ℝ → ℝ) : expect n (smooth f) = expect (n+1) f := by
  unfold expect
  rw [avg_step (n:=n)]
  simp [smooth,walk_step,sign]

theorem smooth_comm (f : ℝ → ℝ) : smooth (delta f) = delta (smooth f) := by
  funext x
  unfold smooth delta
  rw [show -1+(1+x)=1+(-1+x) by ring]
  ring_nf

theorem iter_next (j : ℕ) (f : ℝ → ℝ) : iter (j+1) f = delta (iter j f) :=
  Function.iterate_succ_apply' .. 

theorem iter_smooth (j : ℕ) (f : ℝ → ℝ) : iter j (smooth f) = smooth (iter j f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_next,ih,iter_next,smooth_comm]

theorem Spectrum.succ (h : Spectrum (n+1) f v) : Spectrum n (smooth f) v := by
  intro m j eq
  rw [iter_smooth,expect_step]
  exact h _ _ (by omega)

theorem Spectrum.bump (h : Spectrum (n+1) f v) :
    Spectrum n (delta f) (fun j => v (j+1)) := by
  intro m j eq
  exact h _ (j+1) (by omega)

theorem Spectrum.first (h : Spectrum n f v) : expect n f = v 0 := h n 0 rfl

theorem coefficient_zero (n : ℕ) (k : ℝ) : coefficient n k 0 = mass n k := rfl

theorem difference_rule (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iter (j+1) (fun t => t*f t) x =
      x*iter (j+1) f x+((j:ℝ)+1)*smooth (iter j f) x := by
  induction j generalizing x with
  | zero =>
    rw [iter_next,iter_next]
    change delta (fun t => t*f t) x = x*delta f x+((↑(0:ℕ):ℝ)+1)*smooth f x
    unfold delta smooth
    norm_num;ring
  | succ j ih =>
    rw [iter_next (j+1),iter_next (j+1)]
    simp only [delta,ih]
    rw [iter_next j f,smooth_comm]
    push_cast
    unfold delta smooth
    ring_nf

theorem iter_spike (j : ℕ) (k x : ℝ) :
    iter j (fun t => t*spike k t) x = k*iter j (spike k) x := by
  induction j generalizing x with
  | zero =>
    change x*spike k x=k*spike k x
    unfold spike;split <;> simp_all
  | succ j ih =>
    simp only [iter_next,delta,ih]
    ring

theorem exchange_walk (f : ℝ → ℝ) (m : ℕ) :
    expect (m+1) (fun t => t*f t) = ((m:ℝ)+1)*expect m (delta f) :=
  exchange f m

theorem coeff_first {n : ℕ} (hn : 0 < n) (k : ℝ) :
    (n:ℝ)*coefficient n k 1=k*mass n k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := exchange_walk (spike k) m
  have h (x : ℝ) : x*spike k x=k*spike k x := iter_spike 0 k x
  simp only [expect,h,avg_mul] at he
  simpa [mass,coefficient,expect,iter] using he.symm

theorem coeff_step (n j : ℕ) (hj : j+2 ≤ n) (k : ℝ) :
    ((n:ℝ)-(j+1))*coefficient n k (j+2) =
      k*coefficient n k (j+1)-((j:ℝ)+1)*coefficient n k j := by
  obtain ⟨m,hm⟩ : ∃ m, n=m+(j+2) := ⟨n-(j+2),by omega⟩
  let f := spike k
  have he (x : ℝ) : x*iter (j+1) f x =
      k*iter (j+1) f x-((j:ℝ)+1)*smooth (iter j f) x := by
    have hh := difference_rule j (spike k) x
    rw [iter_spike] at hh
    unfold f
    linarith only [hh]
  have h := exchange_walk (iter (j+1) f) m
  have hh : k*expect (m+1) (iter (j+1) f)-((j:ℝ)+1)*expect (m+1) (smooth (iter j f)) =
      ((m:ℝ)+1)*expect m (iter (j+2) f) := by
    simp only [expect,he,avg_sub,avg_mul] at h
    rw [iter_next (j+1)]
    exact h
  unfold f at hh
  rw [expect_step,spectrum n k _ _ (by omega : n=m+1+(j+1)),
    spectrum n k _ _ (by omega : n=m+1+1+j),spectrum n k _ _ hm] at hh
  have hn : (n:ℝ)=m+(j+2) := by exact_mod_cast hm
  rw [show (n:ℝ)-(j+1)=m+1 by linarith]
  exact hh.symm

end EK.Slice
