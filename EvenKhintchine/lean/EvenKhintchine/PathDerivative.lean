import EvenKhintchine.PathSlope

noncomputable section
namespace EK.Lattice
open Real Set Finset Cube Filter Topology
variable {m : ℕ} {q t k : ℝ}

theorem deriv_off {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (he : Even m)
    (hd : ∀ k, 2 ≤ k → HasDerivAt (fun x => f x k) (g k) t) :
    HasDerivAt (fun x => off m (f x)) (off m g) t := by
  have h (s : Signs m) : HasDerivAt
      (fun x => if walk s = 0 then 0 else f x |walk s|)
      (if walk s = 0 then 0 else g |walk s|) t := by
    by_cases hs : walk s = 0
    · simpa only [hs,if_true] using hasDerivAt_const t (0:ℝ)
    · simpa only [if_neg hs] using hd _ (walk_gap he s hs)
  exact (HasDerivAt.fun_sum (u := univ) (fun s _ => h s)).div_const _

def path (m : ℕ) (p t : ℝ) := raised m p t / ((m:ℝ)+t^2)^(p/2)

theorem path_zero (hm : 0 < m) (p : ℝ) : path m p 0 = moment (flat m) p := by
  have hh : raised m p 0 = raw m p := by
    apply avg_congr;intro s;rw [add_zero,sub_zero];ring
  have ht := raw_moment hm (p-2)
  rw [sub_add_cancel,show r (p-2)=p/2 by unfold r;ring] at ht
  rw [path,hh,ht]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  field_simp

theorem path_one (m : ℕ) (p : ℝ) : path m p 1 = moment (flat (m+1)) p := by
  have ht := raw_moment (by omega : 0 < m+1) (p-2)
  rw [sub_add_cancel,show r (p-2)=p/2 by unfold r;ring,Nat.cast_succ] at ht
  rw [path,← raw_step,ht,one_pow];field_simp

theorem path_cont (hm : 0 < m) (hp : 0 < q) : Continuous (path m q) := by
  unfold path raised avg
  fun_prop (disch := first | positivity | right;linarith | intro;positivity)

theorem deriv_twoAt (hk : 2 ≤ k) (ht : t ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun s => twoAt (q+2) s k)
      ((q+2)*t/2*diffPow q k t) t := by
  have h := hasDerivAt_id' t
  have h1 : 0 < k+t := by linarith [ht.1]
  have h2 : 0 < k-t := by linarith [ht.2]
  have h0 := ht.1
  convert! (((h.const_add k).rpow_const (p:=q+2) (.inl h1.ne')).add
    ((h.const_sub k).rpow_const (p:=q+2) (.inl h2.ne'))).div_const 2 using 1
  rw [diffPow,show q+2-1=q+1 by ring]
  field_simp;ring

def raisedD (m : ℕ) (q t : ℝ) :=
  atZero m*((q+2)*t^(q+1)) + off m (fun k => (q+2)*t/2*diffPow q k t)

theorem deriv_raised (he : Even m) (ht : t ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (raised m (q+2)) (raisedD m q t) t := by
  have h1 := (hasDerivAt_rpow_const (x:=t) (p:=q+2) (.inl ht.1.ne')).const_mul (atZero m)
  rw [show q+2-1=q+1 by ring] at h1
  refine (h1.add (deriv_off he (fun _ hk => deriv_twoAt hk ht q))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact raised_off he _ (Ioo_subset_Icc_self hs)

theorem H_identity (he : Even m) (ht : t ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    ((m:ℝ)+t^2)*raisedD m q t - (q+2)*t*raised m (q+2) t = (q+2)*t*H m q t := by
  have h0 := ht.1
  have hh : ((m:ℝ)+t^2)*off m (fun k => (q+2)*t/2*diffPow q k t) -
      (q+2)*t*off m (twoAt (q+2) t) = (q+2)*t*off m (atom m q t) := by
    rw [← off_mul,← off_mul,← off_mul,← off_sub]
    apply off_congr he
    intro k hk
    have h1 : 0 < k+t := by linarith
    have h2 : 0 < k-t := by linarith [ht.2]
    rw [twoAt,atom,twoAt,diffPow,show q+2=q+1+1 by ring,
      rpow_add_one h1.ne' (q+1),rpow_add_one h2.ne' (q+1)]
    field_simp;ring
  rw [raisedD,raised_off he _ (Ioo_subset_Icc_self ht),H,
    show t^(q+2)=t^(q+1)*t by rw [show q+2=q+1+1 by ring,rpow_add_one h0.ne'],
    rpow_add_one h0.ne']
  linarith only [hh]

theorem path_deriv (he : Even m) (ht : t ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (path m (q+2))
      ((q+2)*t/((m:ℝ)+t^2)^(r q+1)*H m q t) t := by
  have h0 := ht.1
  let u := (m:ℝ)+t^2
  have h1 : 0 < u := by unfold u;positivity
  have h2 : 0 < u^(r q) := by positivity
  have hd : HasDerivAt (fun x => ((m:ℝ)+x^2)^(r q)) ((q+2)*t*(u^r q)/u) t := by
    convert! (((hasDerivAt_id' t).pow 2).const_add (m:ℝ)).rpow_const (p:=r q) (.inl h1.ne') using 1
    change _ = _ * u^(r q-1)
    rw [rpow_sub_one h1.ne']
    norm_num;unfold r;ring
  unfold path
  rw [show (q+2)/2=r q by unfold r;ring,rpow_add_one h1.ne']
  convert! (deriv_raised he ht q).div hd h2.ne' using 1
  change _ = (_*u^(r q)-_*_)/(u^(r q))^2
  have hh : u*raisedD m q t - (q+2)*t*raised m (q+2) t = _ := H_identity he ht q
  field_simp
  linarith only [hh]

end EK.Lattice
