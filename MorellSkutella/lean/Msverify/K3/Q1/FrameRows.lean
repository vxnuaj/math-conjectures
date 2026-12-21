/-
Boundary rows on actual retained intervals. Only omitted zero-target
entries can separate a retained segment from a full one.
-/
import Msverify.K3.Q1.Multipliers

namespace Msverify.K3.Q1.Word.Shape
noncomputable section

variable {A : Type*} {w : Shape A}

def mass (u : List (Atom A)) (g : Group) (y : Values A) :=
  net (u.map Sum.inr) (y g)

def total (u : List (Atom A)) (y : Values A) :=
  mass u .pair y + mass u .third y

@[simp] theorem mass_nil (g : Group) (y : Values A) : mass [] g y = 0 := by
  simp [mass, net]

@[simp] theorem total_nil (y : Values A) : total [] y = 0 := by
  simp [total]

theorem net_append (l r : List (Slot A)) (f : A → ℝ) :
    net (l ++ r) f = net l f + net r f := by
  simp [net]

theorem mass_append (l r : List (Atom A)) (g : Group) (y : Values A) :
    mass (l ++ r) g y = mass l g y + mass r g y := by
  simp [mass, net_append]

theorem total_append (l r : List (Atom A)) (y : Values A) :
    total (l ++ r) y = total l y + total r y := by
  simp only [total, mass_append]
  ring

theorem omitted {l : List (Slot A)} (hs : ∀ t ∈ l, t ∈ w.word) (g : Group) :
    w.Mix (fun y => net l (y g) - mass (l.filterMap keep) g y) := by
  induction l with
  | nil => simpa [net] using (Mix.zero (w := w))
  | cons t l ih =>
    specialize ih (fun a ha => hs a (by simp [ha]))
    cases t with
    | inl a =>
      have hn : w.Mix (fun y => y g a) := .single (.low (hs (.inl a) (by simp)) g)
      apply (hn.add ih).congr
      intro y
      simp [net, keep, signed, mass]
      ring
    | inr a =>
      apply ih.congr
      intro y
      simp [net, keep, mass]

theorem pre_mix {u} (hu : ListPrefix u w.retained) (g : Group) :
    w.Mix (fun y => w.width g - w.start g - mass u g y) := by
  obtain ⟨_,hs⟩ := hu
  obtain ⟨l,r,h,h1,_⟩ := List.filterMap_eq_append_iff.mp hs
  have hm := omitted (w := w) (l := l) (fun a ha => by rw [h]; simp [ha]) g
  apply ((Mix.single (.upper h g)).add hm).congr
  intro y
  rw [h1]
  ring

theorem infix_mix {u} (hu : ListInfix u w.retained) (g : Group) :
    w.Mix (fun y => w.width g - mass u g y) := by
  obtain ⟨_,_,hs⟩ := hu
  obtain ⟨pre,r,h,hpre,_⟩ := List.filterMap_eq_append_iff.mp hs
  obtain ⟨l,mid,hp,_,hmid⟩ := List.filterMap_eq_append_iff.mp hpre
  subst pre
  have hleft : w.word = l ++ (mid ++ r) := by rw [h, List.append_assoc]
  have hm := omitted (w := w) (l := mid) (fun a ha => by rw [h]; simp [ha]) g
  apply (((Mix.single (.upper h g)).add (.single (.lower hleft g))).add hm).congr
  intro y
  rw [hmid, net_append]
  ring

theorem suffix_mix {u} (hu : ListSuffix u w.retained) (g : Group) :
    w.Mix (fun y => w.finish g - mass u g y) := by
  obtain ⟨_,hs⟩ := hu
  obtain ⟨l,r,h,_,h1⟩ := List.filterMap_eq_append_iff.mp hs
  have hm := omitted (w := w) (l := r) (fun a ha => by rw [h]; simp [ha]) g
  apply (((Mix.single (.endRow g)).add (.single (.lower h g))).add hm).congr
  intro y
  rw [h, net_append, h1]
  ring

theorem global_mix (w : Shape A) (g : Group) :
    w.Mix (fun y => w.finish g - w.start g - mass w.retained g y) := by
  have hm := omitted (w := w) (l := w.word) (fun _ ha => ha) g
  apply ((Mix.single (.endRow g)).add hm).congr
  intro y
  unfold retained
  ring

theorem width_sum (w : Shape A) : w.width .pair + w.width .third = w.p.C := by
  unfold width Parameters.C
  ring

theorem start_sum (w : Shape A) :
    w.start .pair + w.start .third = sourceLevel w.p w.src := by
  cases hs : w.src <;> simp [start, sourceLevel, hs, w.width_sum]

/-- Each ordinary aligned segment has a combination realizing the
difference between actual signed mass and score. -/
def Ordinary (w : Shape A) (u : List (Atom A)) (s : ℝ) : Prop :=
  w.Mix (fun y => total u y - s)

/-- For an entirely open segment also retain β times signed third mass. -/
def Opened (w : Shape A) (u : List (Atom A)) (s : ℝ) : Prop :=
  w.Mix (fun y => total u y + w.p.beta * mass u .third y - s)

variable {u v : List (Atom A)} {s t : ℝ}

theorem Ordinary.empty (w : Shape A) : w.Ordinary [] 0 := by
  exact (Mix.zero (w := w)).congr (by simp)

theorem Opened.empty (w : Shape A) : w.Opened [] 0 := by
  exact (Mix.zero (w := w)).congr (by simp)

theorem Ordinary.add (hs : w.Ordinary u s) (ht : w.Ordinary v t) :
    w.Ordinary (u ++ v) (s + t) := by
  apply (Mix.add hs ht).congr
  intro y
  rw [total_append]
  ring

theorem Opened.add (hs : w.Opened u s) (ht : w.Opened v t) :
    w.Opened (u ++ v) (s + t) := by
  apply (Mix.add hs ht).congr
  intro y
  rw [total_append, mass_append]
  ring

theorem Opened.close (hs : w.Opened u s) (hu : ListInfix u w.retained) :
    w.Ordinary u (s - w.p.beta) := by
  apply (Mix.add hs ((infix_mix hu .third).scale w.p.beta_nonneg)).congr
  intro y
  simp only [width]
  ring

theorem Ordinary.pre (hs : w.Ordinary u s) (hu : ListPrefix u w.retained) :
    w.Mix (fun _ => w.p.C - (sourceLevel w.p w.src + s)) := by
  apply (Mix.add hs ((pre_mix hu .pair).add (pre_mix hu .third))).congr
  intro y
  unfold total
  rw [← w.width_sum, ← w.start_sum]
  ring

theorem Ordinary.internal (hs : w.Ordinary u s) (hu : ListInfix u w.retained) :
    w.Mix (fun _ => w.p.C - s) := by
  apply (Mix.add hs ((infix_mix hu .pair).add (infix_mix hu .third))).congr
  intro y
  unfold total
  rw [← w.width_sum]
  ring

theorem Ordinary.last (hs : w.Ordinary u s) (hu : ListSuffix u w.retained) :
    w.Mix (fun _ => w.H - s) := by
  apply (Mix.add hs ((suffix_mix hu .pair).add (suffix_mix hu .third))).congr
  intro y
  unfold total
  rw [← w.terminal_finish]
  ring

theorem Ordinary.whole (hs : w.Ordinary w.retained s) :
    w.Mix (fun _ => w.H - (sourceLevel w.p w.src + s)) := by
  apply (Mix.add hs ((w.global_mix .pair).add (w.global_mix .third))).congr
  intro y
  unfold total
  rw [← w.terminal_finish, ← w.start_sum]
  ring

/-- Ordinary prefix then an open suffix. The group-three suffix
begins at the opening position, even when the prefix is nonempty. -/
theorem Ordinary.thread (hs : w.Ordinary u s) (ht : w.Opened v t)
    (hu : ListSuffix (u ++ v) w.retained) :
    w.Mix (fun _ => pc1ThreadBoundary w.p (w.term 0) (w.term 1) (w.term 2) - (s+t)) := by
  have hv : ListSuffix v w.retained := by
    obtain ⟨l,h⟩ := hu
    exact ⟨l ++ u, by rw [h, List.append_assoc]⟩
  have hb := (suffix_mix hu .pair).add (suffix_mix hu .third)
  apply (((Mix.add hs ht).add hb).add ((suffix_mix hv .third).scale w.p.beta_nonneg)).congr
  intro y
  change _ = w.H + (if w.term 2 then w.p.beta else 0) - (s+t)
  unfold total
  rw [← w.terminal_finish, w.terminal_third, mass_append, mass_append]
  split <;> ring

theorem Mix.le_of_no_certificate {s t : ℝ}
    (h : w.Mix (fun _ => t - s)) (hc : ¬ w.certificate) : s ≤ t :=
  le_of_not_gt fun hlt => hc ⟨t - s, sub_neg.mpr hlt, h⟩

end
end Msverify.K3.Q1.Word.Shape
