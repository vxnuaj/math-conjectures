import Covering.Alphabet

/-! Project letters modulo R. A complete block of R letters projects
bijectively, and each residual letter is kept in a singleton block. -/
open Finset Classical
noncomputable section
namespace Cube.Tiles
variable {n q R : ℕ} [NeZero R] {x y : Word n q} {D : Finset (Fin n)}

def residue (R : ℕ) [NeZero R] (a : Fin q) : Fin R :=
  ⟨a.val % R,Nat.mod_lt _ (NeZero.pos _)⟩

def complete (R : ℕ) (a : Fin q) : Prop := a.val / R < q / R

def key (R : ℕ) (a : Fin q) : ℕ ⊕ Fin q :=
  if complete R a then .inl (a.val/R) else .inr a

omit [NeZero R] in
lemma complete_iff {a b : Fin q} (h : key R a = key R b) :
    complete R a ↔ complete R b := by
  by_cases ha : complete R a <;> by_cases hb : complete R b <;> simp_all [key]

omit [NeZero R] in
lemma singleton {a b : Fin q} (h : key R a = key R b) (hb : ¬complete R b) : a = b := by
  have ha := mt (complete_iff h).mp hb
  simpa [key,ha,hb] using h

lemma unique {a b : Fin q} (h : key R a = key R b) (he : residue R a = residue R b) :
    a = b := by
  by_cases hb : complete R b
  · have ha := (complete_iff h).mpr hb
    have h1 : a.val/R = b.val/R := by simpa [key,ha,hb] using h
    have h2 : a.val%R = b.val%R := congrArg Fin.val he
    apply Fin.ext
    rw [← Nat.mod_add_div a.val R,h1,h2,Nat.mod_add_div]
  exact singleton h hb

lemma replace {a : Fin q} (ha : complete R a) (b : Fin R) :
    ∃ c : Fin q, key R c = key R a ∧ residue R c = b := by
  have hr : 0 < R := NeZero.pos _
  have h1 : b.val+R*(a.val/R) < q := by
    have h2 := Nat.mul_le_mul_left R (show a.val/R+1 ≤ q/R from ha)
    rw [mul_add,mul_one] at h2
    have h3 := Nat.mul_div_le q R
    omega
  let c : Fin q := ⟨_,h1⟩
  have h2 : c.val/R = a.val/R := by
    rw [show c.val = b.val+R*(a.val/R) from rfl,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt b.isLt,zero_add]
  have hc : complete R c := h2.trans_lt ha
  refine ⟨c,by simp [key,hc,ha,h2],Fin.ext ?_⟩
  change (b.val+R*(a.val/R))%R = b.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

def code (R : ℕ) (x : Word n q) := key R ∘ x

def free (R : ℕ) (D : Finset (Fin n)) (x : Word n q) :=
  D.filter fun i => complete R (x i)

def tile (R : ℕ) (D : Finset (Fin n)) (x : Word n q) :=
  (face D x).filter fun y => code R y = code R x

def project (z : Word n R) (x : Word n q) : Word n R :=
  z + (residue R ∘ x)

omit [NeZero R] in
lemma free_eq (D : Finset (Fin n)) (h : code R y = code R x) :
    free R D y = free R D x := by
  ext i
  simp only [free,mem_filter]
  exact and_congr_right fun _ => complete_iff (congrFun h i)

lemma projects (z : Word n R) (h : y ∈ tile R D x) :
    project z y ∈ face (free R D x) (project z x) := by
  obtain ⟨hy,hc⟩ := mem_filter.mp h
  apply onFace.mpr
  intro i hi
  have he : y i = x i := by
    by_cases hd : i ∈ D
    · exact singleton (congrFun hc i : key R (y i) = key R (x i))
        (fun hf => hi (mem_filter.mpr ⟨hd,hf⟩))
    exact onFace.mp hy i hd
  simp [project,he]

lemma unique_on (z : Word n R) (D : Finset (Fin n)) (x : Word n q) :
    Set.InjOn (project (q:=q) z) ↑(tile R D x) := by
  intro u hu v hv he
  have e := ((mem_filter.mp hu).2).trans ((mem_filter.mp hv).2).symm
  funext i
  apply unique (congrFun e i : key R (u i) = key R (v i))
  exact add_left_cancel (show z i + residue R (u i) = z i + residue R (v i) from congrFun he i)

lemma exists_on {z a : Word n R} (ha : a ∈ face (free R D x) (project z x)) :
    ∃ y ∈ tile R D x, project z y = a := by
  have h (i : Fin n) :
      ∃ c : Fin q, key R c = key R (x i) ∧ z i + residue R c = a i ∧
        (i ∉ D → c = x i) := by
    by_cases hi : i ∈ free R D x
    · obtain ⟨h1,h2⟩ := mem_filter.mp hi
      obtain ⟨c,hc,he⟩ := replace h2 (a i-z i)
      exact ⟨c,hc,by rw [he,add_sub_cancel],fun h => (h h1).elim⟩
    exact ⟨x i,rfl,(onFace.mp ha i hi).symm,fun _ => rfl⟩
  choose y hy he hs using h
  exact ⟨y,mem_filter.mpr ⟨onFace.mpr hs,funext hy⟩,funext he⟩

end Cube.Tiles
