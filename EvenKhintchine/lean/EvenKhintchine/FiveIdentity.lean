import EvenKhintchine.FiveWitness

noncomputable section
namespace EK.Five

def homogeneous (r t : ℝ) (e : ES) :=
  (t^2/8+1/2)*e.t^5 - (c1 r t*e.t^5+c2 r t*m4 e*e.t^3+
    c3 r t*m6 e*e.t^2+c4 r t*m8 e*e.t+c5 r t*m10 e)

def chain (a b c f g : ℝ) : ES :=
  ES.add (a+b+c+f+g) (ES.add (b+c+f+g) (ES.add (c+f+g) (ES.add (f+g) (ES.add g ⟨0,0,0,0,0⟩))))

def mainGap (x a b c f g : ℝ) :=
  let u := a+2*b+3*c+4*f+5*g
  let v := (a+b+c+f+g)^2 + (b+c+f+g)^2 + (c+f+g)^2 + (f+g)^2 + g^2
  2*x^2*(v-u^2/4)*u^3 + x*(1-x)*((a^2+c^2+g*u)*u^3+b^2*(c+f+g)*u^2)/200

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem polynomial_identity (x d a b c f g : ℝ) :
    homogeneous (1+d) (2+2*x) (chain a b c f g) =
      mainGap x a b c f g + residue x d a b c f g := by
  simp only [homogeneous,chain,ES.add,c1,c2,c3,c4,c5,m4,m6,m8,m10,mainGap,residue,
    cone0,cone1,cone2,cone3]
  ring

end EK.Five
