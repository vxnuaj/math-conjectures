import EvenKhintchine.SliceCore0
import EvenKhintchine.SliceRegion

noncomputable section
namespace EK.Slice

def initial (N L B : ℝ) := (N+1)*B-4*L
def rate (q : ℝ) := 14/100+29/100*q
def initialFee (q : ℝ) := 8/9+10/9*q
def largeBudget (q L B H : ℝ) := rate q*H+15/2*L-initialFee q*B

def stepRatio (N k : ℝ) := (N-(k+2))/(N+k)
def firstFour (N : ℝ) (f : ℝ → ℝ) :=
  stepRatio N 1*(f 3+stepRatio N 3*(f 5+stepRatio N 5*(f 7+stepRatio N 7*f 9)))

def spare (q L H k : ℝ) :=
  16/5*(7/8+(if k=3 then 8/5 else 12/5)*q)*L+
    ((1-q)*(1/k^2-17/10/k^4)-17/20*q/k^3)*H

def smallBudget (N q L H : ℝ) := 79/20*L+firstFour N (spare q L H)

def common (N : ℝ) := (N+1)*(N+3)*(N+5)*(N+7)

def fourNumerator (N : ℝ) (f : ℝ → ℝ) :=
  (N-3)*((N+3)*(N+5)*(N+7)*f 3+
    (N-5)*((N+5)*(N+7)*f 5+
    (N-7)*((N+7)*f 7+(N-9)*f 9)))

theorem clear_four {N : ℝ} (hN : 0 ≤ N) (f : ℝ → ℝ) :
    common N*firstFour N f = fourNumerator N f := by
  unfold firstFour fourNumerator common stepRatio
  field_simp
  ring

def short0 (N : ℝ) (u : ℕ → ℝ) := (-3070*core0 N u+4683*core1 N u+1208*core2 N u)/10000
def short1 (N : ℝ) (u : ℕ → ℝ) := (3010*core0 N u+2192*core1 N u+414*core2 N u)/10000

theorem small_mix (N q L H : ℝ) :
    smallBudget N q L H = (1-q)*smallBudget N 0 L H+q*smallBudget N 1 L H := by
  unfold smallBudget firstFour spare
  ring

end EK.Slice
