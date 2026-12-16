/- Lean kernel checks for the short numerical arguments. No analytic theorem
   or large coefficient array is assumed formalized. Only Lean core is used. -/
import Init

namespace Sharp
abbrev Q := Rat
def firstNorm : Q := 2^2 - 2*2*1 + (1 + 1/2 : Q)
def firstMass (z : Q) := (4*z - 2*z^2 + z^3/3)/8
theorem nine_tenths :
    firstNorm = 3/2 ∧ firstMass (4/5)/firstNorm = 196/1125 ∧
    firstMass (4/5)/firstNorm - 1/6 = 17/2250 ∧
    1/6 < firstMass (4/5)/firstNorm := by decide +kernel

def prod4 (a b c d : Q) := 4*a-7*b+6*c+2*d
def q4 := prod4 (prod4 1 1 (1/2) (1/2)) (prod4 1 (3/2) (5/6) (5/6))
    (prod4 (1/2) (5/6) (1/2) (5/12)) (prod4 (1/2) (5/6) (5/12) (2/3))
def J (n : Nat) (z : Q) : Q := z^(n+1)/((n+1:Q)*8^(n+1))
def moment (k : Nat) (z : Q) : Q :=
  8^k*(J k z + J (k+1) z + J (k+2) z + J (k+3) z)
def lower4 (z : Q) : Q :=
 (16*moment 0 z - 56*moment 1 z + 81*moment 2 z - 56*moment 3 z +
  50/3*moment 4 z)/q4
theorem four_terms :
    q4 = 17/6 ∧ 8*(1-233/250:Q) = 68/125 ∧
    lower4 (68/125) = 16719835857871673/100135803222656250 ∧
    lower4 (68/125) > 1/6 ∧
    lower4 (68/125) - lower4 (1/10000) > 1/6 := by decide +kernel

/- These are comparisons of reported integers only. The Python checkers
   prove the connection to the printed larger coefficient lists. -/
theorem table_floor :
    (1/6:Q) < 166668767/1000000000 ∧
    (1/6:Q) < 166672464/1000000000 ∧
    (1/6:Q) < 166674711/1000000000 := by decide +kernel

#print axioms nine_tenths
#print axioms four_terms
#print axioms table_floor
end Sharp
