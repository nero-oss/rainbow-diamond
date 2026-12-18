import Conjectures.ArxivProblems.RainbowDiamond.Cone0
import Conjectures.ArxivProblems.RainbowDiamond.Cone1
import Conjectures.ArxivProblems.RainbowDiamond.Cone2

/-
Three nonnegative decompositions of (d+1, n, 1) cover the possible sizes n
of the support of a large block of edges. This finishes the second bound.
-/

/- RdTValid -/

section

namespace RD

theorem tvalid (d n : ℕ) (hd : 4 ≤ d) (hlo : d+1 < n) (hhi : 2*n ≤ 3*(d+1)) :
    ∃ w : TC.Weights, TC.Valid w d n := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have lo : (d:ℝ)+1+1 ≤ n := by exact_mod_cast hlo
  have hi : 2*(n:ℝ) ≤ 3*((d:ℝ)+1) := by exact_mod_cast hhi
  by_cases h : 5*n ≤ 6*(d+1)
  · have h' : 5*(n:ℝ) ≤ 6*((d:ℝ)+1) := by exact_mod_cast h
    let z : ℝ := 1/2
    let y : ℝ := (n-d-1)/2 - z
    let x : ℝ := (d+1)/10 - y - z
    refine ⟨_, TC.R0.valid d n x y z ?_ ?_ ?_ ?_ ?_ ?_ h⟩ <;> dsimp [x,y,z] <;> linarith
  have h' : 6*((d:ℝ)+1) < 5*(n:ℝ) := by exact_mod_cast (lt_of_not_ge h)
  by_cases hcut : 2*(n:ℝ) ≤ 3*((d:ℝ)+1)-3
  · let y : ℝ := 1/2
    let z : ℝ := (5*n-6*(d+1))/15
    let x : ℝ := (d+1)/10 - y - z
    refine ⟨_, TC.R1.valid d n x y z ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> dsimp [x,y,z] <;> linarith
  · let x : ℝ := (3*(d+1)-2*n)/6
    let y : ℝ := (d+1)/10 - 1/2
    let z : ℝ := 1/2 - x
    refine ⟨_, TC.R2.valid d n x y z ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> dsimp [x,y,z] <;> linarith

end RD

end
