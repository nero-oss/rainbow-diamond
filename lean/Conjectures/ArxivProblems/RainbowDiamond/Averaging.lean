import Conjectures.ArxivProblems.RainbowDiamond.BlockGram
import Conjectures.ArxivProblems.RainbowDiamond.Expansion
import Conjectures.ArxivProblems.RainbowDiamond.Setup

/-
Finish the local cost certificate and make the block expressions homogeneous.
In the latter system each k-point coefficient has total degree five minus k.
-/

/- RdFChecks -/

section

namespace RD.FC

set_option maxHeartbeats 100000000 in
theorem verify20 : check2 3 pos20 neg20 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify21 : check2 3 pos21 neg21 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify22 : check2 3 pos22 neg22 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify23 : check2 3 pos23 neg23 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify24 : check2 3 pos24 neg24 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify30 : check3 3 pos30 neg30 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify31 : check3 3 pos31 neg31 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify32 : check3 3 pos32 neg32 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify33 : check3 3 pos33 neg33 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify41 : check4 3 pos41 neg41 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify42 : check4 3 pos42 neg42 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify51 : check5 3 pos51 neg51 = true := by decide +kernel

end RD.FC

end

/- RdFValid -/

section

namespace RD
open FC

set_option maxHeartbeats 3500000 in
theorem fvalid (d : ℕ) (hd : 4 ≤ d) : ∃ w : FC.Weights, FC.Valid w d := by
  let u : ℝ := d - 4
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hd)
  have he : (d : ℝ) = u+4 := by unfold u; ring
  refine ⟨wt u, ⟨by simp only [wt]; positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [wt]; positivity
  · intro a; simp only [wt]; positivity
  · intro a; simp only [wt]; positivity
  · intro a; simp only [wt]; positivity
  · simp only [wt]; positivity
  · intro a; simp only [wt]; positivity
  · intro a
    simp only [wt]
    apply Gram.add
    · exact Gram.smul (A := fun x y => (ZG.fp a 0 x y : ℝ) - ZG.fm a 0 x y) (ZG.fgram a 0) (pow_nonneg hu 0)
    · exact Gram.smul (A := fun x y => (ZG.fp a 1 x y : ℝ) - ZG.fm a 1 x y) (ZG.fgram a 1) (pow_nonneg hu 1)
  · unfold theta
    rw [he]
    exact price u hu
  · rw [he, FC.eq2]
    exact Good2.add (Good2.add (Good2.add (Good2.add (Good2.smul (good2_check (by decide) verify20) (pow_nonneg hu 0))
      (Good2.smul (good2_check (by decide) verify21) (pow_nonneg hu 1)))
      (Good2.smul (good2_check (by decide) verify22) (pow_nonneg hu 2)))
      (Good2.smul (good2_check (by decide) verify23) (pow_nonneg hu 3)))
      (Good2.smul (good2_check (by decide) verify24) (pow_nonneg hu 4))
  · rw [he, FC.eq3]
    exact Good3.add (Good3.add (Good3.add (Good3.smul (good3_check (by decide) verify30) (pow_nonneg hu 0))
      (Good3.smul (good3_check (by decide) verify31) (pow_nonneg hu 1)))
      (Good3.smul (good3_check (by decide) verify32) (pow_nonneg hu 2)))
      (Good3.smul (good3_check (by decide) verify33) (pow_nonneg hu 3))
  · rw [he, FC.eq4]
    exact Good4.add (Good4.add (Good4.smul (good4_check (by decide) verify40) (pow_nonneg hu 0))
      (Good4.smul (good4_check (by decide) verify41) (pow_nonneg hu 1)))
      (Good4.smul (good4_check (by decide) verify42) (pow_nonneg hu 2))
  · rw [he, FC.eq5]
    exact Good5.add (Good5.smul (good5_check (by decide) verify50) (pow_nonneg hu 0))
      (Good5.smul (good5_check (by decide) verify51) (pow_nonneg hu 1))

end RD

end

/- RdTHom -/

section

namespace RD.TC
noncomputable section

def hbase (w : Weights) (s u v : ℝ) (k p : ℕ) : ℝ :=
  -u*w.N k p - (s+v)*w.B k p + v*w.I k p

def hbase2 (w : Weights) (s u v : ℝ) (k p : ℕ) : ℝ :=
  -(9*s*(s+v))*w.H k p - (320*(s+v)*u-43*s*(s+v))*w.C k p +
  (3*(433*s+70*v)*(s+v))*w.M k p

def hr1 (w : Weights) (s u v : ℝ) : ℝ := hbase w s u v 1 0 + hbase2 w s u v 1 0

def hr2 (w : Weights) (s u v : ℝ) (a : ℕ) : ℝ :=
  hbase w s u v 2 a + hbase2 w s u v 2 a + one w 1 0 a

def hr3 (w : Weights) (s u v : ℝ) (a b c : ℕ) : ℝ :=
  hbase w s u v 3 (c3 a b c) + one w 2 a b + two w 1 0 c - w.Z1 a b + w.P3 * bad3 a b c

theorem hom1 (w : Weights) (s u : ℝ) : r1 w s u = hr1 w s u 1 := by
  simp only [r1, hr1, hbase, hbase2, base, base2, one_mul, mul_one]

theorem hom2 (w : Weights) (s u : ℝ) : r2 w s u = hr2 w s u 1 := by
  funext a
  simp only [r2, hr2, hbase, hbase2, base, base2, one_mul, mul_one]

theorem hom3 (w : Weights) (s u : ℝ) : r3 w s u = hr3 w s u 1 := by
  funext a b c
  simp only [r3, hr3, hbase, base, one_mul]

end
end RD.TC

end
