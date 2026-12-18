import Conjectures.ArxivProblems.RainbowDiamond.Reduction
import Conjectures.ArxivProblems.RainbowDiamond.Obstruction

/-
Runze Wang, Proper edge coloring with rainbow diamonds, Conjecture 1.4.
The conjecture is stated in arXiv 2606.06831. The proof uses a critical
conflict graph, two matching obstructions and exact finite counts.
-/

theorem Conjectures.ArxivProblems.RainbowDiamond : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], ∃ c : G.edgeSet → Fin ((G.maxDegree+1).choose 2),
    (∀ u v w (h : G.Adj u v) (g : G.Adj u w), v ≠ w → c ⟨s(u,v),G.mem_edgeSet.mpr h⟩ ≠ c ⟨s(u,w),G.mem_edgeSet.mpr g⟩) ∧ ∀ a b x y (h : G.Adj a x) (g : G.Adj b y), G.Adj a b → G.Adj a y → G.Adj b x → x ≠ y → c ⟨s(a,x),G.mem_edgeSet.mpr h⟩ ≠ c ⟨s(b,y),G.mem_edgeSet.mpr g⟩) := by
  exact RD.main RD.fvalid RD.tvalid
