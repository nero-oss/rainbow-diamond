import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Sum over permutations by inserting one point at a time. A transposition
preserves this sum. A least counterexample in lexicographic order must
pass every test on an initial segment, so the finite checks safely prune other cases.
All pattern digits are bounded by three or four.
-/

/- RdSym -/

section

namespace RD

def sw22 {A : Type} (z : F2 A) (a : ℕ) : A := z a
def roll22 {A : Type} [Add A] (z : F2 A) (a : ℕ) : A :=
  z a + (sw22 z) a
def sym2 {A : Type} [Add A] (z : F2 A) : F2 A := (roll22 z)

def sw32 {A : Type} (z : F3 A) (a b c : ℕ) : A := z a c b
def roll32 {A : Type} [Add A] (z : F3 A) (a b c : ℕ) : A :=
  z a b c + (sw32 z) a b c
def sw33 {A : Type} (z : F3 A) (a b c : ℕ) : A := z b a c
def roll33 {A : Type} [Add A] (z : F3 A) (a b c : ℕ) : A :=
  z a b c + roll32 (sw33 z) a b c
def sym3 {A : Type} [Add A] (z : F3 A) : F3 A := (roll33 (roll32 z))

def sw42 {A : Type} (z : F4 A) (a b c d e f : ℕ) : A := z a c b e d f
def roll42 {A : Type} [Add A] (z : F4 A) (a b c d e f : ℕ) : A :=
  z a b c d e f + (sw42 z) a b c d e f
def sw43 {A : Type} (z : F4 A) (a b c d e f : ℕ) : A := z b a c d f e
def roll43 {A : Type} [Add A] (z : F4 A) (a b c d e f : ℕ) : A :=
  z a b c d e f + roll42 (sw43 z) a b c d e f
def sw44 {A : Type} (z : F4 A) (a b c d e f : ℕ) : A := z a d e b c f
def roll44 {A : Type} [Add A] (z : F4 A) (a b c d e f : ℕ) : A :=
  z a b c d e f + roll43 (sw44 z) a b c d e f
def sym4 {A : Type} [Add A] (z : F4 A) : F4 A := (roll44 (roll43 (roll42 z)))

def sw52 {A : Type} (z : F5 A) (a b c d e f g h i j : ℕ) : A := z a c b e d f h g i j
def roll52 {A : Type} [Add A] (z : F5 A) (a b c d e f g h i j : ℕ) : A :=
  z a b c d e f g h i j + (sw52 z) a b c d e f g h i j
def sw53 {A : Type} (z : F5 A) (a b c d e f g h i j : ℕ) : A := z b a c d f e g i h j
def roll53 {A : Type} [Add A] (z : F5 A) (a b c d e f g h i j : ℕ) : A :=
  z a b c d e f g h i j + roll52 (sw53 z) a b c d e f g h i j
def sw54 {A : Type} (z : F5 A) (a b c d e f g h i j : ℕ) : A := z a d e b c f g h j i
def roll54 {A : Type} [Add A] (z : F5 A) (a b c d e f g h i j : ℕ) : A :=
  z a b c d e f g h i j + roll53 (sw54 z) a b c d e f g h i j
def sw55 {A : Type} (z : F5 A) (a b c d e f g h i j : ℕ) : A := z a b c g h i d e f j
def roll55 {A : Type} [Add A] (z : F5 A) (a b c d e f g h i j : ℕ) : A :=
  z a b c d e f g h i j + roll54 (sw55 z) a b c d e f g h i j
def sym5 {A : Type} [Add A] (z : F5 A) : F5 A := (roll55 (roll54 (roll53 (roll52 z))))

end RD

end

/- TrSym2 -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {V : Type}

theorem pop_mem {r : Bool} {U : Finset V} {x y : V} (h : y ∈ pop r U x) : y ∈ U := by
  cases r
  · exact h
  · exact mem_of_mem_erase h

theorem pop_comm (r : Bool) (U : Finset V) (x y : V) :
    pop r (pop r U x) y = pop r (pop r U y) x := by
  cases r
  · rfl
  · exact erase_right_comm

theorem swap_sum (r : Bool) (U : Finset V) (f : V → V → ℝ) :
    (∑ x ∈ U, ∑ y ∈ pop r U x, f x y) = ∑ x ∈ U, ∑ y ∈ pop r U x, f y x := by
  cases r
  · exact sum_comm
  · have h (w : V → V → ℝ) : (∑ x ∈ U, ∑ y ∈ pop true U x, w x y) =
        ∑ x ∈ U, ∑ y ∈ U, if y ≠ x then w x y else 0 := by
      simp_rw [← sum_filter,filter_ne']
      rfl
    rw [h,h (fun x y => f y x),sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp [ne_comm]))

noncomputable def int2 (r : Bool) (U : Finset V) (g : V → V → ℕ) (z : F2 ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ (pop r U a),
    z (g a b)

theorem sw_int22 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (_hg : ∀ x y, g x y = g y x) (z : F2 ℝ) :
    int2 r U g (sw22 z) = int2 r U g z := by
  rfl

theorem roll_int22 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F2 ℝ) :
    int2 r U g (roll22 z) = 2 * int2 r U g z := by
  have he : int2 r U g (roll22 z) = int2 r U g z + int2 r U g (sw22 z) := by
    simp only [int2,roll22,sum_add_distrib]
  rw [he,sw_int22 r U g hg]
  ring

end RD.Tr

namespace RD
open Tr

theorem good_of_sym2 {n : ℕ} {r : Bool} {z : F2 ℝ}
    (h : ∀ a : ℕ, a < n →
      0 ≤ sym2 z a) : Good2 n r z := by
  intro V U g hg hn
  have hp : 0 ≤ int2 r U g (sym2 z) := by
    unfold int2
    refine sum_nonneg fun a ha => ?_
    refine sum_nonneg fun b hx1 => ?_
    have hb : b ∈ U := (pop_mem hx1)
    exact h _
      (hn a ha b hb)
  rw [sym2,roll_int22 r U g hg] at hp
  change 0 ≤ int2 r U g z
  linarith only [hp]

end RD

end

/- TrSym3 -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {V : Type}

noncomputable def int3 (r : Bool) (U : Finset V) (g : V → V → ℕ) (z : F3 ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ (pop r U a), ∑ c ∈ (pop r (pop r U a) b),
    z (g a b) (g a c) (g b c)

theorem sw_int32 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F3 ℝ) :
    int3 r U g (sw32 z) = int3 r U g z := by
  unfold int3
  refine (swap_sum r U (fun a b =>
    ∑ c ∈ (pop r (pop r U a) b), (sw32 z) (g a b) (g a c) (g b c))).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pop_comm r U b a,hg b a]
  rfl

theorem roll_int32 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F3 ℝ) :
    int3 r U g (roll32 z) = 2 * int3 r U g z := by
  have he : int3 r U g (roll32 z) = int3 r U g z + int3 r U g (sw32 z) := by
    simp only [int3,roll32,sum_add_distrib]
  rw [he,sw_int32 r U g hg]
  ring

theorem sw_int33 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F3 ℝ) :
    int3 r U g (sw33 z) = int3 r U g z := by
  unfold int3
  refine sum_congr rfl fun a _ => ?_
  refine (swap_sum r (pop r U a) (fun b c =>
    (sw33 z) (g a b) (g a c) (g b c))).trans ?_
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [hg c b]
  rfl

theorem roll_int33 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F3 ℝ) :
    int3 r U g (roll33 z) = 3 * int3 r U g z := by
  have he : int3 r U g (roll33 z) = int3 r U g z + int3 r U g (roll32 (sw33 z)) := by
    simp only [int3,roll33,sum_add_distrib]
  rw [he,roll_int32 r U g hg,sw_int33 r U g hg]
  ring

end RD.Tr

namespace RD
open Tr

theorem good_of_sym3 {n : ℕ} {r : Bool} {z : F3 ℝ}
    (h : ∀ a b c : ℕ, a < n → b < n → c < n →
      0 ≤ sym3 z a b c) : Good3 n r z := by
  intro V U g hg hn
  have hp : 0 ≤ int3 r U g (sym3 z) := by
    unfold int3
    refine sum_nonneg fun a ha => ?_
    refine sum_nonneg fun b hx1 => ?_
    have hb : b ∈ U := (pop_mem hx1)
    refine sum_nonneg fun c hx2 => ?_
    have hc : c ∈ U := (pop_mem (pop_mem hx2))
    exact h _ _ _
      (hn a ha b hb) (hn a ha c hc) (hn b hb c hc)
  rw [sym3,roll_int33 r U g hg,roll_int32 r U g hg] at hp
  change 0 ≤ int3 r U g z
  linarith only [hp]

end RD

end

/- TrSym4 -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {V : Type}

noncomputable def int4 (r : Bool) (U : Finset V) (g : V → V → ℕ) (z : F4 ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ (pop r U a), ∑ c ∈ (pop r (pop r U a) b), ∑ d ∈ (pop r (pop r (pop r U a) b) c),
    z (g a b) (g a c) (g b c) (g a d) (g b d) (g c d)

theorem sw_int42 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (sw42 z) = int4 r U g z := by
  unfold int4
  refine (swap_sum r U (fun a b =>
    ∑ c ∈ (pop r (pop r U a) b), ∑ d ∈ (pop r (pop r (pop r U a) b) c), (sw42 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d))).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pop_comm r U b a,hg b a]
  rfl

theorem roll_int42 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (roll42 z) = 2 * int4 r U g z := by
  have he : int4 r U g (roll42 z) = int4 r U g z + int4 r U g (sw42 z) := by
    simp only [int4,roll42,sum_add_distrib]
  rw [he,sw_int42 r U g hg]
  ring

theorem sw_int43 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (sw43 z) = int4 r U g z := by
  unfold int4
  refine sum_congr rfl fun a _ => ?_
  refine (swap_sum r (pop r U a) (fun b c =>
    ∑ d ∈ (pop r (pop r (pop r U a) b) c), (sw43 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d))).trans ?_
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [pop_comm r (pop r U a) c b,hg c b]
  rfl

theorem roll_int43 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (roll43 z) = 3 * int4 r U g z := by
  have he : int4 r U g (roll43 z) = int4 r U g z + int4 r U g (roll42 (sw43 z)) := by
    simp only [int4,roll43,sum_add_distrib]
  rw [he,roll_int42 r U g hg,sw_int43 r U g hg]
  ring

theorem sw_int44 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (sw44 z) = int4 r U g z := by
  unfold int4
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  refine (swap_sum r (pop r (pop r U a) b) (fun c d =>
    (sw44 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d))).trans ?_
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [hg d c]
  rfl

theorem roll_int44 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F4 ℝ) :
    int4 r U g (roll44 z) = 4 * int4 r U g z := by
  have he : int4 r U g (roll44 z) = int4 r U g z + int4 r U g (roll43 (sw44 z)) := by
    simp only [int4,roll44,sum_add_distrib]
  rw [he,roll_int43 r U g hg,sw_int44 r U g hg]
  ring

end RD.Tr

namespace RD
open Tr

theorem good_of_sym4 {n : ℕ} {r : Bool} {z : F4 ℝ}
    (h : ∀ a b c d e f : ℕ, a < n → b < n → c < n → d < n → e < n → f < n →
      0 ≤ sym4 z a b c d e f) : Good4 n r z := by
  intro V U g hg hn
  have hp : 0 ≤ int4 r U g (sym4 z) := by
    unfold int4
    refine sum_nonneg fun a ha => ?_
    refine sum_nonneg fun b hx1 => ?_
    have hb : b ∈ U := (pop_mem hx1)
    refine sum_nonneg fun c hx2 => ?_
    have hc : c ∈ U := (pop_mem (pop_mem hx2))
    refine sum_nonneg fun d hx3 => ?_
    have hd : d ∈ U := (pop_mem (pop_mem (pop_mem hx3)))
    exact h _ _ _ _ _ _
      (hn a ha b hb) (hn a ha c hc) (hn b hb c hc) (hn a ha d hd) (hn b hb d hd) (hn c hc d hd)
  rw [sym4,roll_int44 r U g hg,roll_int43 r U g hg,roll_int42 r U g hg] at hp
  change 0 ≤ int4 r U g z
  linarith only [hp]

end RD

end

/- TrSym5 -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {V : Type}

noncomputable def int5 (r : Bool) (U : Finset V) (g : V → V → ℕ) (z : F5 ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ (pop r U a), ∑ c ∈ (pop r (pop r U a) b), ∑ d ∈ (pop r (pop r (pop r U a) b) c), ∑ e ∈ (pop r (pop r (pop r (pop r U a) b) c) d),
    z (g a b) (g a c) (g b c) (g a d) (g b d) (g c d) (g a e) (g b e) (g c e) (g d e)

theorem sw_int52 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (sw52 z) = int5 r U g z := by
  unfold int5
  refine (swap_sum r U (fun a b =>
    ∑ c ∈ (pop r (pop r U a) b), ∑ d ∈ (pop r (pop r (pop r U a) b) c), ∑ e ∈ (pop r (pop r (pop r (pop r U a) b) c) d), (sw52 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d) (g a e) (g b e) (g c e) (g d e))).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pop_comm r U b a,hg b a]
  rfl

theorem roll_int52 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (roll52 z) = 2 * int5 r U g z := by
  have he : int5 r U g (roll52 z) = int5 r U g z + int5 r U g (sw52 z) := by
    simp only [int5,roll52,sum_add_distrib]
  rw [he,sw_int52 r U g hg]
  ring

theorem sw_int53 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (sw53 z) = int5 r U g z := by
  unfold int5
  refine sum_congr rfl fun a _ => ?_
  refine (swap_sum r (pop r U a) (fun b c =>
    ∑ d ∈ (pop r (pop r (pop r U a) b) c), ∑ e ∈ (pop r (pop r (pop r (pop r U a) b) c) d), (sw53 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d) (g a e) (g b e) (g c e) (g d e))).trans ?_
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [pop_comm r (pop r U a) c b,hg c b]
  rfl

theorem roll_int53 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (roll53 z) = 3 * int5 r U g z := by
  have he : int5 r U g (roll53 z) = int5 r U g z + int5 r U g (roll52 (sw53 z)) := by
    simp only [int5,roll53,sum_add_distrib]
  rw [he,roll_int52 r U g hg,sw_int53 r U g hg]
  ring

theorem sw_int54 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (sw54 z) = int5 r U g z := by
  unfold int5
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  refine (swap_sum r (pop r (pop r U a) b) (fun c d =>
    ∑ e ∈ (pop r (pop r (pop r (pop r U a) b) c) d), (sw54 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d) (g a e) (g b e) (g c e) (g d e))).trans ?_
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [pop_comm r (pop r (pop r U a) b) d c,hg d c]
  rfl

theorem roll_int54 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (roll54 z) = 4 * int5 r U g z := by
  have he : int5 r U g (roll54 z) = int5 r U g z + int5 r U g (roll53 (sw54 z)) := by
    simp only [int5,roll54,sum_add_distrib]
  rw [he,roll_int53 r U g hg,sw_int54 r U g hg]
  ring

theorem sw_int55 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (sw55 z) = int5 r U g z := by
  unfold int5
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun c _ => ?_
  refine (swap_sum r (pop r (pop r (pop r U a) b) c) (fun d e =>
    (sw55 z) (g a b) (g a c) (g b c) (g a d) (g b d) (g c d) (g a e) (g b e) (g c e) (g d e))).trans ?_
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [hg e d]
  rfl

theorem roll_int55 (r : Bool) (U : Finset V) (g : V → V → ℕ)
    (hg : ∀ x y, g x y = g y x) (z : F5 ℝ) :
    int5 r U g (roll55 z) = 5 * int5 r U g z := by
  have he : int5 r U g (roll55 z) = int5 r U g z + int5 r U g (roll54 (sw55 z)) := by
    simp only [int5,roll55,sum_add_distrib]
  rw [he,roll_int54 r U g hg,sw_int55 r U g hg]
  ring

end RD.Tr

namespace RD
open Tr

theorem good_of_sym5 {n : ℕ} {r : Bool} {z : F5 ℝ}
    (h : ∀ a b c d e f g h i j : ℕ, a < n → b < n → c < n → d < n → e < n → f < n → g < n → h < n → i < n → j < n →
      0 ≤ sym5 z a b c d e f g h i j) : Good5 n r z := by
  intro V U g hg hn
  have hp : 0 ≤ int5 r U g (sym5 z) := by
    unfold int5
    refine sum_nonneg fun a ha => ?_
    refine sum_nonneg fun b hx1 => ?_
    have hb : b ∈ U := (pop_mem hx1)
    refine sum_nonneg fun c hx2 => ?_
    have hc : c ∈ U := (pop_mem (pop_mem hx2))
    refine sum_nonneg fun d hx3 => ?_
    have hd : d ∈ U := (pop_mem (pop_mem (pop_mem hx3)))
    refine sum_nonneg fun e hx4 => ?_
    have he : e ∈ U := (pop_mem (pop_mem (pop_mem (pop_mem hx4))))
    exact h _ _ _ _ _ _ _ _ _ _
      (hn a ha b hb) (hn a ha c hc) (hn b hb c hc) (hn a ha d hd) (hn b hb d hd) (hn c hc d hd) (hn a ha e he) (hn b hb e he) (hn c hc e he) (hn d hd e he)
  rw [sym5,roll_int55 r U g hg,roll_int54 r U g hg,roll_int53 r U g hg,roll_int52 r U g hg] at hp
  change 0 ≤ int5 r U g z
  linarith only [hp]

end RD

end

/- RdCheck -/

section

namespace RD

def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, z => allN n z && z n

theorem allN_true {n : ℕ} {z : ℕ → Bool} :
    allN n z = true ↔ ∀ a : ℕ, a < n → z a = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN, Bool.and_eq_true, ih]
    constructor
    · intro h a ha
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h'|rfl
      · exact h.1 a h'
      · exact h.2
    · intro h
      exact ⟨fun a ha => h a (Nat.lt_succ_of_lt ha), h n (Nat.lt_succ_self n)⟩

def check2 (n : ℕ) (x y : F2 ℕ) : Bool :=
  allN n fun a => decide (sym2 y a ≤ sym2 x a)

def Holds2 (n : ℕ) (x y : F2 ℕ) : Prop :=
  ∀ a : ℕ, a < n → sym2 y a ≤ sym2 x a

def key3 (a b c : ℕ) : ℕ := (4*(4*a + b) + c)

def gate3 (a b c : ℕ) : Bool :=
  let z := key3 a b c
  (z ≤ key3 c b a) &&
    (z ≤ key3 b a c)

def check3 (n : ℕ) (x y : F3 ℕ) : Bool :=
  allN n fun a => allN n fun b => allN n fun c =>
    (!gate3 a b c) || decide (sym3 y a b c ≤ sym3 x a b c)

def Holds3 (n : ℕ) (x y : F3 ℕ) : Prop :=
  ∀ a b c : ℕ, a < n → b < n → c < n → sym3 y a b c ≤ sym3 x a b c

def key4 (a b c d e f : ℕ) : ℕ := (4*(4*(4*(4*(4*a + b) + c) + d) + e) + f)

def gate4 (a b c d e f : ℕ) : Bool :=
  let z := key4 a b c d e f
  (z ≤ key4 e f c d a b) &&
    (z ≤ key4 d b f a e c) &&
    (z ≤ key4 a d e b c f)

def check4 (n : ℕ) (x y : F4 ℕ) : Bool :=
  allN n fun a => allN n fun b => allN n fun c =>
    (!gate3 a b c) || allN n fun d => allN n fun e => allN n fun f =>
    (!gate4 a b c d e f) || decide (sym4 y a b c d e f ≤ sym4 x a b c d e f)

def Holds4 (n : ℕ) (x y : F4 ℕ) : Prop :=
  ∀ a b c d e f : ℕ, a < n → b < n → c < n → d < n → e < n → f < n → sym4 y a b c d e f ≤ sym4 x a b c d e f

def key5 (a b c d e f g h i j : ℕ) : ℕ := (4*(4*(4*(4*(4*(4*(4*(4*(4*a + b) + c) + d) + e) + f) + g) + h) + i) + j)

def gate5 (a b c d e f g h i j : ℕ) : Bool :=
  let z := key5 a b c d e f g h i j
  (z ≤ key5 h i c j e f g a b d) &&
    (z ≤ key5 g b i d j f a h c e) &&
    (z ≤ key5 a g h d e j b c i f) &&
    (z ≤ key5 a b c g h i d e f j)

def check5 (n : ℕ) (x y : F5 ℕ) : Bool :=
  allN n fun a => allN n fun b => allN n fun c =>
    (!gate3 a b c) || allN n fun d => allN n fun e => allN n fun f =>
    (!gate4 a b c d e f) || allN n fun g => allN n fun h => allN n fun i => allN n fun j =>
    (!gate5 a b c d e f g h i j) || decide (sym5 y a b c d e f g h i j ≤ sym5 x a b c d e f g h i j)

def Holds5 (n : ℕ) (x y : F5 ℕ) : Prop :=
  ∀ a b c d e f g h i j : ℕ, a < n → b < n → c < n → d < n → e < n → f < n → g < n → h < n → i < n → j < n → sym5 y a b c d e f g h i j ≤ sym5 x a b c d e f g h i j

end RD

end

/- RdGuard2 -/

section

namespace RD

theorem check2_sound {n : ℕ} {x y : F2 ℕ} (h : check2 n x y = true) : Holds2 n x y := by
  simpa only [Holds2, check2, allN_true, decide_eq_true_eq] using h

end RD

end

/- RdGuard3 -/

section

namespace RD

set_option maxHeartbeats 1600000 in
theorem sym3_eq01 (z : F3 ℕ) (a b c : ℕ) :
    sym3 z a b c = sym3 z a c b := by
  simp only [sym3, roll33, sw33, roll32, sw32]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym3_eq02 (z : F3 ℕ) (a b c : ℕ) :
    sym3 z a b c = sym3 z c b a := by
  simp only [sym3, roll33, sw33, roll32, sw32]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym3_eq12 (z : F3 ℕ) (a b c : ℕ) :
    sym3 z a b c = sym3 z b a c := by
  simp only [sym3, roll33, sw33, roll32, sw32]
  ac_rfl

set_option maxHeartbeats 3000000 in
theorem check3_sound {n : ℕ} (_hn : n ≤ 4) {x y : F3 ℕ} (hhcheck : check3 n x y = true) :
    Holds3 n x y := by
  intro A B C hA hB hC
  by_contra bad
  let S (q : ℕ) := ∃ a b c : ℕ,
    a < n ∧ b < n ∧ c < n ∧
    ¬ sym3 y a b c ≤ sym3 x a b c ∧ key3 a b c = q
  have hex : ∃ q, S q := ⟨_, A, B, C, hA, hB, hC, bad, rfl⟩
  classical
  obtain ⟨a, b, c, ha, hb, hc, hbad, heq⟩ := Nat.find_spec hex
  have l01 : key3 a b c ≤ key3 a c b := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, c, b, ha, hc, hb, by rw [← sym3_eq01 y, ← sym3_eq01 x]; exact hbad, rfl⟩
  have l02 : key3 a b c ≤ key3 c b a := by
    rw [heq]
    exact Nat.find_min' hex ⟨c, b, a, hc, hb, ha, by rw [← sym3_eq02 y, ← sym3_eq02 x]; exact hbad, rfl⟩
  have l12 : key3 a b c ≤ key3 b a c := by
    rw [heq]
    exact Nat.find_min' hex ⟨b, a, c, hb, ha, hc, by rw [← sym3_eq12 y, ← sym3_eq12 x]; exact hbad, rfl⟩
  have g3 : gate3 a b c = true := by
    simp only [gate3, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨l02, l12⟩
  unfold check3 at hhcheck
  replace hhcheck := allN_true.mp hhcheck a ha
  replace hhcheck := allN_true.mp hhcheck b hb
  replace hhcheck := allN_true.mp hhcheck c hc
  simp only [g3, Bool.not_true, Bool.false_or] at hhcheck
  exact hbad (of_decide_eq_true hhcheck)

end RD

end

/- RdGuard4 -/

section

namespace RD

set_option maxHeartbeats 1600000 in
theorem sym4_eq01 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z a c b e d f := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym4_eq02 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z c b a f e d := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym4_eq12 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z b a c d f e := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym4_eq03 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z e f c d a b := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym4_eq13 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z d b f a e c := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym4_eq23 (z : F4 ℕ) (a b c d e f : ℕ) :
    sym4 z a b c d e f = sym4 z a d e b c f := by
  simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42]
  ac_rfl

set_option maxHeartbeats 3000000 in
theorem check4_sound {n : ℕ} (hn : n ≤ 4) {x y : F4 ℕ} (hhcheck : check4 n x y = true) :
    Holds4 n x y := by
  intro A B C D E F hA hB hC hD hE hF
  by_contra bad
  let S (q : ℕ) := ∃ a b c d e f : ℕ,
    a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧ f < n ∧
    ¬ sym4 y a b c d e f ≤ sym4 x a b c d e f ∧ key4 a b c d e f = q
  have hex : ∃ q, S q := ⟨_, A, B, C, D, E, F, hA, hB, hC, hD, hE, hF, bad, rfl⟩
  classical
  obtain ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hbad, heq⟩ := Nat.find_spec hex
  have l01 : key4 a b c d e f ≤ key4 a c b e d f := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, c, b, e, d, f, ha, hc, hb, he, hd, hf, by rw [← sym4_eq01 y, ← sym4_eq01 x]; exact hbad, rfl⟩
  have l02 : key4 a b c d e f ≤ key4 c b a f e d := by
    rw [heq]
    exact Nat.find_min' hex ⟨c, b, a, f, e, d, hc, hb, ha, hf, he, hd, by rw [← sym4_eq02 y, ← sym4_eq02 x]; exact hbad, rfl⟩
  have l12 : key4 a b c d e f ≤ key4 b a c d f e := by
    rw [heq]
    exact Nat.find_min' hex ⟨b, a, c, d, f, e, hb, ha, hc, hd, hf, he, by rw [← sym4_eq12 y, ← sym4_eq12 x]; exact hbad, rfl⟩
  have l03 : key4 a b c d e f ≤ key4 e f c d a b := by
    rw [heq]
    exact Nat.find_min' hex ⟨e, f, c, d, a, b, he, hf, hc, hd, ha, hb, by rw [← sym4_eq03 y, ← sym4_eq03 x]; exact hbad, rfl⟩
  have l13 : key4 a b c d e f ≤ key4 d b f a e c := by
    rw [heq]
    exact Nat.find_min' hex ⟨d, b, f, a, e, c, hd, hb, hf, ha, he, hc, by rw [← sym4_eq13 y, ← sym4_eq13 x]; exact hbad, rfl⟩
  have l23 : key4 a b c d e f ≤ key4 a d e b c f := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, d, e, b, c, f, ha, hd, he, hb, hc, hf, by rw [← sym4_eq23 y, ← sym4_eq23 x]; exact hbad, rfl⟩
  have g3 : gate3 a b c = true := by
    simp only [gate3, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold key3
      unfold key4 at l02
      omega
    · unfold key3
      unfold key4 at l12
      omega
  have g4 : gate4 a b c d e f = true := by
    simp only [gate4, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨l03, l13, l23⟩
  unfold check4 at hhcheck
  replace hhcheck := allN_true.mp hhcheck a ha
  replace hhcheck := allN_true.mp hhcheck b hb
  replace hhcheck := allN_true.mp hhcheck c hc
  simp only [g3, Bool.not_true, Bool.false_or] at hhcheck
  replace hhcheck := allN_true.mp hhcheck d hd
  replace hhcheck := allN_true.mp hhcheck e he
  replace hhcheck := allN_true.mp hhcheck f hf
  simp only [g4, Bool.not_true, Bool.false_or] at hhcheck
  exact hbad (of_decide_eq_true hhcheck)

end RD

end

/- RdGuard5 -/

section

namespace RD

set_option maxHeartbeats 1600000 in
theorem sym5_eq01 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z a c b e d f h g i j := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq02 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z c b a f e d i h g j := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq12 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z b a c d f e g i h j := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq03 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z e f c d a b j h i g := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq13 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z d b f a e c g j i h := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq23 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z a d e b c f g h j i := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq04 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z h i c j e f g a b d := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq14 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z g b i d j f a h c e := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq24 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z a g h d e j b c i f := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem sym5_eq34 (z : F5 ℕ) (a b c d e f g h i j : ℕ) :
    sym5 z a b c d e f g h i j = sym5 z a b c g h i d e f j := by
  simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52]
  ac_rfl

set_option maxHeartbeats 3000000 in
theorem check5_sound {n : ℕ} (hn : n ≤ 4) {x y : F5 ℕ} (hhcheck : check5 n x y = true) :
    Holds5 n x y := by
  intro A B C D E F G H I J hA hB hC hD hE hF hG hH hI hJ
  by_contra bad
  let S (q : ℕ) := ∃ a b c d e f g h i j : ℕ,
    a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧ f < n ∧ g < n ∧ h < n ∧ i < n ∧ j < n ∧
    ¬ sym5 y a b c d e f g h i j ≤ sym5 x a b c d e f g h i j ∧ key5 a b c d e f g h i j = q
  have hex : ∃ q, S q := ⟨_, A, B, C, D, E, F, G, H, I, J, hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ, bad, rfl⟩
  classical
  obtain ⟨a, b, c, d, e, f, g, h, i, j, ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hbad, heq⟩ := Nat.find_spec hex
  have l01 : key5 a b c d e f g h i j ≤ key5 a c b e d f h g i j := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, c, b, e, d, f, h, g, i, j, ha, hc, hb, he, hd, hf, hh, hg, hi, hj, by rw [← sym5_eq01 y, ← sym5_eq01 x]; exact hbad, rfl⟩
  have l02 : key5 a b c d e f g h i j ≤ key5 c b a f e d i h g j := by
    rw [heq]
    exact Nat.find_min' hex ⟨c, b, a, f, e, d, i, h, g, j, hc, hb, ha, hf, he, hd, hi, hh, hg, hj, by rw [← sym5_eq02 y, ← sym5_eq02 x]; exact hbad, rfl⟩
  have l12 : key5 a b c d e f g h i j ≤ key5 b a c d f e g i h j := by
    rw [heq]
    exact Nat.find_min' hex ⟨b, a, c, d, f, e, g, i, h, j, hb, ha, hc, hd, hf, he, hg, hi, hh, hj, by rw [← sym5_eq12 y, ← sym5_eq12 x]; exact hbad, rfl⟩
  have l03 : key5 a b c d e f g h i j ≤ key5 e f c d a b j h i g := by
    rw [heq]
    exact Nat.find_min' hex ⟨e, f, c, d, a, b, j, h, i, g, he, hf, hc, hd, ha, hb, hj, hh, hi, hg, by rw [← sym5_eq03 y, ← sym5_eq03 x]; exact hbad, rfl⟩
  have l13 : key5 a b c d e f g h i j ≤ key5 d b f a e c g j i h := by
    rw [heq]
    exact Nat.find_min' hex ⟨d, b, f, a, e, c, g, j, i, h, hd, hb, hf, ha, he, hc, hg, hj, hi, hh, by rw [← sym5_eq13 y, ← sym5_eq13 x]; exact hbad, rfl⟩
  have l23 : key5 a b c d e f g h i j ≤ key5 a d e b c f g h j i := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, d, e, b, c, f, g, h, j, i, ha, hd, he, hb, hc, hf, hg, hh, hj, hi, by rw [← sym5_eq23 y, ← sym5_eq23 x]; exact hbad, rfl⟩
  have l04 : key5 a b c d e f g h i j ≤ key5 h i c j e f g a b d := by
    rw [heq]
    exact Nat.find_min' hex ⟨h, i, c, j, e, f, g, a, b, d, hh, hi, hc, hj, he, hf, hg, ha, hb, hd, by rw [← sym5_eq04 y, ← sym5_eq04 x]; exact hbad, rfl⟩
  have l14 : key5 a b c d e f g h i j ≤ key5 g b i d j f a h c e := by
    rw [heq]
    exact Nat.find_min' hex ⟨g, b, i, d, j, f, a, h, c, e, hg, hb, hi, hd, hj, hf, ha, hh, hc, he, by rw [← sym5_eq14 y, ← sym5_eq14 x]; exact hbad, rfl⟩
  have l24 : key5 a b c d e f g h i j ≤ key5 a g h d e j b c i f := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, g, h, d, e, j, b, c, i, f, ha, hg, hh, hd, he, hj, hb, hc, hi, hf, by rw [← sym5_eq24 y, ← sym5_eq24 x]; exact hbad, rfl⟩
  have l34 : key5 a b c d e f g h i j ≤ key5 a b c g h i d e f j := by
    rw [heq]
    exact Nat.find_min' hex ⟨a, b, c, g, h, i, d, e, f, j, ha, hb, hc, hg, hh, hi, hd, he, hf, hj, by rw [← sym5_eq34 y, ← sym5_eq34 x]; exact hbad, rfl⟩
  have g3 : gate3 a b c = true := by
    simp only [gate3, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold key3
      unfold key5 at l02
      omega
    · unfold key3
      unfold key5 at l12
      omega
  have g4 : gate4 a b c d e f = true := by
    simp only [gate4, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨?_, ?_, ?_⟩
    · unfold key4
      unfold key5 at l03
      omega
    · unfold key4
      unfold key5 at l13
      omega
    · unfold key4
      unfold key5 at l23
      omega
  have g5 : gate5 a b c d e f g h i j = true := by
    simp only [gate5, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨l04, l14, l24, l34⟩
  unfold check5 at hhcheck
  replace hhcheck := allN_true.mp hhcheck a ha
  replace hhcheck := allN_true.mp hhcheck b hb
  replace hhcheck := allN_true.mp hhcheck c hc
  simp only [g3, Bool.not_true, Bool.false_or] at hhcheck
  replace hhcheck := allN_true.mp hhcheck d hd
  replace hhcheck := allN_true.mp hhcheck e he
  replace hhcheck := allN_true.mp hhcheck f hf
  simp only [g4, Bool.not_true, Bool.false_or] at hhcheck
  replace hhcheck := allN_true.mp hhcheck g hg
  replace hhcheck := allN_true.mp hhcheck h hh
  replace hhcheck := allN_true.mp hhcheck i hi
  replace hhcheck := allN_true.mp hhcheck j hj
  simp only [g5, Bool.not_true, Bool.false_or] at hhcheck
  exact hbad (of_decide_eq_true hhcheck)

end RD

end

/- RdLift -/

section

namespace RD

theorem Good2.add {n : ℕ} {r : Bool} {x y : F2 ℝ}
    (hx : Good2 n r x) (hy : Good2 n r y) : Good2 n r (x+y) := by
  intro V U g gs gl
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_nonneg (hx U g gs gl) (hy U g gs gl)

theorem Good2.smul {n : ℕ} {r : Bool} {x : F2 ℝ}
    (hx : Good2 n r x) {t : ℝ} (ht : 0 ≤ t) : Good2 n r (t • x) := by
  intro V U g gs gl
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_nonneg ht (hx U g gs gl)

noncomputable def sub2 (x y : F2 ℕ) (a : ℕ) : ℝ :=
  (x a : ℝ) - y a

set_option maxHeartbeats 2000000 in
theorem good2_check {n : ℕ} {r : Bool} {x y : F2 ℕ} (_hn : n ≤ 4) (ht : check2 n x y = true) :
    Good2 n r (sub2 x y) := by
  apply good_of_sym2
  intro a ha
  have hv := check2_sound ht a ha
  have he : sym2 (sub2 x y) a =
      (sym2 (A := ℕ) x a : ℝ) - (sym2 (A := ℕ) y a : ℝ) := by
    simp only [sym2, roll22, sw22, sub2, Nat.cast_add, add_sub_add_comm]
  rw [he]
  exact sub_nonneg.mpr (Nat.cast_le.mpr hv)

theorem Good3.add {n : ℕ} {r : Bool} {x y : F3 ℝ}
    (hx : Good3 n r x) (hy : Good3 n r y) : Good3 n r (x+y) := by
  intro V U g gs gl
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_nonneg (hx U g gs gl) (hy U g gs gl)

theorem Good3.smul {n : ℕ} {r : Bool} {x : F3 ℝ}
    (hx : Good3 n r x) {t : ℝ} (ht : 0 ≤ t) : Good3 n r (t • x) := by
  intro V U g gs gl
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_nonneg ht (hx U g gs gl)

noncomputable def sub3 (x y : F3 ℕ) (a b c : ℕ) : ℝ :=
  (x a b c : ℝ) - y a b c

set_option maxHeartbeats 2000000 in
theorem good3_check {n : ℕ} {r : Bool} {x y : F3 ℕ} (hn : n ≤ 4) (ht : check3 n x y = true) :
    Good3 n r (sub3 x y) := by
  apply good_of_sym3
  intro a b c ha hb hc
  have hv := check3_sound hn ht a b c ha hb hc
  have he : sym3 (sub3 x y) a b c =
      (sym3 (A := ℕ) x a b c : ℝ) - (sym3 (A := ℕ) y a b c : ℝ) := by
    simp only [sym3, roll33, sw33, roll32, sw32, sub3, Nat.cast_add, add_sub_add_comm]
  rw [he]
  exact sub_nonneg.mpr (Nat.cast_le.mpr hv)

theorem Good4.add {n : ℕ} {r : Bool} {x y : F4 ℝ}
    (hx : Good4 n r x) (hy : Good4 n r y) : Good4 n r (x+y) := by
  intro V U g gs gl
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_nonneg (hx U g gs gl) (hy U g gs gl)

theorem Good4.smul {n : ℕ} {r : Bool} {x : F4 ℝ}
    (hx : Good4 n r x) {t : ℝ} (ht : 0 ≤ t) : Good4 n r (t • x) := by
  intro V U g gs gl
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_nonneg ht (hx U g gs gl)

noncomputable def sub4 (x y : F4 ℕ) (a b c d e f : ℕ) : ℝ :=
  (x a b c d e f : ℝ) - y a b c d e f

set_option maxHeartbeats 2000000 in
theorem good4_check {n : ℕ} {r : Bool} {x y : F4 ℕ} (hn : n ≤ 4) (ht : check4 n x y = true) :
    Good4 n r (sub4 x y) := by
  apply good_of_sym4
  intro a b c d e f ha hb hc hd he hf
  have hv := check4_sound hn ht a b c d e f ha hb hc hd he hf
  have he : sym4 (sub4 x y) a b c d e f =
      (sym4 (A := ℕ) x a b c d e f : ℝ) - (sym4 (A := ℕ) y a b c d e f : ℝ) := by
    simp only [sym4, roll44, sw44, roll43, sw43, roll42, sw42, sub4, Nat.cast_add, add_sub_add_comm]
  rw [he]
  exact sub_nonneg.mpr (Nat.cast_le.mpr hv)

theorem Good5.add {n : ℕ} {r : Bool} {x y : F5 ℝ}
    (hx : Good5 n r x) (hy : Good5 n r y) : Good5 n r (x+y) := by
  intro V U g gs gl
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_nonneg (hx U g gs gl) (hy U g gs gl)

theorem Good5.smul {n : ℕ} {r : Bool} {x : F5 ℝ}
    (hx : Good5 n r x) {t : ℝ} (ht : 0 ≤ t) : Good5 n r (t • x) := by
  intro V U g gs gl
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_nonneg ht (hx U g gs gl)

noncomputable def sub5 (x y : F5 ℕ) (a b c d e f g h i j : ℕ) : ℝ :=
  (x a b c d e f g h i j : ℝ) - y a b c d e f g h i j

set_option maxHeartbeats 2000000 in
theorem good5_check {n : ℕ} {r : Bool} {x y : F5 ℕ} (hn : n ≤ 4) (ht : check5 n x y = true) :
    Good5 n r (sub5 x y) := by
  apply good_of_sym5
  intro a b c d e f g h i j ha hb hc hd he hf hg hh hi hj
  have hv := check5_sound hn ht a b c d e f g h i j ha hb hc hd he hf hg hh hi hj
  have he : sym5 (sub5 x y) a b c d e f g h i j =
      (sym5 (A := ℕ) x a b c d e f g h i j : ℝ) - (sym5 (A := ℕ) y a b c d e f g h i j : ℝ) := by
    simp only [sym5, roll55, sw55, roll54, sw54, roll53, sw53, roll52, sw52, sub5, Nat.cast_add, add_sub_add_comm]
  rw [he]
  exact sub_nonneg.mpr (Nat.cast_le.mpr hv)

end RD

end
