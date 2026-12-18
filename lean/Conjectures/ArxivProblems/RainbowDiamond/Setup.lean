import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Tauto

/-
We color the reflexive conflict relation on the edges. Two distinct edges
conflict when they meet or have at least three of their four cross edges.
Use S for an inclusion-minimal obstruction. A count of conflicts includes
the edge itself. The threshold for a deficient color list is theta d.

The two systems of weights below will be constructed over the reals using
finite integer data. Good means that summing a local function on tuples
always gives a nonnegative answer. The first system uses distinct vertices.
The second permits repetitions and has a special mark on the diagonal.
-/

/- RdCore -/

section

open scoped Classical
open Finset

namespace RD

variable {E : Type}

/-- Coloring on a prescribed finite set, for a reflexive conflict relation. -/
def Paint (R : E → E → Prop) (C : ℕ) (U : Finset E) : Prop :=
  ∃ c : E → ℕ, (∀ e ∈ U, c e < C) ∧
    ∀ e ∈ U, ∀ f ∈ U, e ≠ f → R e f → c e ≠ c f

def Critical (R : E → E → Prop) (C : ℕ) (S : Finset E) : Prop :=
  ¬ Paint R C S ∧ ∀ M : Finset E, M ⊂ S → Paint R C M

noncomputable def hits (R : E → E → Prop) (M : Finset E) (e : E) : ℕ :=
  (M.filter (fun f => R e f)).card

noncomputable def fee (R : E → E → Prop) (S M : Finset E) : ℕ :=
  ∑ e ∈ M, hits R (S \ M) e

structure Block (R : E → E → Prop) (M T X : Finset E) (L : ℕ) : Prop where
  sub : T ⊆ M
  inner : X ⊆ T
  nonempty : X.Nonempty
  all : ∀ e ∈ X, ∀ f ∈ T, R e f
  size : 3 * L ≤ 2 * T.card + X.card
  lower : L ≤ T.card

variable {V : Type}

def near (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

def four (G : SimpleGraph V) (a b x y : V) : Prop :=
  (near G a x ∧ near G a y ∧ (near G b x ∨ near G b y)) ∨
  (near G b x ∧ near G b y ∧ (near G a x ∨ near G a y))

def see (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∀ a b x y : V, e = s(a,b) → f = s(x,y) → four G a b x y

@[simp] theorem see_mk (G : SimpleGraph V) (a b x y : V) :
    see G s(a,b) s(x,y) ↔ four G a b x y := by
  refine ⟨fun h => h _ _ _ _ rfl rfl, ?_⟩
  intro h u v z w h1 h2
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold four at * <;> tauto

noncomputable def support [Fintype V] (S : Finset (Sym2 V)) : Finset V :=
  univ.filter fun x => ∃ y, s(x,y) ∈ S

noncomputable def inside (S : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  S.filter fun e => ∀ x ∈ e, x ∈ U

noncomputable def touch (S : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  S.filter fun e => ∃ x ∈ e, x ∈ U

noncomputable def ball [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter fun y => near G x y

abbrev cap (d : ℕ) := (d+1).choose 2

end RD

end

/- RdDense -/

section

open Finset
open scoped Classical

namespace RD

def bd (a : ℕ) : ℕ := if 1 ≤ a then 1 else 0
def tt (a : ℕ) : ℕ := if 2 ≤ a then 1 else 0
def mx (a : ℕ) : ℕ := if 2 ≤ a then a else 0

structure Dense {V : Type} (U : Finset V) (g : V → V → ℕ) (d : ℕ) : Prop where
  deg : 4 ≤ d
  lo : d+1 < U.card
  hi : 2 * U.card ≤ 3 * (d+1)
  bounded : ∀ x ∈ U, ∀ y ∈ U, g x y < 4
  symm : ∀ x y, g x y = g y x
  small : ∀ x ∈ U, (∑ y ∈ U, bd (g x y)) ≤ d+1
  diag : ∀ x ∈ U, 1 + (∑ y ∈ U, tt (g x y)) ≤ ∑ y ∈ U, bd (g x y)
  cover : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, g x y = 3 → 1 ≤ bd (g x z) + bd (g y z)
  complete : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, g x y = 3 → 2 ≤ g z w →
    3 ≤ bd (g x z) + bd (g y z) + bd (g x w) + bd (g y w)
  mass : 8 * (∑ x ∈ U, ∑ y ∈ U, tt (g x y)) ≤ 9 * d * (d+1)
  cut : 5 * U.card ≤ 6 * (d+1) →
    320 * (∑ x ∈ U, ∑ y ∈ U, bd (g x y)) + 43 * d * (d+1) ≤ 320 * (d+1) * U.card
  mix : 3 * (433*d + 70) * (d+1) < 500 * (∑ x ∈ U, ∑ y ∈ U, mx (g x y))

def NoDense : Prop :=
  ∀ {V : Type} [Fintype V] {U : Finset V} {g : V → V → ℕ} {d : ℕ}, Dense U g d → False

noncomputable def theta (d : ℕ) : ℝ := (433 * (d:ℝ) + 70) / (500 * d)
end RD

end

/- RdWeight -/

section

open Finset
open scoped Classical

namespace RD

abbrev F2 (A : Type) := ℕ → A
abbrev F3 (A : Type) := ℕ → ℕ → ℕ → A
abbrev F4 (A : Type) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A
abbrev F5 (A : Type) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A

noncomputable def pop {V : Type} (b : Bool) (U : Finset V) (v : V) :=
  if b then U.erase v else U

def Good2 (n : ℕ) (r : Bool) (m : F2 ℝ) : Prop :=
  ∀ {V : Type} (U : Finset V) (g : V → V → ℕ) (_ : ∀ x y, g x y = g y x)
    (_ : ∀ x ∈ U, ∀ y ∈ U, g x y < n),
    0 ≤ ∑ x ∈ U, ∑ y ∈ pop r U x, m (g x y)

def Good3 (n : ℕ) (r : Bool) (m : F3 ℝ) : Prop :=
  ∀ {V : Type} (U : Finset V) (g : V → V → ℕ) (_ : ∀ x y, g x y = g y x)
    (_ : ∀ x ∈ U, ∀ y ∈ U, g x y < n),
    0 ≤ ∑ x ∈ U, ∑ y ∈ pop r U x, ∑ z ∈ pop r (pop r U x) y,
      m (g x y) (g x z) (g y z)

def Good4 (n : ℕ) (r : Bool) (m : F4 ℝ) : Prop :=
  ∀ {V : Type} (U : Finset V) (g : V → V → ℕ) (_ : ∀ x y, g x y = g y x)
    (_ : ∀ x ∈ U, ∀ y ∈ U, g x y < n),
    0 ≤ ∑ x ∈ U, ∑ y ∈ pop r U x, ∑ z ∈ pop r (pop r U x) y,
      ∑ w ∈ pop r (pop r (pop r U x) y) z,
      m (g x y) (g x z) (g y z) (g x w) (g y w) (g z w)

def Good5 (n : ℕ) (r : Bool) (m : F5 ℝ) : Prop :=
  ∀ {V : Type} (U : Finset V) (g : V → V → ℕ) (_ : ∀ x y, g x y = g y x)
    (_ : ∀ x ∈ U, ∀ y ∈ U, g x y < n),
    0 ≤ ∑ x ∈ U, ∑ y ∈ pop r U x, ∑ z ∈ pop r (pop r U x) y,
      ∑ w ∈ pop r (pop r (pop r U x) y) z,
      ∑ v ∈ pop r (pop r (pop r (pop r U x) y) z) w,
      m (g x y) (g x z) (g y z) (g x w) (g y w) (g z w) (g x v) (g y v) (g z v) (g w v)

def Gram (n : ℕ) (Z : ℕ → ℕ → ℝ) : Prop :=
  ∀ {V : Type} (U : Finset V) (g : V → ℕ) (_ : ∀ x ∈ U, g x < n),
    0 ≤ ∑ x ∈ U, ∑ y ∈ U, Z (g x) (g y)

namespace FC
def c3 (a b c : ℕ) := a + 3*b + 9*c
def c4 (a b c d e f : ℕ) := c3 a b c + 27 * c3 d e f
def cq (a b c d : ℕ) : ℕ := if 3 ≤ bd a + bd b + bd c + bd d then 1 else 0
def q4 (a b c d _ f : ℕ) : ℕ := tt c * tt f * bd a * (1 - bd b) * (1 - bd d)
def q5 (a b c d e f g h i j : ℕ) : ℕ :=
  tt c * bd (bd a + bd b) * (1 - bd d) * (1 - bd g) * tt j * cq e f h i

structure Weights where
  t : ℝ
  D1 : ℝ
  D2 : ℕ → ℝ
  D3 : ℕ → ℝ
  D4 : ℕ → ℝ
  H2 : ℝ
  H3 : ℕ → ℝ
  Z : ℕ → ℕ → ℕ → ℝ

noncomputable section

def r2 (w : Weights) (s : ℝ) (a : ℕ) : ℝ :=
  w.D1 * bd a - (s - bd a) * w.D2 a + w.H2 * tt a * (s^2 + s)

def r3 (w : Weights) (s : ℝ) (a b c : ℕ) : ℝ :=
  w.D2 a * bd b - (s - bd a - bd b) * w.D3 (c3 a b c) +
  w.H3 (c3 a b c) * tt a * (s^2 + s - 2*((tt b:ℝ) + tt c)) -
  2*w.H2 * tt a * ((tt b:ℝ) + tt c)

def r4 (w : Weights) (s : ℝ) (a b c d e f : ℕ) : ℝ :=
  w.D3 (c3 a b c) * bd d - (s - bd a - bd b - bd d) * w.D4 (c4 a b c d e f) -
  2*w.H3 (c3 a b c) * tt a * ((tt d:ℝ) + tt e + (tt f:ℝ)*cq b c d e) -
  w.H2 * tt a * tt f * cq b c d e -
  w.Z (c3 a b c) (c3 d e f) (c3 d e f) - 4*w.t*s*q4 a b c d e f

def r5 (w : Weights) (s : ℝ) (a b c d e f g h i j : ℕ) : ℝ :=
  w.D4 (c4 a b c d e f) * bd g -
  w.H3 (c3 a b c) * tt a * tt j * cq d e g h -
  w.Z (c3 a b c) (c3 d e f) (c3 g h i) - w.t*s*q5 a b c d e f g h i j

structure Valid (w : Weights) (d : ℕ) : Prop where
  pos : 0 < w.t
  d1 : 0 ≤ w.D1
  d2 : ∀ a, 0 ≤ w.D2 a
  d3 : ∀ a, 0 ≤ w.D3 a
  d4 : ∀ a, 0 ≤ w.D4 a
  h2 : 0 ≤ w.H2
  h3 : ∀ a, 0 ≤ w.H3 a
  gram : ∀ a, Gram 27 (w.Z a)
  price : (d:ℝ)*w.D1 < w.t*d*(theta d)*(1-theta d)*((d:ℝ)*(d+1))^2
  g2 : Good2 3 true (r2 w d)
  g3 : Good3 3 true (r3 w d)
  g4 : Good4 3 true (r4 w d)
  g5 : Good5 3 true (r5 w d)
end
end FC

end RD

end

/- RdTWeight -/

section

open Finset
open scoped Classical

namespace RD.TC

def c3 (a b c : ℕ) := a + 4*b + 16*c
def ext (a b : ℕ) := a + 4*b
def emptyPair (a : ℕ) : ℕ := if a = 1 then 1 else 0
def bad3 (a b c : ℕ) : ℕ := if a = 3 ∧ bd b + bd c < 1 then 1 else 0
def bad4 (a b c d e f : ℕ) : ℕ :=
  if a = 3 ∧ 2 ≤ f ∧ bd b + bd c + bd d + bd e < 3 then 1 else bad3 a b c

structure Weights where
  N : ℕ → ℕ → ℝ
  B : ℕ → ℕ → ℝ
  I : ℕ → ℕ → ℝ
  H : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  Z1 : ℕ → ℕ → ℝ
  Z2 : ℕ → ℕ → ℕ → ℝ
  P3 : ℝ
  P4 : ℝ

noncomputable section

def base (w : Weights) (s u : ℝ) (k p : ℕ) : ℝ :=
  -u*w.N k p - (s+1)*w.B k p + w.I k p

def base2 (w : Weights) (s u : ℝ) (k p : ℕ) : ℝ :=
  -(9*s*(s+1))*w.H k p - (320*(s+1)*u-43*s*(s+1))*w.C k p +
  (3*(433*s+70)*(s+1))*w.M k p

def one (w : Weights) (k p a : ℕ) : ℝ :=
  w.N k p + w.B k p * bd a - w.I k p * emptyPair a

def two (w : Weights) (k p a : ℕ) : ℝ :=
  8*w.H k p * tt a + 320*w.C k p * bd a - 500*w.M k p * mx a

def r1 (w : Weights) (s u : ℝ) : ℝ := base w s u 1 0 + base2 w s u 1 0

def r2 (w : Weights) (s u : ℝ) (a : ℕ) : ℝ :=
  base w s u 2 a + base2 w s u 2 a + one w 1 0 a

def r3 (w : Weights) (s u : ℝ) (a b c : ℕ) : ℝ :=
  base w s u 3 (c3 a b c) + one w 2 a b + two w 1 0 c - w.Z1 a b + w.P3 * bad3 a b c

def r4 (w : Weights) (a b c d e f : ℕ) : ℝ :=
  one w 3 (c3 a b c) d + two w 2 a f - w.Z2 a (ext b c) (ext d e) +
    w.P4 * bad4 a b c d e f

structure Valid (w : Weights) (d n : ℕ) : Prop where
  b : ∀ k p, 0 ≤ w.B k p
  i : ∀ k p, 0 ≤ w.I k p
  h : ∀ k p, 0 ≤ w.H k p
  c : ∀ k p, 0 ≤ w.C k p
  m : ∀ k p, 0 ≤ w.M k p
  hc : 5*n ≤ 6*(d+1) ∨ ∀ k p, w.C k p = 0
  gram1 : Gram 4 w.Z1
  gram2 : ∀ a, Gram 16 (w.Z2 a)
  price : 0 < r1 w d n
  g2 : Good2 4 false (r2 w d n)
  g3 : Good3 4 false (r3 w d n)
  g4 : Good4 4 false (r4 w)
end
end RD.TC

end

/- RdMin -/

section

open Finset
open scoped Classical

namespace RD

variable {V : Type}

theorem see_refl (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    see G e e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : G.Adj a b := he
    rw [see_mk]
    exact .inl ⟨.inl rfl, .inr h, .inr (.inl rfl)⟩

theorem see_symm (G : SimpleGraph V) (e f : Sym2 V) : see G e f → see G f e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ x y =>
      have hs (a b : V) : near G a b → near G b a := fun h =>
        h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
      rw [see_mk, see_mk]
      rintro (⟨ax,ay,bx|by'⟩|⟨bx,by',ax|ay⟩)
      · exact .inl ⟨hs _ _ ax, hs _ _ bx, .inl (hs _ _ ay)⟩
      · exact .inr ⟨hs _ _ ay, hs _ _ by', .inl (hs _ _ ax)⟩
      · exact .inl ⟨hs _ _ ax, hs _ _ bx, .inr (hs _ _ by')⟩
      · exact .inr ⟨hs _ _ ay, hs _ _ by', .inr (hs _ _ bx)⟩

theorem hit_min {E : Type} {R : E → E → Prop} {C : ℕ} {S : Finset E}
    (hs : ∀ e f, R e f → R f e) (hc : Critical R C S) {e : E} (he : e ∈ S)
    (hr : R e e) : C + 1 ≤ hits R S e := by
  by_contra! h
  obtain ⟨c, hc1, hc2⟩ := hc.2 _ (erase_ssubset he)
  let F := (S.filter (R e)).erase e
  have hF : (F.image c).card < (range C).card := by
    rw [card_range]
    refine lt_of_le_of_lt card_image_le ?_
    have hh := card_lt_card (erase_ssubset (mem_filter.mpr ⟨he, hr⟩))
    exact lt_of_lt_of_le hh (Nat.le_of_lt_succ h)
  obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card hF
  have diff (x : E) (hx : x ∈ S) (hne : x ≠ e) (hrx : R e x) : c x ≠ k :=
    fun heq => hk' (mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hx,hrx⟩⟩,heq⟩)
  apply hc.1
  refine ⟨fun x => if x = e then k else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact mem_range.mp hk
    · exact hc1 x (mem_erase.mpr ⟨by assumption,hx⟩)
  intro x hx y hy hxy hR
  dsimp only
  by_cases hxe : x = e
  · subst x
    rw [ite_eq_left rfl, ite_eq_right hxy.symm]
    exact (diff y hy hxy.symm hR).symm
  rw [ite_eq_right hxe]
  split
  · subst y
    exact diff x hx hxe (hs _ _ hR)
  · exact hc2 _ (mem_erase.mpr ⟨hxe,hx⟩) _ (mem_erase.mpr ⟨by assumption,hy⟩) hxy hR

end RD

end

/- TrGoals -/

section

open scoped Classical
open Finset

namespace RD

def Barrier : Prop :=
  ∀ {E : Type} {R : E → E → Prop} {C : ℕ} {S M : Finset E}
    (_hRefl : ∀ e ∈ S, R e e)
    (_hSymm : ∀ e f, R e f → R f e)
    (_hcrit : Critical R C S)
    (_hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (_hC : 15 ≤ C) (_hM : M ⊆ S) (_hsmall : M.card*2 ≤ 3*C)
    (_hbig : C ≤ 2*M.card) {θ : ℝ}
    (_hlo : 86/100 ≤ θ) (_hhi : θ < 1)
    (_hfee : (fee R S M : ℝ) < θ*(1-θ)*(C:ℝ)^2),
    ∃ (L : ℕ) (T X : Finset E), Block R M T X L ∧ θ*C < (L:ℝ)

def BarrierSmall : Prop :=
  ∀ {E : Type} {R : E → E → Prop} {C : ℕ} {S M : Finset E}
    (_hRefl : ∀ e ∈ S, R e e)
    (_hSymm : ∀ e f, R e f → R f e)
    (_hcrit : Critical R C S)
    (_hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (_hC : 10 ≤ C) (_hM : M ⊆ S) (_hsmall : M.card*2 ≤ 3*C)
    (_hne : M.Nonempty)
    (_hcost : ∀ e ∈ M, 8 * hits R (S \ M) e ≤ 3 * C)
    (_hfee : 500*fee R S M ≤ 21*C^2),
    ∃ (L : ℕ) (T X : Finset E), Block R M T X L ∧ 94*C < 100*L ∧
      (C+1-L)*L ≤ fee R S M ∧ ∃ e ∈ X, C+1 ≤ L + hits R (S \ M) e

end RD

end
