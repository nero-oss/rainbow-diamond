import Conjectures.ArxivProblems.RainbowDiamond.Matching
import Conjectures.ArxivProblems.RainbowDiamond.Neighborhoods
import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Split ordered conflict counts into the contributions with repeated and
distinct endpoints. Apply the degree estimates and complete squares.
Averaging locates a closed neighborhood of low crossing cost. The matching
obstruction inside it is excluded by the second system of weights.
The theorem RD.main here takes both weight systems as inputs.
-/

/- TrPairs -/

section

open scoped Classical
open Finset

namespace RD

variable {V : Type}

noncomputable def box (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b x y : V) : ℕ :=
  if s(x,y) ∈ S ∧ four G a b x y then 1 else 0

noncomputable def spoke (S : Finset (Sym2 V)) (a b x : V) : ℕ :=
  (if s(a,x) ∈ S then 1 else 0) + (if s(b,x) ∈ S then 1 else 0)

noncomputable def box4 (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b x : V) : ℕ :=
  if s(a,b) ∈ S ∧ s(b,x) ∈ S ∧ near G u a ∧ ¬near G u b ∧ ¬near G u x then 1 else 0

noncomputable def box5 (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b x y : V) : ℕ :=
  if s(a,b) ∈ S ∧ (near G u a ∨ near G u b) ∧ ¬near G u x ∧ ¬near G u y ∧
    s(x,y) ∈ S ∧ four G a b x y then 1 else 0

namespace Tr

noncomputable def pairs (U : Finset V) (f : V → V → ℕ) :=
  ∑ x ∈ U, ∑ y ∈ U.erase x, f x y

theorem pairs_congr {U : Finset V} {f g : V → V → ℕ}
    (h : ∀ x ∈ U, ∀ y ∈ U.erase x, f x y = g x y) : pairs U f = pairs U g :=
  sum_congr rfl (fun x hx => sum_congr rfl (h x hx))

theorem pairs_comm (U : Finset V) (f : V → V → ℕ) :
    pairs U f = pairs U (fun x y => f y x) := by
  have h (w : V → V → ℕ) : pairs U w = ∑ x ∈ U, ∑ y ∈ U, if y ≠ x then w x y else 0 := by
    unfold pairs
    simp_rw [← sum_filter,filter_ne']
  rw [h,h,sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp [ne_comm]))

theorem pairs_erase {U : Finset V} {z : V} (hz : z ∈ U)
    {f : V → V → ℕ} (hs : ∀ a b, f a b = f b a) :
    pairs U f = 2*(∑ x ∈ U.erase z, f z x) + pairs (U.erase z) f := by
  unfold pairs
  rw [← add_sum_erase U _ hz]
  have he : (∑ x ∈ U.erase z, ∑ y ∈ U.erase x, f x y) =
      ∑ x ∈ U.erase z, (f z x + ∑ y ∈ (U.erase z).erase x, f x y) := by
    apply sum_congr rfl
    intro x hx
    have hz' : z ∈ U.erase x := mem_erase.mpr ⟨Ne.symm (mem_erase.mp hx).1,hz⟩
    rw [← add_sum_erase _ _ hz',hs x z,erase_right_comm]
  rw [he,sum_add_distrib]
  omega

theorem box_sym (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b x y : V) :
    box G S a b x y = box G S a b y x := by
  simp only [box,← see_mk,Sym2.eq_swap (a := x) (b := y)]

theorem box5_sym (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b x y : V) :
    box5 G S u a b x y = box5 G S u a b y x := by
  unfold box5
  rw [← see_mk,← see_mk,Sym2.eq_swap (a := x) (b := y)]
  congr 1
  apply propext
  tauto

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}

theorem double_sum (hS : S ⊆ G.edgeFinset) (g : Sym2 V → ℕ) :
    2 * (∑ e ∈ S, g e) =
      pairs (support S) (fun a b => if s(a,b) ∈ S then g s(a,b) else 0) := by
  have h := Ze.edge_sum (U := support S) (f := fun a b => g s(a,b)) (g := fun e => 2 * g e)
    hS (fun _ _ h => ⟨Ze.source h,Ze.target h⟩) (by
      intro a b _
      rw [Sym2.eq_swap (a := b) (b := a),two_mul])
  rw [Finset.mul_sum,← h]
  unfold pairs
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  have he : Ze.nei S a = ((support S).erase a).filter (fun b => s(a,b) ∈ S) := by
    ext b
    simp only [Ze.mem_nei,mem_filter,mem_erase]
    exact ⟨fun h => ⟨⟨(Ze.adj hS h).ne.symm,Ze.target h⟩,h⟩,And.right⟩
  rw [he]

end Tr
end RD

end

/- TrHits -/

section

open scoped Classical
open Finset

namespace RD

variable {V : Type} {G : SimpleGraph V} {S : Finset (Sym2 V)} {a b : V}
open Tr

theorem Tr.four_left (h : G.Adj a b) {x : V} (hx : G.Adj a x) :
    four G a b a x :=
  .inl ⟨.inl rfl,.inr hx,.inl (.inr h.symm)⟩

theorem Tr.four_right (h : G.Adj a b) {x : V} (hx : G.Adj b x) :
    four G a b b x :=
  .inr ⟨.inl rfl,.inr hx,.inl (.inr h)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem hits_box (hS : S ⊆ G.edgeFinset) (hab : s(a,b) ∈ S) :
    let R := ((support S).erase a).erase b
    2 * hits (see G) S s(a,b) = 2 + 2 * (∑ x ∈ R, spoke S a b x) +
      ∑ x ∈ R, ∑ y ∈ R.erase x, box G S a b x y := by
  have h₁ : 2 * hits (see G) S s(a,b) = pairs (support S) (box G S a b) := by
    have hh := double_sum hS (fun e => if see G s(a,b) e then 1 else 0)
    simp only [sum_boole,Nat.cast_id] at hh
    refine hh.trans (pairs_congr ?_)
    intro x _ y _
    simp only [see_mk,box,ite_and]
  have ha x : box G S a b a x = if s(a,x) ∈ S then 1 else 0 := by
    by_cases hx : s(a,x) ∈ S
    · simp [box,hx,four_left (Ze.adj hS hab) (Ze.adj hS hx)]
    simp [box,hx]
  have hb x : box G S a b b x = if s(b,x) ∈ S then 1 else 0 := by
    by_cases hx : s(b,x) ∈ S
    · simp [box,hx,four_right (Ze.adj hS hab) (Ze.adj hS hx)]
    simp [box,hx]
  have hu : b ∈ (support S).erase a := mem_erase.mpr ⟨(Ze.adj hS hab).ne.symm,Ze.target hab⟩
  dsimp only
  rw [h₁,pairs_erase (Ze.source hab) (box_sym G S a b),pairs_erase hu (box_sym G S a b),
    ← add_sum_erase _ (box G S a b a) hu]
  simp only [ha,hb,hab,ite_true,spoke,sum_add_distrib,pairs]
  omega

theorem hits_spoke (hS : S ⊆ G.edgeFinset) (hab : s(a,b) ∈ S)
    {z : V} (hz : z ∈ ((support S).erase a).erase b) :
    let W := (((support S).erase a).erase b).erase z
    2 * hits (see G) S s(a,b) = 2 + 2 * spoke S a b z +
      2 * (∑ x ∈ W, (spoke S a b x + box G S a b z x)) +
      ∑ x ∈ W, ∑ y ∈ W.erase x, box G S a b x y := by
  have hh := hits_box hS hab
  dsimp only at hh ⊢
  have he := pairs_erase hz (box_sym G S a b)
  unfold pairs at he
  rw [hh,he,← add_sum_erase _ (spoke S a b) hz,sum_add_distrib]
  omega

end RD

end

/- TrBox5 -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {V : Type} {G : SimpleGraph V} {S : Finset (Sym2 V)}

theorem box5_row (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b x y : V) :
    box5 G S u a b x y = box5 G S u b a x y := by
  unfold box5
  rw [← see_mk,← see_mk,Sym2.eq_swap (a := a) (b := b)]
  simp only [or_comm]

theorem box5_near (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b y : V) :
    box5 G S u a b u y = 0 := by
  have h : near G u u := .inl rfl
  simp [box5,h]

theorem box5_top (G : SimpleGraph V) (S : Finset (Sym2 V)) (u b x y : V) :
    box5 G S u u b x y = 0 := by
  unfold box5 four
  split
  · tauto
  · rfl

theorem box5_pair (G : SimpleGraph V) (S : Finset (Sym2 V)) (u a b : V) :
    box5 G S u a b a b = 0 := by
  unfold box5
  split
  · tauto
  · rfl

variable [Fintype V] [DecidableRel G.Adj]

theorem box5_diag (hS : S ⊆ G.edgeFinset) (u a b x : V) :
    box5 G S u a b b x = box4 G S u a b x := by
  by_cases h : s(a,b) ∈ S ∧ s(b,x) ∈ S
  · obtain ⟨ha,hb⟩ := h
    simp only [box5,box4,ha,hb,four_right (Ze.adj hS ha) (Ze.adj hS hb)]
    congr 1
    apply propext
    tauto
  by_cases ha : s(a,b) ∈ S
  · have hb : s(b,x) ∉ S := fun hb => h ⟨ha,hb⟩
    simp [box5,box4,hb]
  simp [box5,box4,ha]

theorem row_pair (hS : S ⊆ G.edgeFinset) (u a b : V) :
    pairs (support S) (box5 G S u a b) =
      if s(a,b) ∈ S then
        if s(a,b) ∈ touch S (ball G u) then
          2 * hits (see G) (S \ touch S (ball G u)) s(a,b)
        else 0
      else 0 := by
  let M := touch S (ball G u)
  by_cases ht : s(a,b) ∈ M
  · have hh : s(a,b) ∈ S ∧ (near G u a ∨ near G u b) := by
      simpa only [M,Ze.mem_touch,Ze.mem_ball] using ht
    rw [ite_eq_left hh.1,ite_eq_left ht]
    have he : hits (see G) (S \ M) s(a,b) =
        ∑ e ∈ S, if e ∉ M ∧ see G s(a,b) e then 1 else 0 := by
      rw [sum_boole,Nat.cast_id]
      unfold hits
      congr 1
      ext e
      simp only [mem_filter,mem_sdiff,and_assoc]
    rw [he,double_sum hS]
    apply pairs_congr
    intro x _ y _
    by_cases hx : s(x,y) ∈ S
    · simp [box5,hh.1,hh.2,hx,M,and_assoc]
    simp [box5,hx]
  · have hh : ¬(s(a,b) ∈ S ∧ (near G u a ∨ near G u b)) := by
      simpa only [M,Ze.mem_touch,Ze.mem_ball] using ht
    have hz : ∀ x y, box5 G S u a b x y = 0 := by
      intro x y
      unfold box5
      split
      · tauto
      · rfl
    change _ = if s(a,b) ∈ S then (if s(a,b) ∈ M then _ else 0) else 0
    simp [ht,pairs,hz]

private theorem unfold_fee {E : Type} [DecidableEq E] (R : E → E → Prop)
    (S M : Finset E) : fee R S M = ∑ e ∈ M, hits R (S \ M) e := by
  unfold fee
  congr 1
  ext e
  congr 1
  ext x
  simp

theorem fee_pairs (hS : S ⊆ G.edgeFinset) (u : V) :
    4 * fee (see G) S (touch S (ball G u)) =
      pairs (support S) (fun a b => pairs (support S) (box5 G S u a b)) := by
  let M := touch S (ball G u)
  let w := fun e => if e ∈ M then 2 * hits (see G) (S \ M) e else 0
  have he : ∑ e ∈ S, w e = 2 * fee (see G) S M := by
    unfold w
    rw [unfold_fee]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Ze.touch_sub,Finset.mul_sum]
  rw [show 4 = 2*2 by rfl,mul_assoc,← he,double_sum hS]
  exact pairs_congr fun x _ y _ => (row_pair hS u x y).symm

theorem row_off (hS : S ⊆ G.edgeFinset) {U : Finset V} (u : V)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U.erase a) :
    pairs U (box5 G S u a b) =
      pairs ((U.erase a).erase b) (box5 G S u a b) +
      2 * (∑ x ∈ (U.erase a).erase b, box4 G S u a b x) +
      2 * (∑ x ∈ (U.erase b).erase a, box4 G S u b a x) := by
  rw [pairs_erase ha (box5_sym G S u a b),pairs_erase hb (box5_sym G S u a b),
    ← add_sum_erase _ (box5 G S u a b a) hb,box5_pair,
    show (U.erase b).erase a = (U.erase a).erase b from erase_right_comm]
  have h (x : V) : box5 G S u a b a x = box4 G S u b a x :=
    (box5_row _ _ _ _ _ _ _).trans (box5_diag hS u b a x)
  simp only [h,box5_diag hS]
  omega

end RD.Tr

end

/- TrCounts -/

section

open scoped Classical
open Finset

namespace RD

open Tr

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}

theorem Tr.fee_one (hS : S ⊆ G.edgeFinset) {u : V} (hu : u ∈ support S) :
    let U := (support S).erase u
    4 * fee (see G) S (touch S (ball G u)) =
      pairs U (fun a b => pairs ((U.erase a).erase b) (box5 G S u a b)) +
      4 * pairs U (fun a b => ∑ x ∈ (U.erase a).erase b, box4 G S u a b x) := by
  let U := (support S).erase u
  let p := fun a b => pairs (support S) (box5 G S u a b)
  have hp : ∀ a b, p a b = p b a := by
    intro a b
    exact pairs_congr fun _ _ _ _ => box5_row _ _ _ _ _ _ _
  have hz : ∀ b, p u b = 0 := by
    intro b
    simp [p,pairs,box5_top]
  have hq (a b : V) : p a b = pairs U (box5 G S u a b) := by
    unfold p
    rw [pairs_erase hu (box5_sym G S u a b)]
    simp [U,box5_near]
  let g a b := ∑ x ∈ (U.erase a).erase b, box4 G S u a b x
  let f a b := pairs ((U.erase a).erase b) (box5 G S u a b)
  dsimp only
  rw [fee_pairs hS u,pairs_erase hu hp]
  simp only [hz,sum_const_zero, mul_zero, zero_add]
  have he : pairs U p = pairs U (fun a b => f a b + 2*g a b + 2*g b a) :=
    pairs_congr fun a ha b hb => (hq a b).trans (row_off hS u ha hb)
  rw [he]
  change _ = pairs U f + 4 * pairs U g
  have hg := pairs_comm U g
  simp only [pairs,sum_add_distrib,← Finset.mul_sum] at hg ⊢
  omega

theorem fee_box (hS : S ⊆ G.edgeFinset) :
    let U := support S
    4 * (∑ u ∈ U, fee (see G) S (touch S (ball G u))) =
      (∑ u ∈ U, ∑ a ∈ U.erase u, ∑ b ∈ (U.erase u).erase a,
        ∑ x ∈ ((U.erase u).erase a).erase b,
        ∑ y ∈ (((U.erase u).erase a).erase b).erase x, box5 G S u a b x y) +
      4 * (∑ u ∈ U, ∑ a ∈ U.erase u, ∑ b ∈ (U.erase u).erase a,
        ∑ x ∈ ((U.erase u).erase a).erase b, box4 G S u a b x) := by
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ hu => Tr.fee_one hS hu

end RD

end

/- TrCode -/

section

open scoped Classical
open Finset

namespace RD.Tr

open FC

noncomputable section
variable {V : Type}

def ev3 {A : Type} (g : V → V → ℕ) (f : F3 A) (a b x : V) :=
  f (g a b) (g a x) (g b x)

def ev4 {A : Type} (g : V → V → ℕ) (f : F4 A) (a b x y : V) :=
  f (g a b) (g a x) (g b x) (g a y) (g b y) (g x y)

def ev5 {A : Type} (g : V → V → ℕ) (f : F5 A) (a b x y z : V) :=
  f (g a b) (g a x) (g b x) (g a y) (g b y) (g x y) (g a z) (g b z) (g x z) (g y z)

def star (g : V → V → ℕ) (a b x : V) : ℝ :=
  (tt (g a x):ℝ) + tt (g b x)

def square (g : V → V → ℕ) (a b x y : V) : ℝ :=
  (tt (g x y):ℝ) * cq (g a x) (g b x) (g a y) (g b y)

def cost (g : V → V → ℕ) (a b : V) : ℝ := bd (g a b)

structure Code (U : Finset V) (g : V → V → ℕ) (d : ℕ) : Prop where
  sym : ∀ a b, g a b = g b a
  lt : ∀ a b, g a b < 3
  deg : ∀ a ∈ U, (∑ b ∈ U.erase a, cost g a b) ≤ d
  hit : ∀ a ∈ U, ∀ b ∈ U.erase a, tt (g a b) ≠ 0 →
    let R := (U.erase a).erase b
    (d:ℝ)^2 + d ≤ 2 * (∑ x ∈ R, star g a b x) +
      ∑ x ∈ R, ∑ y ∈ R.erase x, square g a b x y

def tag (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b : V) :=
  if s(a,b) ∈ S then 2 else if G.Adj a b then 1 else 0

theorem tag_sym (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b : V) :
    tag G S a b = tag G S b a := by
  simp only [tag,Sym2.eq_swap (a := a) (b := b),SimpleGraph.adj_comm]

theorem tag_lt (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b : V) :
    tag G S a b < 3 := by
  unfold tag
  split_ifs <;> decide

theorem tag_tt (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b : V) :
    tt (tag G S a b) = if s(a,b) ∈ S then 1 else 0 := by
  unfold tt tag
  split_ifs <;> omega

theorem tag_star (G : SimpleGraph V) (S : Finset (Sym2 V)) (a b x : V) :
    star (tag G S) a b x = spoke S a b x := by
  simp only [star,tag_tt,spoke,Nat.cast_add]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
  {d : ℕ}

theorem tag_bd (hS : S ⊆ G.edgeFinset) (a b : V) :
    bd (tag G S a b) = if G.Adj a b then 1 else 0 := by
  by_cases h : s(a,b) ∈ S
  · simp [tag,h,Ze.adj hS h,bd]
  by_cases ha : G.Adj a b <;> simp [tag,h,ha,bd]

theorem tag_near (hS : S ⊆ G.edgeFinset) {a b : V} (hab : b ≠ a) :
    bd (tag G S a b) = if near G a b then 1 else 0 := by
  rw [tag_bd hS]
  simp [near,Ne.symm hab]

theorem tag_cq (hS : S ⊆ G.edgeFinset) {a b x y : V} (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    cq (tag G S a x) (tag G S b x) (tag G S a y) (tag G S b y) =
      if four G a b x y then 1 else 0 := by
  rw [cq,tag_near hS hxa,tag_near hS hxb,tag_near hS hya,tag_near hS hyb]
  by_cases h₁ : near G a x <;> by_cases h₂ : near G b x <;>
    by_cases h₃ : near G a y <;> by_cases h₄ : near G b y <;> simp [h₁,h₂,h₃,h₄,four]

theorem tag_square (hS : S ⊆ G.edgeFinset) {a b x y : V} (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    square (tag G S) a b x y = box G S a b x y := by
  unfold square box
  rw [tag_tt,tag_cq hS hxa hxb hya hyb]
  by_cases hx : s(x,y) ∈ S <;> simp [hx]

theorem tag_code (hS : S ⊆ G.edgeFinset) (hd : G.maxDegree ≤ d) (ze : ZeGoals G S d) :
    Code (support S) (tag G S) d := by
  refine ⟨tag_sym _ _,tag_lt _ _,?_,?_⟩
  · intro a _
    simp only [cost,tag_bd hS,← Nat.cast_sum,sum_boole,Nat.cast_id]
    have he : ((support S).erase a).filter (G.Adj a) ⊆ G.neighborFinset a :=
      fun _ hb => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hb).2
    have hh := card_le_card he
    rw [G.card_neighborFinset_eq_degree] at hh
    exact_mod_cast hh.trans ((G.degree_le_maxDegree a).trans hd)
  · intro a _ b _ h
    have hab : s(a,b) ∈ S := by
      by_contra hh
      simp [tag_tt,hh] at h
    let R := ((support S).erase a).erase b
    have h₁ := hits_box hS hab
    have h₂ := (ze.hit _ hab).1
    have h₃ := Ze.twice_cap d
    have hn : d*d+d ≤ 2*(∑ x ∈ R, spoke S a b x) +
        ∑ x ∈ R, ∑ y ∈ R.erase x, box G S a b x y := by
      dsimp only at h₁
      rw [mul_add,mul_one] at h₃
      unfold R
      omega
    have he : (∑ x ∈ R, ∑ y ∈ R.erase x, square (tag G S) a b x y) =
        ∑ x ∈ R, ∑ y ∈ R.erase x, (box G S a b x y:ℝ) := by
      refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
      simp only [R,mem_erase] at hx hy
      exact tag_square hS hx.2.1 hx.1 hy.2.2.1 hy.2.1
    dsimp only
    rw [he,sq]
    simp only [tag_star]
    exact_mod_cast hn

end
end RD.Tr

end

/- TrFlag -/

section

open scoped Classical
open Finset

namespace RD.Tr

open FC
noncomputable section
variable {V : Type} {d : ℕ} {U : Finset V} {g : V → V → ℕ} {w : Weights}

def zf (g : V → V → ℕ) (w : Weights) (a b x y z : V) : ℝ :=
  w.Z (ev3 g c3 a b x) (c3 (g a y) (g b y) (g x y)) (c3 (g a z) (g b z) (g x z))

def v4 (g : V → V → ℕ) (w : Weights) (s : ℝ) (a b x y : V) : ℝ :=
  ev4 g (r4 w s) a b x y + (4*w.t*s)*(ev4 g q4 a b x y)

def v5 (g : V → V → ℕ) (w : Weights) (s : ℝ) (a b x y z : V) : ℝ :=
  ev5 g (r5 w s) a b x y z + (w.t*s)*(ev5 g q5 a b x y z)

def h3w (g : V → V → ℕ) (w : Weights) (a b x : V) : ℝ :=
  w.H3 (ev3 g c3 a b x) * tt (g a b)

def h2w (g : V → V → ℕ) (w : Weights) (a b : V) : ℝ :=
  w.H2 * tt (g a b)

theorem zf_pos (hg : Code U g d) (hw : Valid w d) (a b x : V) (A : Finset V) :
    0 ≤ ∑ y ∈ A, ∑ z ∈ A, zf g w a b x y z := by
  apply hw.gram (ev3 g c3 a b x) A (fun y => c3 (g a y) (g b y) (g x y))
  intro y _
  unfold c3
  have := hg.lt a y
  have := hg.lt b y
  have := hg.lt x y
  omega

theorem h2_bound (hg : Code U g d) (hw : Valid w d) {a b : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) :
    let R := (U.erase a).erase b
    h2w g w a b * ((d:ℝ)^2+d) ≤ h2w g w a b *
      (2 * (∑ x ∈ R, star g a b x) + ∑ x ∈ R, ∑ y ∈ R.erase x, square g a b x y) := by
  by_cases h : tt (g a b) = 0
  · simp [h2w,h]
  exact mul_le_mul_of_nonneg_left (hg.hit a ha b hb h) (mul_nonneg hw.h2 (by positivity))

theorem h3_bound (hg : Code U g d) (hw : Valid w d) {a b x : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) (hx : x ∈ (U.erase a).erase b) :
    let A := ((U.erase a).erase b).erase x
    h3w g w a b x * ((d:ℝ)^2+d - 2*star g a b x) ≤ h3w g w a b x *
      (2 * (∑ y ∈ A, (star g a b y + square g a b x y)) +
        ∑ y ∈ A, ∑ z ∈ A.erase y, square g a b y z) := by
  by_cases h : tt (g a b) = 0
  · simp [h3w,h]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw.h3 _) (by positivity))
  have h₀ := hg.hit a ha b hb h
  let R := (U.erase a).erase b
  have hsym (y : V) : square g a b y x = square g a b x y := by
    unfold square
    rw [hg.sym y x]
    congr 1
    unfold cq
    rw [show bd (g a y)+bd (g b y)+bd (g a x)+bd (g b x) =
        bd (g a x)+bd (g b x)+bd (g a y)+bd (g b y) by omega]
  have he : (∑ y ∈ R.erase x, ∑ z ∈ R.erase y, square g a b y z) =
      ∑ y ∈ R.erase x, (square g a b x y + ∑ z ∈ (R.erase x).erase y, square g a b y z) := by
    apply sum_congr rfl
    intro y hy
    have hx' : x ∈ R.erase y := mem_erase.mpr ⟨Ne.symm (mem_erase.mp hy).1,hx⟩
    rw [← add_sum_erase _ _ hx',hsym,erase_right_comm]
  dsimp only at h₀ ⊢
  rw [← add_sum_erase _ (star g a b) hx,← add_sum_erase _ (fun y => ∑ z ∈ R.erase y,
      square g a b y z) hx,he,sum_add_distrib] at h₀
  rw [sum_add_distrib]
  unfold R at h₀
  linarith

end
end RD.Tr

end

/- TrFour -/

section

open scoped Classical
open Finset

namespace RD.Tr

open FC
noncomputable section
variable {V : Type} {d : ℕ} {U : Finset V} {g : V → V → ℕ} {w : Weights}

theorem v5_eq (g : V → V → ℕ) (w : Weights) (s : ℝ) (a b x y z : V) :
    v5 g w s a b x y z = w.D4 (ev4 g c4 a b x y) * cost g a z -
      h3w g w a b x * square g a b y z - zf g w a b x y z := by
  unfold v5 ev5 r5 ev4 cost h3w ev3 square zf ev3
  ring

theorem v4_eq (g : V → V → ℕ) (w : Weights) (s : ℝ) (a b x y : V) :
    v4 g w s a b x y = w.D3 (ev3 g c3 a b x) * cost g a y -
      (s-cost g a b-cost g a x-cost g a y)*w.D4 (ev4 g c4 a b x y) -
      2*h3w g w a b x*(star g a b y + square g a b x y) -
      h2w g w a b*square g a b x y - zf g w a b x y y := by
  simp only [v4,ev4,r4,cost,h3w,h2w,star,square,zf,ev3]
  ring

theorem four_bound (hg : Code U g d) (hw : Valid w d) {a b x y : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) (hx : x ∈ (U.erase a).erase b)
    (hy : y ∈ ((U.erase a).erase b).erase x) :
    let A := ((U.erase a).erase b).erase x
    v4 g w d a b x y + (∑ z ∈ A.erase y, v5 g w d a b x y z) ≤
      w.D3 (ev3 g c3 a b x) * cost g a y -
      2*h3w g w a b x*(star g a b y + square g a b x y) -
      h2w g w a b*square g a b x y -
      h3w g w a b x*(∑ z ∈ A.erase y, square g a b y z) -
      (∑ z ∈ A, zf g w a b x y z) := by
  have hd := hg.deg a ha
  rw [← add_sum_erase _ _ hb,← add_sum_erase _ _ hx,← add_sum_erase _ _ hy] at hd
  have hm := mul_le_mul_of_nonneg_left hd (hw.d4 (ev4 g c4 a b x y))
  dsimp only
  rw [v4_eq,← add_sum_erase _ (zf g w a b x y) hy]
  simp only [v5_eq,sum_sub_distrib,← Finset.mul_sum]
  linarith only [hm]

theorem red_four (hg : Code U g d) (hw : Valid w d) {a b x : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) (hx : x ∈ (U.erase a).erase b) :
    let A := ((U.erase a).erase b).erase x
    (∑ y ∈ A, (v4 g w d a b x y + ∑ z ∈ A.erase y, v5 g w d a b x y z)) ≤
      w.D3 (ev3 g c3 a b x) * ((d:ℝ)-cost g a b-cost g a x) -
      h2w g w a b*(∑ y ∈ A, square g a b x y) -
      h3w g w a b x*((d:ℝ)^2+d-2*star g a b x) := by
  have hd := hg.deg a ha
  rw [← add_sum_erase _ _ hb,← add_sum_erase _ _ hx] at hd
  have hm := mul_le_mul_of_nonneg_left hd (hw.d3 (ev3 g c3 a b x))
  have hg' := zf_pos hg hw a b x (((U.erase a).erase b).erase x)
  have hh := h3_bound hg hw ha hb hx
  dsimp only at hh ⊢
  refine (sum_le_sum (fun _ hy => four_bound hg hw ha hb hx hy)).trans ?_
  simp only [sum_sub_distrib,← Finset.mul_sum]
  linarith only [hm,hg',hh]

end
end RD.Tr

end

/- TrThree -/

section

open scoped Classical
open Finset

namespace RD.Tr

open FC
noncomputable section
variable {V : Type} {d : ℕ} {U : Finset V} {g : V → V → ℕ} {w : Weights}

def acc3 (U : Finset V) (g : V → V → ℕ) (w : Weights) (d : ℕ) (a b x : V) :=
  let A := ((U.erase a).erase b).erase x
  ev3 g (r3 w d) a b x + ∑ y ∈ A, (v4 g w d a b x y + ∑ z ∈ A.erase y, v5 g w d a b x y z)

def acc2 (U : Finset V) (g : V → V → ℕ) (w : Weights) (d : ℕ) (a b : V) :=
  r2 w d (g a b) + ∑ x ∈ (U.erase a).erase b, acc3 U g w d a b x

theorem v3_eq (g : V → V → ℕ) (w : Weights) (s : ℝ) (a b x : V) :
    ev3 g (r3 w s) a b x = w.D2 (g a b) * cost g a x -
      (s-cost g a b-cost g a x)*w.D3 (ev3 g c3 a b x) +
      h3w g w a b x*(s^2+s-2*star g a b x) - 2*h2w g w a b*star g a b x := by
  simp only [ev3,r3,cost,h3w,h2w,star]
  ring

theorem three_bound (hg : Code U g d) (hw : Valid w d) {a b x : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) (hx : x ∈ (U.erase a).erase b) :
    let A := ((U.erase a).erase b).erase x
    acc3 U g w d a b x ≤ w.D2 (g a b) * cost g a x -
      2*h2w g w a b*star g a b x - h2w g w a b*(∑ y ∈ A, square g a b x y) := by
  have hh := red_four hg hw ha hb hx
  dsimp only [acc3] at hh ⊢
  rw [v3_eq]
  linarith only [hh]

theorem two_bound (hg : Code U g d) (hw : Valid w d) {a b : V}
    (ha : a ∈ U) (hb : b ∈ U.erase a) :
    acc2 U g w d a b ≤ w.D1 * cost g a b := by
  have hd := hg.deg a ha
  rw [← add_sum_erase _ _ hb] at hd
  have hm := mul_le_mul_of_nonneg_left hd (hw.d2 (g a b))
  have hh := h2_bound hg hw ha hb
  dsimp only at hh
  have he : r2 w d (g a b) = w.D1 * cost g a b - ((d:ℝ)-cost g a b)*w.D2 (g a b)
      + h2w g w a b*((d:ℝ)^2+d) := rfl
  unfold acc2
  rw [he]
  have hs := sum_le_sum (s := (U.erase a).erase b) (fun _ hx => three_bound hg hw ha hb hx)
  simp only [sum_sub_distrib,← Finset.mul_sum] at hs
  linarith only [hm,hh,hs]

theorem avg_bound (hg : Code U g d) (hw : Valid w d) :
    (∑ a ∈ U, ∑ b ∈ U.erase a, acc2 U g w d a b) ≤ U.card * ((d:ℝ)*w.D1) := by
  have hs (a : V) (ha : a ∈ U) : (∑ b ∈ U.erase a, acc2 U g w d a b) ≤ (d:ℝ)*w.D1 := by
    refine (sum_le_sum (fun _ hb => two_bound hg hw ha hb)).trans ?_
    rw [← Finset.mul_sum,mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (hg.deg _ ha) hw.d1
  simpa using (sum_le_sum hs)

end
end RD.Tr

end

/- TrAverage -/

section

open scoped Classical
open Finset

namespace RD.Tr

open FC
noncomputable section
variable {V : Type} {d : ℕ} {U : Finset V} {g : V → V → ℕ} {w : Weights}

def sum4 (U : Finset V) (g : V → V → ℕ) :=
  ∑ a ∈ U, ∑ b ∈ U.erase a, ∑ x ∈ (U.erase a).erase b, ∑ y ∈ ((U.erase a).erase b).erase x,
    ev4 g q4 a b x y

def sum5 (U : Finset V) (g : V → V → ℕ) :=
  ∑ a ∈ U, ∑ b ∈ U.erase a, ∑ x ∈ (U.erase a).erase b, ∑ y ∈ ((U.erase a).erase b).erase x,
    ∑ z ∈ (((U.erase a).erase b).erase x).erase y, ev5 g q5 a b x y z

set_option maxHeartbeats 1000000 in
theorem avg_lower (hg : Code U g d) (hw : Valid w d) :
    w.t * d * (sum5 U g + 4*sum4 U g : ℕ) ≤ U.card * ((d:ℝ)*w.D1) := by
  have hn : ∀ a ∈ U, ∀ b ∈ U, g a b < 3 := fun a _ b _ => hg.lt a b
  have h₂ := hw.g2 U g hg.sym hn
  have h₃ := hw.g3 U g hg.sym hn
  have h₄ := hw.g4 U g hg.sym hn
  have h₅ := hw.g5 U g hg.sym hn
  simp only [pop,↓reduceIte] at h₂ h₃ h₄ h₅
  refine le_trans ?_ (avg_bound hg hw)
  simp only [sum4,sum5,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    acc2,acc3,v4,v5,ev3,ev4,ev5,sum_add_distrib,← Finset.mul_sum]
  linarith only [h₂,h₃,h₄,h₅]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}

theorem tag_q4 (hS : S ⊆ G.edgeFinset) {u a b x : V}
    (hu : a ≠ u) (hb : b ≠ u) (hx : x ≠ u) :
    ev4 (tag G S) q4 u a b x = box4 G S u a b x := by
  unfold ev4 q4 box4
  rw [tag_tt,tag_tt,tag_near hS hu,tag_near hS hb,tag_near hS hx]
  simp only [ite_and,ite_mul,one_mul,zero_mul]
  split_ifs <;> simp_all

theorem tag_q5 (hS : S ⊆ G.edgeFinset) {u a b x y : V}
    (hu : a ≠ u) (hb : b ≠ u) (hx : x ≠ u) (hy : y ≠ u)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    ev5 (tag G S) q5 u a b x y = box5 G S u a b x y := by
  unfold ev5 q5 box5
  rw [tag_tt,tag_tt,tag_near hS hu,tag_near hS hb,tag_near hS hx,tag_near hS hy,
    tag_cq hS hxa hxb hya hyb]
  have hh : bd ((if near G u a then 1 else 0) + (if near G u b then 1 else 0)) =
      if near G u a ∨ near G u b then 1 else 0 := by
    by_cases h₁ : near G u a <;> by_cases h₂ : near G u b <;> simp [h₁,h₂,bd]
  rw [hh]
  simp only [ite_and,ite_mul,one_mul,zero_mul]
  split_ifs <;> simp_all

theorem tag_sum4 (hS : S ⊆ G.edgeFinset) :
    let U := support S
    sum4 U (tag G S) = ∑ u ∈ U, ∑ a ∈ U.erase u, ∑ b ∈ (U.erase u).erase a,
      ∑ x ∈ ((U.erase u).erase a).erase b, box4 G S u a b x := by
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun a ha =>
    sum_congr rfl (fun b hb => sum_congr rfl (fun x hx => ?_))))
  simp only [mem_erase] at ha hb hx
  exact tag_q4 hS ha.1 hb.2.1 hx.2.2.1

theorem tag_sum5 (hS : S ⊆ G.edgeFinset) :
    let U := support S
    sum5 U (tag G S) = ∑ u ∈ U, ∑ a ∈ U.erase u, ∑ b ∈ (U.erase u).erase a,
      ∑ x ∈ ((U.erase u).erase a).erase b, ∑ y ∈ (((U.erase u).erase a).erase b).erase x,
        box5 G S u a b x y := by
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun a ha =>
    sum_congr rfl (fun b hb => sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_)))))
  simp only [mem_erase] at ha hb hx hy
  exact tag_q5 hS ha.1 hb.2.1 hx.2.2.1 hy.2.2.2.1 hx.2.1 hx.1 hy.2.2.1 hy.2.1

end
end RD.Tr

end

/- TrFee -/

section

open scoped Classical
open Finset

namespace RD

theorem fee_bound {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hne : S.Nonempty)
    (ze : ZeGoals G S G.maxDegree) {w : FC.Weights} (hw : FC.Valid w G.maxDegree) :
    ∃ u ∈ support S, (fee (see G) S (touch S (ball G u)) : ℝ) <
      theta G.maxDegree * (1 - theta G.maxDegree) * (cap G.maxDegree : ℝ)^2 := by
  let U := support S
  let d := G.maxDegree
  have hn : U.Nonempty := by
    obtain ⟨e,he⟩ := hne
    induction e using Sym2.ind with
    | _ a b => exact ⟨a,Ze.source he⟩
  have hpos : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hd : 0 < (d:ℝ) := by
    have h := ze.deg
    exact_mod_cast (show 0 < G.maxDegree by omega)
  have hg := Tr.tag_code hS le_rfl ze
  have ha := Tr.avg_lower hg hw
  rw [Tr.tag_sum4 hS,Tr.tag_sum5 hS,← fee_box hS] at ha
  have hc : 2*(cap d : ℝ) = d * ((d:ℝ)+1) := by exact_mod_cast Ze.twice_cap d
  have hp := mul_lt_mul_of_pos_left hw.price hpos
  have hf := ha.trans_lt hp
  change (w.t*d) * ((↑(4 * ∑ u ∈ U, fee (see G) S (touch S (ball G u)) : ℕ)) : ℝ) <
    U.card * (w.t*d*theta d*(1-theta d)*((d:ℝ)*(d+1))^2) at hf
  rw [← hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at hf
  by_contra! h
  have hsum : U.card * (theta d*(1-theta d)*(cap d:ℝ)^2) ≤
      ∑ u ∈ U, (fee (see G) S (touch S (ball G u)):ℝ) := by
    simpa using sum_le_sum h
  have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hw.pos.le hd.le)
  linarith only [hf,hm]

end RD

end

/- ZeApply -/

section

open Finset
open scoped Classical

namespace RD.Ze

open TC
variable {V : Type} {U : Finset V} {g : V → V → ℕ} {d : ℕ} {w : TC.Weights}
  {x y z v : V}

theorem one_bound (h : Dense U g d) (hw : TC.Valid w d U.card) (k p : ℕ)
    (hx : x ∈ U) : base w d U.card k p + ∑ y ∈ U, TC.one w k p (g x y) ≤ 0 := by
  have he (a : ℕ) : bd a = tt a + emptyPair a := by
    unfold bd tt emptyPair
    split_ifs <;> omega
  have h1 : 1 ≤ ∑ y ∈ U, emptyPair (g x y) := by
    have h2 := h.diag x hx
    simp_rw [he,sum_add_distrib] at h2
    omega
  have ha : (∑ y ∈ U, (bd (g x y) : ℝ)) ≤ d+1 := by exact_mod_cast h.small x hx
  have hb : (1:ℝ) ≤ ∑ y ∈ U, (emptyPair (g x y) : ℝ) := by exact_mod_cast h1
  simp only [base, TC.one, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ha (hw.b k p),mul_le_mul_of_nonneg_left hb (hw.i k p)]

theorem two_bound (h : Dense U g d) (hw : TC.Valid w d U.card) (k p : ℕ) :
    base2 w d U.card k p + (∑ y ∈ U, ∑ z ∈ U, TC.two w k p (g y z)) ≤ 0 := by
  have ha : 8*(∑ y ∈ U, ∑ z ∈ U, (tt (g y z):ℝ)) ≤ 9*d*(d+1:ℝ) := by exact_mod_cast h.mass
  have hb : 3*(433*(d:ℝ)+70)*(d+1) ≤ 500*(∑ y ∈ U, ∑ z ∈ U, (mx (g y z):ℝ)) := by
    exact_mod_cast h.mix.le
  have hc : 320*w.C k p*(∑ y ∈ U, ∑ z ∈ U, (bd (g y z):ℝ)) ≤
      (320*((d:ℝ)+1)*U.card-43*d*(d+1))*w.C k p := by
    rcases hw.hc with ht | ht
    · have hi : 320*(∑ y ∈ U, ∑ z ∈ U, (bd (g y z):ℝ)) + 43*d*(d+1:ℝ) ≤
          320*((d:ℝ)+1)*U.card := by exact_mod_cast h.cut ht
      linarith only [mul_le_mul_of_nonneg_left hi (hw.c k p)]
    · simp [ht]
  simp only [base2,TC.two,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  linarith only [hc,mul_le_mul_of_nonneg_left ha (hw.h k p),mul_le_mul_of_nonneg_left hb (hw.m k p)]

theorem clean3 (h : Dense U g d) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    bad3 (g x y) (g x z) (g y z) = 0 := by
  unfold bad3
  split
  · rename_i he
    exact False.elim (he.2.not_ge (h.cover x hx y hy z hz he.1))
  · rfl

theorem clean4 (h : Dense U g d) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hv : v ∈ U) :
    bad4 (g x y) (g x z) (g y z) (g x v) (g y v) (g z v) = 0 := by
  unfold bad4
  split
  · rename_i he
    exact False.elim (he.2.2.not_ge (h.complete x hx y hy z hz v hv he.1 he.2.1))
  · exact clean3 h hx hy hz

end RD.Ze

end

/- ZeTel -/

section

open Finset
open scoped Classical

namespace RD.Ze

open TC
variable {V : Type} {U : Finset V} {g : V → V → ℕ} {d : ℕ} {w : TC.Weights}
  {x y z v : V}

noncomputable def v3 (w : TC.Weights) (d n : ℕ) (g : V → V → ℕ) (x y z : V) :=
  r3 w d n (g x y) (g x z) (g y z)

noncomputable def v4 (w : TC.Weights) (g : V → V → ℕ) (x y z v : V) :=
  r4 w (g x y) (g x z) (g y z) (g x v) (g y v) (g z v)

noncomputable def z2 (w : TC.Weights) (g : V → V → ℕ) (x y z v : V) :=
  w.Z2 (g x y) (TC.ext (g x z) (g y z)) (TC.ext (g x v) (g y v))

theorem level3 (h : Dense U g d) (hw : TC.Valid w d U.card)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    v3 w d U.card g x y z + (∑ v ∈ U, v4 w g x y z v) ≤
      TC.one w 2 (g x y) (g x z) + TC.two w 1 0 (g y z) - w.Z1 (g x y) (g x z) +
      (∑ v ∈ U, TC.two w 2 (g x y) (g z v)) - (∑ v ∈ U, z2 w g x y z v) := by
  have he (v : V) (hv : v ∈ U) :
      v4 w g x y z v = TC.one w 3 (TC.c3 (g x y) (g x z) (g y z)) (g x v) +
        TC.two w 2 (g x y) (g z v) - z2 w g x y z v := by
    simp only [v4,r4,z2,clean4 h hx hy hz hv,Nat.cast_zero,mul_zero,add_zero]
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib]
  simp only [v3,r3,clean3 h hx hy hz,Nat.cast_zero,mul_zero,add_zero]
  linarith only [one_bound h hw 3 (TC.c3 (g x y) (g x z) (g y z)) hx]

theorem level2 (h : Dense U g d) (hw : TC.Valid w d U.card)
    (hx : x ∈ U) (hy : y ∈ U) :
    r2 w d U.card (g x y) + (∑ z ∈ U, v3 w d U.card g x y z) +
      (∑ z ∈ U, ∑ v ∈ U, v4 w g x y z v) ≤
      TC.one w 1 0 (g x y) + (∑ z ∈ U, TC.two w 1 0 (g y z)) -
        (∑ z ∈ U, w.Z1 (g x y) (g x z)) := by
  have hZ : 0 ≤ ∑ z ∈ U, ∑ v ∈ U, z2 w g x y z v := by
    refine hw.gram2 (g x y) U (fun z => TC.ext (g x z) (g y z)) ?_
    intro z hz
    have ha := h.bounded x hx z hz
    have hb := h.bounded y hy z hz
    unfold TC.ext
    omega
  have hh := sum_le_sum (fun z hz => level3 h hw hx hy hz)
  simp only [sum_sub_distrib,sum_add_distrib] at hh
  unfold r2
  linarith only [hZ,hh,one_bound h hw 2 (g x y) hx,two_bound h hw 2 (g x y)]

theorem level1 (h : Dense U g d) (hw : TC.Valid w d U.card) (hx : x ∈ U) :
    r1 w d U.card + (∑ y ∈ U, r2 w d U.card (g x y)) +
      (∑ y ∈ U, ∑ z ∈ U, v3 w d U.card g x y z) +
      (∑ y ∈ U, ∑ z ∈ U, ∑ v ∈ U, v4 w g x y z v) ≤ 0 := by
  have hZ := hw.gram1 U (g x) (h.bounded x hx)
  have hh := sum_le_sum (fun y hy => level2 h hw hx hy)
  simp only [sum_sub_distrib,sum_add_distrib] at hh
  unfold r1
  linarith only [hZ,hh,one_bound h hw 1 0 hx,two_bound h hw 1 0]

end RD.Ze

namespace RD
open Ze

theorem dense_false {V : Type} [Fintype V] {U : Finset V} {g : V → V → ℕ} {d : ℕ}
    (h : Dense U g d) {w : TC.Weights} (hw : TC.Valid w d U.card) : False := by
  have h1 := sum_le_sum (fun x hx => level1 h hw hx)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_zero] at h1
  have h2 := hw.g2 U g h.symm h.bounded
  have h3 := hw.g3 U g h.symm h.bounded
  have h4 := hw.g4 U g h.symm h.bounded
  simp only [pop, Bool.false_eq_true, ↓reduceIte] at h2 h3 h4
  have h0 : 0 < (U.card:ℝ) := by exact_mod_cast (show 0 < U.card by have := h.lo; omega)
  unfold v3 v4 at h1
  linarith only [h1,h2,h3,h4,mul_pos h0 hw.price]

end RD

end

/- TrMain -/

section

open Finset
open scoped Classical

namespace RD

namespace Tr

private theorem critical_subset {E : Type} {R : E → E → Prop} {C : ℕ}
    {A : Finset E} (hA : ¬ Paint R C A) :
    ∃ S ⊆ A, S.Nonempty ∧ Critical R C S := by
  let F := A.powerset.filter (fun S => ¬Paint R C S)
  have hf : F.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hA⟩⟩
  obtain ⟨S,hS,hs⟩ := exists_min_image F Finset.card hf
  obtain ⟨hm,hbad⟩ := mem_filter.mp hS
  have hw := mem_powerset.mp hm
  refine ⟨S,hw,?_,hbad,?_⟩
  · by_contra! h
    rw [h] at hbad
    exact hbad ⟨fun _ => 0,by simp,by simp⟩
  · intro A' ha
    by_contra hc
    have hh := hs A' (mem_filter.mpr ⟨mem_powerset.mpr (ha.1.trans hw),hc⟩)
    exact (card_lt_card ha).not_ge hh

private theorem theta_bds {d : ℕ} (h : 4 ≤ d) :
    10 ≤ cap d ∧ 86/100 ≤ theta d ∧ theta d < 1 ∧ (15 ≤ cap d ∨ 90/100 ≤ theta d) := by
  have hd : (4:ℝ) ≤ d := by exact_mod_cast h
  have hp : 0 < 500 * (d:ℝ) := by linarith
  unfold theta
  refine ⟨by nlinarith [Ze.twice_cap d],(le_div_iff₀ hp).mpr (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith),?_⟩
  by_cases hh : 5 ≤ d
  · exact .inl (by nlinarith [Ze.twice_cap d])
  right
  apply (le_div_iff₀ hp).mpr
  have hd' : (d:ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
  linarith

theorem paint_all
    (hF : ∀ d : ℕ, 4 ≤ d → ∃ w : FC.Weights, FC.Valid w d)
    (hT : ∀ d n : ℕ, 4 ≤ d → d+1 < n → 2*n ≤ 3*(d+1) → ∃ w : TC.Weights, TC.Valid w d n)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Paint (see G) (cap G.maxDegree) G.edgeFinset := by
  have no : NoDense := by
    intro V' _ U g d hu
    obtain ⟨w,hw⟩ := hT d U.card hu.deg hu.lo hu.hi
    exact dense_false hu hw
  by_contra h
  obtain ⟨S,hS,hne,hcrit⟩ := critical_subset h
  have ze := zeGoals barrierSmall G S hS hcrit
  obtain ⟨w,hw⟩ := hF G.maxDegree ze.deg
  obtain ⟨u,hu,hfee⟩ := fee_bound hS hne ze hw
  obtain ⟨hlo,hhi⟩ := ze.local_size u hu
  obtain ⟨hC,ht,ht',hcase⟩ := theta_bds ze.deg
  have hr (e : Sym2 V) (he : e ∈ S) : see G e e :=
    see_refl G (SimpleGraph.mem_edgeFinset.mp (hS he))
  obtain ⟨L,T,X,hb,hl⟩ := barrierAlt hr (see_symm G) hcrit ze.hit hC Ze.touch_sub
    (by rw [mul_comm]; exact hhi) hlo ht ht' hcase hfee
  exact hl.not_ge (block_bound no hS ze Ze.touch_sub hb)

end Tr

theorem main
    (hF : ∀ d : ℕ, 4 ≤ d → ∃ w : FC.Weights, FC.Valid w d)
    (hT : ∀ d n : ℕ, 4 ≤ d → d+1 < n → 2*n ≤ 3*(d+1) → ∃ w : TC.Weights, TC.Valid w d n) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], ∃ c : G.edgeSet → Fin ((G.maxDegree+1).choose 2),
    (∀ u v w (h : G.Adj u v) (g : G.Adj u w), v ≠ w → c ⟨s(u,v),G.mem_edgeSet.mpr h⟩ ≠ c ⟨s(u,w),G.mem_edgeSet.mpr g⟩) ∧ ∀ a b x y (h : G.Adj a x) (g : G.Adj b y), G.Adj a b → G.Adj a y → G.Adj b x → x ≠ y → c ⟨s(a,x),G.mem_edgeSet.mpr h⟩ ≠ c ⟨s(b,y),G.mem_edgeSet.mpr g⟩ := by
  intro V inst G dec
  obtain ⟨c,hc,hneq⟩ := Tr.paint_all hF hT G
  refine ⟨fun e => ⟨c e.val,hc _ (SimpleGraph.mem_edgeFinset.mpr e.property)⟩,?_,?_⟩
  · intro u v w h g hvw hh
    refine hneq _ (Ze.mem_edge.mpr h) _ (Ze.mem_edge.mpr g) ?_ (see_mk G u v u w |>.mpr
      (Tr.four_left h g)) (congrArg Fin.val hh)
    rw [Ne,Sym2.eq_iff]
    rintro (⟨_,he⟩ | ⟨he,_⟩)
    · exact hvw he
    · exact g.ne he
  · intro a b x y h g hab hay hbx _ hh
    have hsee : see G s(a,x) s(b,y) := (see_mk _ _ _ _ _).mpr
      (.inl ⟨.inr hab,.inr hay,.inl (.inr hbx.symm)⟩)
    refine hneq _ (Ze.mem_edge.mpr h) _ (Ze.mem_edge.mpr g) ?_ hsee (congrArg Fin.val hh)
    rw [Ne,Sym2.eq_iff]
    rintro (⟨he,_⟩ | ⟨he,_⟩)
    · exact hab.ne he
    · exact hay.ne he

end RD

end
