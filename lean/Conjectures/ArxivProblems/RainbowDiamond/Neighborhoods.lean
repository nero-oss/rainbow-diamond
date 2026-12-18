import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
The local estimates use closed neighborhoods in the original graph.
A small cut separates the two ends of no critical edge. The tighter
separation calculation combines two bounds with weights one and four.
The high side would yield the special matching obstruction. This gives
the cut inequality needed for the support of a large block.
-/

/- ZeGoals -/

section

namespace RD

open Finset
open scoped Classical

structure ZeGoals {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (d : ℕ) : Prop where
  hit : ∀ e ∈ S, cap d + 1 ≤ hits (see G) S e ∧ 8 * hits (see G) S e ≤ 9 * cap d
  deg : 4 ≤ d
  local_size : ∀ u ∈ support S, cap d ≤ 2 * (touch S (ball G u)).card ∧
    2 * (touch S (ball G u)).card ≤ 3 * cap d
  cut : ∀ U ⊆ support S, d + 1 ≤ 2 * U.card → 5 * U.card ≤ 6 * (d+1) →
    320 * (2 * (inside G.edgeFinset U).card) + 43 * d * (d+1) < 320 * d * U.card
  overlap : ∀ x y : V, s(x,y) ∈ S → d+2 < 2 * (ball G x ∩ ball G y).card ∧
    20 * (ball G x ∩ ball G y).card ≤ 19 * (d+1)

end RD

end

/- ZeBase -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

noncomputable def nei (S : Finset (Sym2 V)) (x : V) := univ.filter (fun y => s(x,y) ∈ S)

@[simp] theorem mem_nei : y ∈ nei S x ↔ s(x,y) ∈ S := by simp [nei]

@[simp] theorem mem_support : x ∈ support S ↔ ∃ y, s(x,y) ∈ S := by simp [support]

omit [DecidableRel G.Adj] in
@[simp] theorem mem_ball : y ∈ ball G x ↔ near G x y := by simp [ball]

omit [Fintype V] in
@[simp] theorem mem_in : s(x,y) ∈ inside S U ↔ s(x,y) ∈ S ∧ x ∈ U ∧ y ∈ U := by
  simp [inside, Sym2.mem_iff]

omit [Fintype V] in
@[simp] theorem mem_touch : s(x,y) ∈ touch S U ↔ s(x,y) ∈ S ∧ (x ∈ U ∨ y ∈ U) := by
  simp [touch, Sym2.mem_iff, or_and_right, exists_or]

omit [Fintype V] in
theorem in_sub : inside S U ⊆ S := filter_subset _ _

omit [Fintype V] in
theorem touch_sub : touch S U ⊆ S := filter_subset _ _

theorem source (h : s(x,y) ∈ S) : x ∈ support S := mem_support.mpr ⟨_,h⟩

theorem target (h : s(x,y) ∈ S) : y ∈ support S :=
  source (y := x) (by rw [Sym2.eq_swap]; exact h)

omit [DecidableRel G.Adj] in
theorem ball_self : x ∈ ball G x := mem_ball.mpr (.inl rfl)

omit [DecidableRel G.Adj] in
theorem sym (h : y ∈ ball G x) : x ∈ ball G y := by
  rcases mem_ball.mp h with h | h
  · exact mem_ball.mpr (.inl h.symm)
  · exact mem_ball.mpr (.inr h.symm)

@[simp] theorem mem_edge : s(x,y) ∈ G.edgeFinset ↔ G.Adj x y :=
  SimpleGraph.mem_edgeFinset.trans (G.mem_edgeSet)

theorem adj (hS : S ⊆ G.edgeFinset) (h : s(x,y) ∈ S) : G.Adj x y := mem_edge.mp (hS h)

theorem ball_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ball G x = insert x (G.neighborFinset x) := by
  ext z
  simp [near, eq_comm]

theorem ball_card (hd : G.maxDegree ≤ d) (x : V) : (ball G x).card ≤ d + 1 := by
  rw [ball_eq, card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]
  exact Nat.add_le_add_right ((G.degree_le_maxDegree x).trans hd) _

theorem nei_mono (h : S ⊆ T) (x : V) : nei S x ⊆ nei T x :=
  fun _ hy => mem_nei.mpr (h (mem_nei.mp hy))

theorem nei_card (hd : G.maxDegree ≤ d) (h : S ⊆ G.edgeFinset) (x : V) :
    (nei S x).card ≤ d := by
  have h' : nei S x ⊆ G.neighborFinset x :=
    fun _ hy => (G.mem_neighborFinset _ _).mpr (adj h (mem_nei.mp hy))
  exact (card_le_card h').trans (by rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree x).trans hd)

theorem nei_supp (S : Finset (Sym2 V)) (x : V) : nei S x ⊆ support S :=
  fun _ hy => target (mem_nei.mp hy)

theorem twice_cap (d : ℕ) : 2 * cap d = d * (d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    unfold cap at *
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem edge_sum {f : V → V → ℕ} {g : Sym2 V → ℕ} (hS : S ⊆ G.edgeFinset)
    (hh : ∀ x y, s(x,y) ∈ S → x ∈ U ∧ y ∈ U)
    (he : ∀ x y, s(x,y) ∈ S → f x y + f y x = g s(x,y)) :
    ∑ x ∈ U, ∑ y ∈ nei S x, f x y = ∑ e ∈ S, g e := by
  have aux (x : V) :
      (∑ y ∈ nei S x, f x y) = ∑ e ∈ S, ∑ y ∈ univ, if s(x,y) = e then f x y else 0 := by
    rw [sum_comm, nei, sum_filter]
    exact sum_congr rfl fun y _ => by simp
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro h
    have hn := (adj hS h).ne
    obtain ⟨hi,hj⟩ := hh _ _ h
    rw [← he _ _ h, ← sum_ite_eq_of_mem U i (fun _ => f i j) hi,
      ← sum_ite_eq_of_mem U j (fun _ => f j i) hj, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases ha : x = i
    · subst x
      simp [hn,hn.symm]
    by_cases hb : x = j
    · subst x
      simp [hn,ha]
    simp [ha,hb,Ne.symm ha,Ne.symm hb]

theorem incid (hS : S ⊆ G.edgeFinset) (U : Finset V) :
    ∑ x ∈ U, (nei S x).card = (touch S U).card + (inside S U).card := by
  have h := edge_sum (U := univ) (f := fun x _ => if x ∈ U then 1 else 0)
    (g := fun e => (if e ∈ touch S U then 1 else 0) + (if e ∈ inside S U then 1 else 0))
    hS (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) (by
      intro x y h
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx,hy,h])
  have hx : S.filter (· ∈ touch S U) = touch S U :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr touch_sub)
  have hy : S.filter (· ∈ inside S U) = inside S U :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr in_sub)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [sum_boole, sum_boole, hx, hy, Nat.cast_id, Nat.cast_id] at h
  simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using h

theorem total (hS : S ⊆ G.edgeFinset) (hU : support S ⊆ U) :
    ∑ x ∈ U, (nei S x).card = 2 * S.card := by
  have he := edge_sum (U := U) (f := fun _ _ => 1) (g := fun _ => 2) hS
    (fun _ _ h => ⟨hU (source h), hU (target h)⟩) (fun _ _ _ => rfl)
  simpa [mul_comm] using he

theorem inside_bound (hS : S ⊆ G.edgeFinset) (U : Finset V) :
    2 * (inside S U).card + U.card ≤ U.card^2 := by
  have hU : support (inside S U) ⊆ U := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_support.mp hx
    exact (mem_in.mp hy).2.1
  rw [← total (in_sub.trans hS) hU]
  have h : ∀ x ∈ U, (nei (inside S U) x).card + 1 ≤ U.card := by
    intro x hx
    have hn : x ∉ nei (inside S U) x := fun h => (adj (in_sub.trans hS) (mem_nei.mp h)).ne rfl
    rw [← card_insert_of_notMem hn]
    exact card_le_card (insert_subset hx ((nei_supp _ _).trans hU))
  simpa [sum_add_distrib, sq] using sum_le_sum h

theorem max_sum {α : Type} (A : Finset α) (f : α → ℕ) {d : ℕ} (hf : ∀ a ∈ A, f a ≤ d) :
    ∑ a ∈ A, f a ≤ A.card * d := by
  simpa using (sum_le_sum hf)

theorem supp_in (S : Finset (Sym2 V)) (U : Finset V) : support (inside S U) ⊆ U := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_support.mp hx
  exact (mem_in.mp hy).2.1

theorem supp_sub (hs : S ⊆ T) : support S ⊆ support T := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_support.mp hx
  exact source (hs hy)

theorem maxinc (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset) (U : Finset V) :
    (touch S U).card + (inside S U).card ≤ U.card * d := by
  rw [← incid hS]
  exact max_sum _ _ (fun x _ => nei_card hd hS x)

omit [Fintype V] in
theorem inside_touch : inside S U ⊆ touch S U := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro h
    exact mem_touch.mpr ⟨(mem_in.mp h).1,.inl (mem_in.mp h).2.1⟩

omit [Fintype V] in
theorem in_mono (h : S ⊆ T) (hu : U ⊆ W) : inside S U ⊆ inside T W := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    obtain ⟨he,hx,hy⟩ := mem_in.mp he
    exact mem_in.mpr ⟨h he, hu hx, hu hy⟩

omit [Fintype V] in
theorem split (h : S ⊆ inside S W) :
    S.card ≤ (inside S U).card + (touch S (W \ U)).card := by
  have hb : S ⊆ inside S U ∪ touch S (W \ U) := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      obtain ⟨_,hx,hy⟩ := mem_in.mp (h he)
      by_cases hxu : x ∈ U
      · by_cases hyu : y ∈ U
        · exact mem_union_left _ (mem_in.mpr ⟨he,hxu,hyu⟩)
        · exact mem_union_right _ (mem_touch.mpr ⟨he,.inr (mem_sdiff.mpr ⟨hy,hyu⟩)⟩)
      · exact mem_union_right _ (mem_touch.mpr ⟨he,.inl (mem_sdiff.mpr ⟨hx,hxu⟩)⟩)
  exact (card_le_card hb).trans (card_union_le _ _)

theorem in_supp (hU : support S ⊆ U) : S ⊆ inside S U := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro h
    exact mem_in.mpr ⟨h,hU (source h),hU (target h)⟩

end RD.Ze

end

/- ZeQuad -/

section

namespace RD.Ze

theorem hard_one {d L F : ℕ} (hd : 4 ≤ d)
    (h0 : 94*cap d < 100*L) (h1 : (cap d+1-L)*L ≤ F)
    (h2 : 500*F ≤ 21 * cap d ^ 2) :
    36 * (cap d + 1) ≤ d^2 + 36*L := by
  have hC := twice_cap d
  have hp : 0 < cap d := by nlinarith
  have hi : 94*(cap d+1-L) ≤ 100*F / cap d := by
    rw [Nat.le_div_iff_mul_le hp]
    nlinarith only [h1,Nat.mul_le_mul_left (cap d+1-L) h0.le]
  have hh : 470*(cap d+1-L) ≤ 21*cap d := by
    have h := (Nat.le_div_iff_mul_le hp).mp hi
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [h,h2]
  by_cases he : d = 4
  · subst d
    norm_num [cap,Nat.choose_two_right] at *
    omega
  have hh' : 5 ≤ d := by omega
  nlinarith only [hh, hC, show cap d+1 ≤ (cap d+1-L)+L by omega,
    Nat.mul_le_mul_left d hh',Nat.zero_le d]

theorem cert1 {n d e L u J : ℕ} (he : e+2*L ≤ n*d) (hj : J ≤ d)
    (hJ : 36*(cap d+1) ≤ J^2+36*L) (hu : 6*n + J ≤ 3*u+6*(d+1))
    (hy : u*(3*n+J) ≤ 3*e+3*u*(d+1)) :
    d+1 < n := by
  have h1 : 3*(d+1) ≤ 3*n+J := by
    by_contra! h
    nlinarith only [h,he,hj,hJ,twice_cap d,Nat.zero_le e,
      Nat.mul_le_mul_left J hj,Nat.mul_le_mul_left d h.le]
  have h2 : (6*n+J)*(3*n+J)+18*(d+1)^2 ≤
      9*e + 9*(d+1)*(4*n+J) := by
    nlinarith only [hu,h1,hy]
  by_contra! h
  nlinarith only [he,hJ,twice_cap d,h2, hj,h,
    sq_nonneg ((n:ℤ)-(d+1)), Nat.mul_le_mul_left d h, Nat.zero_le e]

theorem cert2 {r d e L u J : ℕ} (he : e+2*L ≤ (d+1+r)*d)
    (hJ : 36*(cap d+1) ≤ J^2+36*L)
    (hu : 6*(d+1+r) + J ≤ 3*u+6*(d+1))
    (hy : u*(3*(d+1+r)+J) ≤ 3*e+3*u*(d+1)) :
    u*(3*r+J) ≤ 3*e ∧ 2*r < d ∧
    9*e ≥ (6*r+J)*(3*r+J) ∧ e*3 < u*J + 3*(d+1+r)*r := by
  have h0 : 6*r+J ≤ 3*u := by omega
  have h1 : u*(3*r+J) ≤ 3*e := by nlinarith only [hy]
  have h2 : (6*r+J)*(3*r+J) ≤ 9*e := by
    nlinarith only [h1,Nat.mul_le_mul_right (3*r+J) h0]
  refine ⟨h1,?_,h2,?_⟩
  · by_contra! hn
    nlinarith only [he,h2,hJ,twice_cap d,Nat.mul_le_mul_left r hn,
      Nat.zero_le (r*J),Nat.zero_le (J^2)]
  · nlinarith only [he,hJ,twice_cap d,Nat.mul_le_mul_right J h0,
      Nat.zero_le (r*J),Nat.zero_le (r^2),Nat.zero_le r,Nat.zero_le (J^2)]

theorem cert3 {d r e L t y J : ℕ}
    (hE : e+2*t = (d+1+r)*d) (hL : L ≤ t)
    (hJ : 36*(cap d+1) ≤ J^2+36*L)
    (h3 : 9*e ≥ (6*r+J)*(3*r+J))
    (h4 : 3*L + y ≤ 3*t)
    (h5 : d*r+2*t ≤ y+2*r^2+d*(d+1)) : False := by
  nlinarith only [hE,hL,hJ,h3,h4,h5,twice_cap d,Nat.zero_le (r*J)]

end RD.Ze

end

/- ZeHit -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

omit [DecidableRel G.Adj] in
theorem seen {a b : V} (h : see G s(x,y) s(a,b)) :
    a ∈ ball G x ∪ ball G y ∧ (a ∈ ball G x ∩ ball G y ∨ b ∈ ball G x ∩ ball G y) := by
  simp only [mem_union, mem_inter, mem_ball]
  rw [see_mk, four] at h
  tauto

omit [DecidableRel G.Adj] in
theorem on_seen (hc : ∀ e ∈ T, see G s(x,y) e) :
    support T ⊆ ball G x ∪ ball G y := by
  intro a ha
  obtain ⟨b,h⟩ := mem_support.mp ha
  exact (seen (hc _ h)).1

omit [DecidableRel G.Adj] in
theorem moves (hc : ∀ e ∈ T, see G s(x,y) e) {z : V}
    (hz : z ∉ ball G x ∩ ball G y) : nei T z ⊆ ball G x ∩ ball G y :=
  fun _ h => (seen (hc _ (mem_nei.mp h))).2.resolve_left hz

theorem outdeg (hT : T ⊆ G.edgeFinset) (hc : ∀ e ∈ T, see G s(x,y) e)
    (hxy : G.Adj x y) {z : V} (hz : z ∉ ball G x ∩ ball G y) :
    (nei T z).card + 1 ≤ (ball G x ∩ ball G y).card := by
  have hw : ∃ w ∈ ball G x ∩ ball G y, w ∉ nei T z := by
    by_cases ha : z ∈ ball G x
    · exact ⟨y, mem_inter.mpr ⟨mem_ball.mpr (.inr hxy),ball_self⟩,
        fun hy => hz (mem_inter.mpr ⟨ha,mem_ball.mpr (.inr (adj hT (mem_nei.mp hy)).symm)⟩)⟩
    exact ⟨x, mem_inter.mpr ⟨ball_self,mem_ball.mpr (.inr hxy.symm)⟩,
      fun hx => ha (mem_ball.mpr (.inr (adj hT (mem_nei.mp hx)).symm))⟩
  obtain ⟨w,hw,hn⟩ := hw
  rw [← card_insert_of_notMem hn]
  exact card_le_card (insert_subset hw (moves hc hz))

theorem outside_sum (hT : T ⊆ G.edgeFinset) (hc : ∀ e ∈ T, see G s(x,y) e)
    (hxy : G.Adj x y) (U : Finset V) (hu : ball G x ∩ ball G y ⊆ U) :
    let W := (ball G x ∪ ball G y) \ U
    (∑ z ∈ W, (nei T z).card) + W.card ≤ W.card * (ball G x ∩ ball G y).card := by
  let W := (ball G x ∪ ball G y) \ U
  have h := max_sum W (fun z => (nei T z).card + 1)
    (fun _ hz => outdeg hT hc hxy (fun h => (mem_sdiff.mp hz).2 (hu h)))
  simpa [sum_add_distrib, W] using h

theorem local_raw (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hxy : G.Adj x y) :
    let t := (ball G x ∩ ball G y).card
    let h := hits (see G) S s(x,y)
    2*h + 2*(d+1) + 2*t^2 ≤ (3*d+4)*t ∧
      h + (d+1) + t^2 ≤ (inside S (ball G x)).card + (d+2)*t := by
  let T := S.filter (see G s(x,y))
  let K := ball G x ∩ ball G y
  let U := ball G x ∪ ball G y
  have hT : T ⊆ G.edgeFinset := (filter_subset _ _).trans hS
  have hc : ∀ e ∈ T, see G s(x,y) e := fun _ h => (mem_filter.mp h).2
  have hK : K ⊆ U := inter_subset_left.trans subset_union_left
  have hi : ball G x ⊆ U := subset_union_left
  have hv := total hT (on_seen hc)
  have hf : 1 ≤ K.card := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨ball_self,mem_ball.mpr (.inr hxy.symm)⟩⟩
  have hU : U.card + K.card = (ball G x).card + (ball G y).card :=
    card_union_add_card_inter _ _
  have hx := ball_card hd x
  have hy := ball_card hd y
  change 2*T.card + 2*(d+1) + 2*K.card^2 ≤ (3*d+4)*K.card ∧
    T.card + (d+1) + K.card^2 ≤ (inside S (ball G x)).card + (d+2)*K.card
  constructor
  · have h1 := outside_sum hT hc hxy K (Subset.refl _)
    change (∑ z ∈ U \ K, (nei T z).card) + (U \ K).card ≤ (U \ K).card * K.card at h1
    have h2 := max_sum K (fun z => (nei T z).card) (fun z _ => nei_card hd hT z)
    have h3 := sum_sdiff hK (f := fun z => (nei T z).card)
    have h4 : (U \ K).card + 2*K.card ≤ 2*(d+1) := by
      have := card_sdiff_add_card_eq_card hK
      omega
    change (∑ z ∈ U, (nei T z).card) = _ at hv
    nlinarith only [h1,h2,h3,h4,hv,hf]
  · have h1 := outside_sum hT hc hxy (ball G x) inter_subset_left
    let W := U \ ball G x
    change (∑ z ∈ W, (nei T z).card) + W.card ≤ W.card * K.card at h1
    rw [incid hT] at h1
    have h2 := split (U := ball G x) (in_supp (on_seen hc))
    change T.card ≤ (inside T (ball G x)).card + (touch T W).card at h2
    have h3 : (inside T (ball G x)).card ≤ (inside S (ball G x)).card :=
      card_le_card (in_mono (filter_subset _ _) (Subset.refl _))
    have h4 : W.card + K.card ≤ d+1 := by
      have he : W.card + (ball G x).card = U.card := card_sdiff_add_card_eq_card hi
      omega
    nlinarith only [h1,h2,h3,h4,hf, Nat.zero_le (inside T W).card]

theorem hit_lo (hS : S ⊆ G.edgeFinset) (hc : Critical (see G) (cap d) S)
    {e : Sym2 V} (he : e ∈ S) : cap d + 1 ≤ hits (see G) S e :=
  hit_min (see_symm G) hc he (see_refl G (SimpleGraph.mem_edgeFinset.mp (hS he)))

theorem local_props (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hxy : s(x,y) ∈ S) :
    let t := (ball G x ∩ ball G y).card
    4 ≤ d ∧ 8 * hits (see G) S s(x,y) ≤ 9 * cap d ∧ d+2 < 2*t ∧
      cap d + t^2 + d+1 ≤ (inside S (ball G x)).card + (d+2)*t ∧
      2*cap d ≤ 4*(inside S (ball G x)).card := by
  let t := (ball G x ∩ ball G y).card
  have hle : t ≤ d+1 := (card_le_card inter_subset_left).trans (ball_card hd x)
  obtain ⟨ha,hb⟩ := local_raw hd hS (adj hS hxy)
  have hl := hit_lo hS hc hxy
  have hc' := twice_cap d
  have hu : 16*hits (see G) S s(x,y) ≤ 9*d^2 + 8*d := by
    unfold t at hle
    nlinarith only [ha, sq_nonneg ((4*(ball G x ∩ ball G y).card:ℤ) - (3*d+4))]
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · by_contra! h
    unfold t at hle
    nlinarith only [ha,hl,hc',h,hle]
  · omega
  · nlinarith only [hb,hl,hc', sq_nonneg ((2*(ball G x ∩ ball G y).card:ℤ) - (d+2)), Nat.zero_le d]


omit [Fintype V] [DecidableRel G.Adj] in
theorem crit_ne (hc : Critical (see G) (cap d) S) : S.Nonempty := by
  by_contra h
  apply hc.1
  simp [Paint, not_nonempty_iff_eq_empty.mp h]

theorem large_deg (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) : 4 ≤ d := by
  obtain ⟨e,h⟩ := crit_ne hc
  induction e using Sym2.ind with
  | _ x y => exact (local_props hd hS hc h).1

theorem hit_bds (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (e : Sym2 V) (he : e ∈ S) :
    cap d + 1 ≤ hits (see G) S e ∧ 8 * hits (see G) S e ≤ 9 * cap d := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨hit_lo hS hc he, (local_props hd hS hc he).2.1⟩

theorem local_size (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (u : V) (hu : u ∈ support S) :
    cap d ≤ 2 * (touch S (ball G u)).card ∧ 2 * (touch S (ball G u)).card ≤ 3 * cap d := by
  obtain ⟨v,hv⟩ := mem_support.mp hu
  have h1 := (local_props hd hS hc hv).2.2.2.2
  have h2 := card_le_card (inside_touch (S := S) (U := ball G u))
  have h3 := (maxinc hd hS (ball G u)).trans (Nat.mul_le_mul_right d (ball_card hd u))
  rw [mul_comm (d+1), ← twice_cap] at h3
  omega

theorem upper_overlap (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S)
    (cut : ∀ U ⊆ support S, d + 1 ≤ 2 * U.card → 5 * U.card ≤ 6 * (d+1) →
      320 * (2 * (inside G.edgeFinset U).card) + 43 * d * (d+1) < 320 * d * U.card)
    (x y : V) (hxy : s(x,y) ∈ S) :
    20 * (ball G x ∩ ball G y).card ≤ 19 * (d+1) := by
  let U := ball G x ∩ support S
  let t := (ball G x ∩ ball G y).card
  have ht : t ≤ d+1 := (card_le_card inter_subset_left).trans (ball_card hd x)
  have hu : U.card ≤ d+1 := (card_le_card inter_subset_left).trans (ball_card hd x)
  have hh : inside S (ball G x) ⊆ inside S U := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      obtain ⟨h,ha,hb⟩ := mem_in.mp he
      exact mem_in.mpr ⟨h,mem_inter.mpr ⟨ha,source h⟩,mem_inter.mpr ⟨hb,target h⟩⟩
  have hi := hh.trans (in_mono hS (Subset.refl _))
  have hb := card_le_card hi
  have h0 := (local_props hd hS hc hxy).2.2.2.1
  have h1 := maxinc hd hS U
  have h2 := card_le_card (inside_touch (S := S) (U := U))
  by_contra! hf
  change 19*(d+1) < 20*t at hf
  change cap d + t^2 + d+1 ≤ _ + (d+2)*t at h0
  have h4 : 9*d*(d+1) ≤ 20*(inside S (ball G x)).card := by
    nlinarith only [h0,twice_cap d, hf, ht, Nat.mul_le_mul_right d hf.le,
      sq_nonneg ((t:ℤ) - (d+1)), Nat.zero_le d]
  have h5 : d+1 ≤ 2*U.card := by
    by_contra! h
    have ha := large_deg hd hS hc
    nlinarith only [h1,h2,h4,card_le_card hh,h,ha,Nat.mul_le_mul_left d h.le]
  have h6 := cut U inter_subset_right h5 (by omega)
  nlinarith only [h4,hb,h6,Nat.mul_le_mul_left d hu]

end RD.Ze

end

/- ZeTrim -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

theorem remove (hS : S ⊆ G.edgeFinset) (x : V) (U : Finset V) :
    (inside S U).card ≤ (inside S (U.erase x)).card + (nei (inside S U) x).card := by
  have hold : inside S U ⊆ inside S (U.erase x) ∪ touch (inside S U) {x} := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      obtain ⟨hs, ha, hb⟩ := mem_in.mp h
      by_cases hn : a = x ∨ b = x
      · exact mem_union_right _ (mem_touch.mpr ⟨h, by simpa using hn⟩)
      rw [not_or] at hn
      exact mem_union_left _ (mem_in.mpr ⟨hs,mem_erase.mpr ⟨hn.1,ha⟩,mem_erase.mpr ⟨hn.2,hb⟩⟩)
  have h1 := incid (in_sub (U := U) |>.trans hS) ({x} : Finset V)
  rw [sum_singleton] at h1
  have h2 := (card_le_card hold).trans (card_union_le _ _)
  omega

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (U : Finset V) : Prop :=
  320 * d * U.card ≤ 320 * (2 * (inside G.edgeFinset U).card) + 43 * d * (d+1)

def Large (G : SimpleGraph V) (d : ℕ) (U : Finset V) (x : V) : Prop :=
  d + 1 < 2*(ball G x ∩ U).card

theorem trim (hd : 4 ≤ d) (hU : d+1 ≤ 2*U.card) (hs : Sparse G d U) :
    ∃ W ⊆ U, d+1 ≤ 2*W.card ∧ Sparse G d W ∧ ∀ x ∈ W, Large G d W x := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hh : ∀ x ∈ U, Large G d U x
    · exact ⟨U,Subset.refl _,hU,hs,hh⟩
    push Not at hh
    obtain ⟨x,hx,hb⟩ := hh
    have he : (U.erase x).card + 1 = U.card := card_erase_add_one hx
    have hk : (nei (inside G.edgeFinset U) x).card + 1 ≤ (ball G x ∩ U).card := by
      have hn : x ∉ nei (inside G.edgeFinset U) x := fun hz =>
        (mem_edge.mp (in_sub (mem_nei.mp hz))).ne rfl
      rw [← card_insert_of_notMem hn]
      refine card_le_card (insert_subset (mem_inter.mpr ⟨ball_self,hx⟩) ?_)
      intro y hy
      have hm := mem_in.mp (mem_nei.mp hy)
      exact mem_inter.mpr ⟨mem_ball.mpr (.inr (mem_edge.mp hm.1)),hm.2.2⟩
    have hs' : Sparse G d (U.erase x) := by
      unfold Sparse at *
      unfold Large at hb
      have hp := remove (Subset.refl G.edgeFinset) x U
      nlinarith only [hs,hp,hb,hk,congrArg (d * ·) he]
    have hu' : d+1 ≤ 2*(U.erase x).card := by
      by_contra! hn
      have h0 : d ≤ 2*(U.erase x).card+1 := by omega
      have h1 := inside_bound (Subset.refl G.edgeFinset) (U.erase x)
      unfold Sparse at hs'
      nlinarith only [hn,h0,hd,hs',h1,Nat.mul_le_mul_left (d+1) h0,
        Nat.mul_le_mul_left (U.erase x).card (show 2*(U.erase x).card ≤ d by omega)]
    obtain ⟨W,hw,h1,h2,h3⟩ := ih _ (erase_ssubset hx) hu' hs'
    exact ⟨W,hw.trans (erase_subset _ _),h1,h2,h3⟩

end RD.Ze

end

/- ZeDivide -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

theorem cone_raw (hT : T ⊆ G.edgeFinset) (hc : ∀ e ∈ T, see G s(x,y) e)
    (hw : support T ⊆ W) :
    let m := (ball G x ∩ W).card + (ball G y ∩ W).card
    let k := ((ball G x ∩ W) ∩ (ball G y ∩ W)).card
    2*T.card + 3*k^2 + k ≤ 2*k*m := by
  let X := ball G x ∩ W
  let Y := ball G y ∩ W
  let K := X ∩ Y
  let A := X ∪ Y
  let B := A \ K
  have ha : support T ⊆ A := by
    intro z hz
    rcases mem_union.mp (on_seen hc hz) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hw hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,hw hz⟩)
  have hk : K ⊆ A := inter_subset_left.trans subset_union_left
  have hn : ∀ z ∈ B, (nei T z).card ≤ K.card := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have h0 : z ∈ W := (mem_union.mp hz).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)
    have h1 : z ∉ ball G x ∩ ball G y := by
      intro hh
      exact hz' (mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hh).1,h0⟩,
        mem_inter.mpr ⟨(mem_inter.mp hh).2,h0⟩⟩)
    apply card_le_card
    intro j hj
    have hv := hw (nei_supp _ _ hj)
    have h := mem_inter.mp (moves hc h1 hj)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨h.1,hv⟩,mem_inter.mpr ⟨h.2,hv⟩⟩
  have hp := max_sum B _ hn
  rw [incid hT] at hp
  have hc' := split (U := K) (in_supp ha)
  change T.card ≤ _ + (touch T B).card at hc'
  have hs := inside_bound hT K
  have h1 : B.card + K.card = A.card := card_sdiff_add_card_eq_card hk
  have h2 : A.card + K.card = X.card + Y.card := card_union_add_card_inter _ _
  have h3 : B.card + 2*K.card = X.card + Y.card := by omega
  change 2*T.card + 3*K.card^2 + K.card ≤ 2*K.card*(X.card+Y.card)
  nlinarith only [hs,hp,hc',Nat.zero_le (inside T B).card,congrArg (K.card*·) h3]

theorem cone_bound (hT : T ⊆ G.edgeFinset) (hc : ∀ e ∈ T, see G s(x,y) e)
    (hw : support T ⊆ W) :
    let m := (ball G x ∩ W).card + (ball G y ∩ W).card
    24*T.card + 4*m ≤ 4*m^2+1 := by
  have h := cone_raw hT hc hw
  nlinarith only [h, sq_nonneg ((2*(((ball G x ∩ W).card:ℤ)+(ball G y ∩ W).card)-1) -
    6*((ball G x ∩ W) ∩ (ball G y ∩ W)).card)]

theorem degree_cut (hd : G.maxDegree ≤ d) (U : Finset V) :
    let A := touch G.edgeFinset U \ inside G.edgeFinset U
    A.card + 2 * (inside G.edgeFinset U).card ≤ d * U.card := by
  have h := maxinc hd (Subset.refl G.edgeFinset) U
  rw [mul_comm] at h
  have h1 := card_sdiff_add_card_eq_card (inside_touch (S := G.edgeFinset) (U := U))
  dsimp
  omega

theorem divide (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hs : Sparse G d U) (hxy : s(x,y) ∈ S) :
    let a := (ball G x ∩ U).card
    let b := (ball G y ∩ U).card
    4*(a+b) < 3*(d+1) ∨ 5*(d+1) < 4*(a+b) := by
  let T := S.filter (see G s(x,y))
  let Z := touch G.edgeFinset U \ inside G.edgeFinset U
  have ht : T ⊆ G.edgeFinset := (filter_subset _ _).trans hS
  have hsee : ∀ e ∈ T, see G s(x,y) e := fun _ h => (mem_filter.mp h).2
  have hf : T.card ≤ (inside T U).card + (inside T Uᶜ).card + Z.card := by
    have he : T ⊆ (inside T U ∪ inside T Uᶜ) ∪ Z := by
      intro e
      induction e using Sym2.ind with
      | _ i j =>
        intro h
        have h' := ht h
        by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [Z,h,h',hi,hj]
    exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  let a := (ball G x ∩ U).card
  let b := (ball G y ∩ U).card
  let m := a+b
  let n := (ball G x ∩ Uᶜ).card + (ball G y ∩ Uᶜ).card
  have h1 : 24*(inside T U).card + 4*m ≤ 4*m^2+1 :=
    cone_bound (in_sub.trans ht) (fun e h => hsee e (in_sub h)) (supp_in _ _)
  have h2 : 24*(inside T Uᶜ).card + 4*n ≤ 4*n^2+1 :=
    cone_bound (in_sub.trans ht) (fun e h => hsee e (in_sub h)) (supp_in _ _)
  have hm : m+n ≤ 2*(d+1) := by
    have aux (x : V) : (ball G x ∩ U).card + (ball G x ∩ Uᶜ).card ≤ d+1 := by
      rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
      exact ball_card hd x
    unfold m n a b
    have h := aux x
    have h' := aux y
    omega
  change 4*m < 3*(d+1) ∨ 5*(d+1) < 4*m
  by_contra! hh
  obtain ⟨ha,hb⟩ := hh
  have h0 : 1 ≤ 2*(d+1)-m := by omega
  have h3 : 24*(inside T Uᶜ).card + 4*(2*(d+1)-m) ≤ 4*(2*(d+1)-m)^2+1 := by
    have hh : n ≤ 2*(d+1)-m := by omega
    nlinarith only [hh,h0,h2,Nat.zero_le n]
  have h4 : 125*Z.card ≤ 18*d*(d+1) := by
    have h := degree_cut hd U
    unfold Sparse at hs
    change Z.card + _ ≤ _ at h
    nlinarith only [h,hs]
  have h5 : cap d+1 ≤ T.card := hit_lo hS hc hxy
  have he : m+(2*(d+1)-m) = 2*(d+1) := by omega
  have h6 : 48*T.card ≤ 17*(d+1)^2+4 + 48*Z.card - 16*(d+1) := by
    have hq : 48*T.card + 16*(d+1) ≤ 17*(d+1)^2+4+48*Z.card := by
      nlinarith only [h1,h3,ha,hb,hf,he,congrArg (fun x => (x:ℕ)^2) he,
        congrArg (m * ·) he, congrArg ((2*(d+1)-m)*·) he]
    omega
  have hg : 16*(d+1) ≤ 17*(d+1)^2+4+48*Z.card := by nlinarith
  nlinarith only [h4,h5,h6,twice_cap d,Nat.sub_add_cancel hg,
    sq_nonneg ((d:ℤ)-6),Nat.zero_le d]

end RD.Ze

end

/- ZeMixed -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

theorem star_bound (hT : T ⊆ G.edgeFinset)
    (ha : support T ⊆ W) (hk : U ⊆ W)
    (hm : ∀ i j, s(i,j) ∈ T → i ∈ U ∨ j ∈ U) :
    T.card + U.card^2 ≤ (inside T U).card + U.card*W.card := by
  have hn : ∀ x ∈ W \ U, (nei T x).card ≤ U.card := by
    intro x hx
    exact card_le_card fun y hy => (hm x y (mem_nei.mp hy)).resolve_left (mem_sdiff.mp hx).2
  have hp := max_sum _ _ hn
  rw [incid hT] at hp
  have h := split (U := U) (in_supp ha)
  have h' := card_sdiff_add_card_eq_card hk
  nlinarith only [hp,h,Nat.zero_le (inside T (W \ U)).card,congrArg (U.card * ·) h']

theorem star_split (ht : T ⊆ S) (U : Finset V) :
    T.card ≤ (inside T U).card + (inside T Uᶜ).card +
      (touch S U \ inside S U).card := by
  have he : T ⊆ (inside T U ∪ inside T Uᶜ) ∪ (touch S U \ inside S U) := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro h
      have h' := ht h
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [h,h',hi,hj]
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

theorem half_bound (hT : T ⊆ G.edgeFinset) (hc : ∀ e ∈ T, see G s(x,y) e)
    (U : Finset V) :
    let R := (ball G x ∩ ball G y) ∩ U
    let m := (ball G x ∩ U).card + (ball G y ∩ U).card
    (inside T U).card + 2 * R.card^2 ≤ (inside T R).card + R.card*m := by
  let R := (ball G x ∩ ball G y) ∩ U
  let X := ball G x ∩ U
  let Y := ball G y ∩ U
  have hk : R = X ∩ Y := by
    ext a
    simp only [R, X, Y, mem_inter]
    tauto
  have h1 : R ⊆ X ∪ Y := hk ▸ inter_subset_left.trans subset_union_left
  have h2 : support (inside T U) ⊆ X ∪ Y := by
    intro z hz
    have hu := supp_in _ _ hz
    rcases mem_union.mp (on_seen hc (supp_sub in_sub hz)) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hu⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,hu⟩)
  have h3 : ∀ i j, s(i,j) ∈ inside T U → i ∈ R ∨ j ∈ R := by
    intro i j h
    obtain ⟨he,hi,hj⟩ := mem_in.mp h
    exact (seen (hc _ he)).2.imp (fun h => mem_inter.mpr ⟨h,hi⟩)
      (fun h => mem_inter.mpr ⟨h,hj⟩)
  have h4 := star_bound (in_sub.trans hT) h2 h1 h3
  have h5 : (X ∪ Y).card + R.card = X.card + Y.card := hk ▸ card_union_add_card_inter X Y
  have h6 : (inside (inside T U) R).card ≤ (inside T R).card :=
    card_le_card (in_mono in_sub (Subset.refl _))
  change (inside T U).card + 2 * R.card^2 ≤ (inside T R).card + R.card*(X.card+Y.card)
  nlinarith only [h4,h6,congrArg (R.card * ·) h5]

theorem rest_bound (hd : G.maxDegree ≤ d) (hT : T ⊆ G.edgeFinset)
    (hc : ∀ e ∈ T, see G s(x,y) e) (U : Finset V) :
    let K := ball G x ∩ ball G y
    let R := K ∩ U
    let L := K ∩ Uᶜ
    T.card + (inside T R).card + 2 * L.card * K.card ≤
      d*R.card + (inside T L).card + 2*(d+1)*L.card := by
  let K := ball G x ∩ ball G y
  let R := K ∩ U
  let L := K ∩ Uᶜ
  let A := ball G x ∪ ball G y
  let E := T \ touch T R
  have hE : E ⊆ T := sdiff_subset
  have hR : R ⊆ A := inter_subset_left.trans (inter_subset_left.trans subset_union_left)
  have h1 : L ⊆ A \ R := by
    intro z hz
    obtain ⟨hk,hu⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mp hk).1,
      fun h => mem_compl.mp hu (mem_inter.mp h).2⟩
  have h2 : support E ⊆ A \ R := by
    intro z hz
    refine mem_sdiff.mpr ⟨on_seen hc (supp_sub hE hz),?_⟩
    obtain ⟨w,h⟩ := mem_support.mp hz
    exact fun h' => (mem_sdiff.mp h).2 (mem_touch.mpr ⟨hE h,.inl h'⟩)
  have h3 : ∀ i j, s(i,j) ∈ E → i ∈ L ∨ j ∈ L := by
    intro i j h
    have h0 : ∀ a, a ∈ K → a ∉ R → a ∈ L :=
      fun a ha hb => mem_inter.mpr ⟨ha, mem_compl.mpr (fun hx => hb (mem_inter.mpr ⟨ha,hx⟩))⟩
    exact (seen (hc _ (hE h))).2.imp
      (fun hi => h0 i hi (mem_sdiff.mp (h2 (source h))).2)
      (fun hj => h0 j hj (mem_sdiff.mp (h2 (target h))).2)
  have h4 := star_bound (hE.trans hT) h2 h1 h3
  have h5 : (inside E L).card ≤ (inside T L).card := card_le_card (in_mono hE (Subset.refl _))
  have h6 := maxinc hd hT R
  have h7 : E.card + (touch T R).card = T.card := card_sdiff_add_card_eq_card touch_sub
  have h8 : R.card + L.card = K.card := by
    simp only [R,L,← sdiff_eq_inter_compl,card_inter_add_card_sdiff]
  have h9 : (A \ R).card + 2*R.card + L.card ≤ 2*(d+1) := by
    have hU : A.card + K.card = (ball G x).card + (ball G y).card :=
      card_union_add_card_inter _ _
    have hp := card_sdiff_add_card_eq_card hR
    have hx := ball_card hd x
    have hy := ball_card hd y
    omega
  change T.card + (inside T R).card + 2 * L.card * K.card ≤
    d*R.card + (inside T L).card + 2*(d+1)*L.card
  nlinarith only [h4,h5,h6,h7,congrArg (L.card*·) h8,Nat.mul_le_mul_left L.card h9]

end RD.Ze

end

/- ZePoly -/

section

namespace RD.Ze

theorem pin_gap {d D h r t m n e f a b z : ℕ}
    (hD : D = d+1) (hl : cap d + 1 ≤ h)
    (h1 : a + 2*r^2 ≤ e+r*m) (h2 : b+2*t^2 ≤ f+t*n)
    (h3 : h ≤ a+b+z) (h4 : h+e+2*t*(r+t) ≤ d*r+f+2*(d+1)*t)
    (h5 : 2*e+r ≤ r^2) (h6 : 2*f+t ≤ t^2) (h7 : 320*z ≤ 43*d*D)
    (h8 : 2*(m+t) ≤ 3*D) (h9 : m+n ≤ 2*D) (h10 : t ≤ r) : False := by
  have h11 : r*m + t*n + r*t ≤ (3*D*r + D*t + 2*t^2)/2 := by
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.2
    nlinarith only [h8,h10,Nat.mul_le_mul_left t h9]
  have h12 : 10*h + 13*r^2 + 12*r*t + 7*t^2 + 5*(r+t) ≤ 14*D*r + 8*D*t + 8*z := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp h11
    nlinarith only [h1,h2,h3,h4,h5,h6,h,congrArg (r*·) hD,congrArg (t*·) hD]
  have h13 : 110*h + 35*D ≤ 43*D^2 + 10 + 88*z := by
    nlinarith only [h12,
      sq_nonneg (26*(r:ℤ)+12*t-14*D+5),sq_nonneg (22*(t:ℤ)-4*D+7)]
  subst D
  nlinarith only [h13,h7,hl,twice_cap d,sq_nonneg (2*(d:ℤ)-45),Nat.zero_le d]

end RD.Ze

end

/- ZeSep -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

theorem cross_budget (hd : G.maxDegree ≤ d) (hs : Sparse G d U) :
    320*(touch G.edgeFinset U \ inside G.edgeFinset U).card ≤ 43*d*(d+1) := by
  have h := degree_cut hd U
  dsimp only at h
  unfold Sparse at hs
  nlinarith only [h,hs]

theorem inter_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ d) (x : V) (U : Finset V) :
    (ball G x ∩ U).card + (ball G x ∩ Uᶜ).card ≤ d+1 := by
  rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
  exact ball_card hd x

theorem cap_side (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hxy : s(x,y) ∈ S)
    (hz : 320*(touch G.edgeFinset U \ inside G.edgeFinset U).card ≤ 43*d*(d+1)) :
    let m := (ball G x ∩ U).card + (ball G y ∩ U).card
    let t := ((ball G x ∩ ball G y) ∩ Uᶜ).card
    2*(m+t) ≤ 3*(d+1) → 4*t ≤ d+1 → False := by
  intro m t hm ht
  let T := S.filter (see G s(x,y))
  let K := ball G x ∩ ball G y
  let R := K ∩ U
  let L := K ∩ Uᶜ
  have hT : T ⊆ G.edgeFinset := (filter_subset _ _).trans hS
  have hsee : ∀ e ∈ T, see G s(x,y) e := fun _ h => (mem_filter.mp h).2
  have hr := rest_bound hd hT hsee U
  have h0 : R.card + t = K.card := by
    simp only [R,t,K,← sdiff_eq_inter_compl,card_inter_add_card_sdiff]
  change T.card + (inside T R).card + 2*t*K.card ≤ d*R.card+(inside T L).card+2*(d+1)*t at hr
  rw [← h0] at hr
  refine pin_gap rfl (hit_lo hS hc hxy) (half_bound hT hsee U) (half_bound hT hsee Uᶜ)
    (star_split hT U) hr (inside_bound hT R) (inside_bound hT L) hz hm ?_ ?_
  · have hx := inter_compl G hd x U
    have hy := inter_compl G hd y U
    omega
  · have hu : d+2 < 2*K.card := (local_props hd hS hc hxy).2.2.1
    change t ≤ R.card
    omega

theorem cross_compl (S : Finset (Sym2 V)) (U : Finset V) :
    touch S Uᶜ \ inside S Uᶜ = touch S U \ inside S U := by
  ext e
  induction e using Sym2.ind with
  | _ i j => simp only [mem_sdiff,mem_touch,mem_in,mem_compl]; tauto

theorem split_proof (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hs : Sparse G d U) (hxy : s(x,y) ∈ S) :
    let a := (ball G x ∩ U).card
    let b := (ball G y ∩ U).card
    (d+1 < 2*a ∧ d+1 < 2*b ∧ 5*(d+1) < 4*(a+b)) ∨
    (2*a < d+1 ∧ 2*b < d+1 ∧ 4*(a+b)<3*(d+1)) := by
  intro a b
  let K := ball G x ∩ ball G y
  have ha := inter_compl G hd x U
  have hb := inter_compl G hd y U
  change a + _ ≤ _ at ha
  change b + _ ≤ _ at hb
  have hz := cross_budget hd hs
  rcases divide hd hS hc hs hxy with h | h
  · right
    change 4*(a+b)<3*(d+1) at h
    have ht : (K ∩ U).card ≤ a := card_le_card
      (inter_subset_inter inter_subset_left (Subset.refl U))
    have hu : (K ∩ U).card ≤ b := card_le_card
      (inter_subset_inter inter_subset_right (Subset.refl U))
    have hz' := hz
    rw [← cross_compl] at hz'
    have hn := cap_side hd hS hc hxy hz'
    simp only [compl_compl] at hn
    change 2*((ball G x ∩ Uᶜ).card + (ball G y ∩ Uᶜ).card + (K ∩ U).card) ≤ _ →
      4*(K ∩ U).card ≤ d+1 → False at hn
    by_contra! bad
    apply hn <;> omega
  · left
    change 5*(d+1)<4*(a+b) at h
    have ht : (K ∩ Uᶜ).card ≤ (ball G x ∩ Uᶜ).card := card_le_card
      (inter_subset_inter inter_subset_left (Subset.refl _))
    have hu : (K ∩ Uᶜ).card ≤ (ball G y ∩ Uᶜ).card := card_le_card
      (inter_subset_inter inter_subset_right (Subset.refl _))
    have hn := cap_side hd hS hc hxy hz
    change 2*(a+b+(K ∩ Uᶜ).card) ≤ _ → 4*(K ∩ Uᶜ).card ≤ d+1 → False at hn
    by_contra! bad
    apply hn <;> omega

end RD.Ze

end

/- ZeRegion -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

noncomputable def region (G : SimpleGraph V) (d : ℕ) (U : Finset V) : Finset V :=
  univ.filter (Large G d U)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_region : x ∈ region G d U ↔ d+1 < 2*(ball G x ∩ U).card := by
  simp [region,Large]

omit [DecidableRel G.Adj] in
theorem in_region (hs : ∀ x ∈ U, Large G d U x) : U ⊆ region G d U :=
  fun _ hx => mem_region.mpr (hs _ hx)

theorem region_count (hd : G.maxDegree ≤ d) (hs : Sparse G d U)
    (hu : 5*U.card ≤ 6*(d+1)) (hi : ∀ x ∈ U, Large G d U x) :
    Sparse G d (region G d U) ∧ 2*(region G d U).card ≤ 3*(d+1) := by
  let H := region G d U
  let E := G.edgeFinset
  let A := inside E H
  let B := H \ U
  let Z := touch E U \ inside E U
  let T := Z ∩ A
  have hh : U ⊆ H := in_region hi
  have hp : T ⊆ E := inter_subset_right.trans in_sub
  have hB (x : V) (hx : x ∈ B) : d+1 ≤ 2*(nei T x).card := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hf : ball G x ∩ U ⊆ nei T x := by
      intro y hy
      obtain ⟨hy,hu⟩ := mem_inter.mp hy
      have he : s(x,y) ∈ E := mem_edge.mpr ((mem_ball.mp hy).resolve_left (fun h => hn (h ▸ hu)))
      exact mem_nei.mpr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_touch.mpr ⟨he,.inr hu⟩,
        fun h => hn (mem_in.mp h).2.1⟩,mem_in.mpr ⟨he,hx,hh hu⟩⟩)
    have := card_le_card hf
    have ht := mem_region.mp hx
    omega
  have h0 : inside T B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      obtain ⟨he,hx,hy⟩ := mem_in.mp h
      exact (mem_touch.mp (mem_sdiff.mp (mem_inter.mp he).1).1).2.elim
        (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have h1 : B.card*(d+1) ≤ 2*T.card := by
    have ha := sum_le_sum hB
    rw [sum_const,smul_eq_mul,← Finset.mul_sum,incid hp,h0,card_empty] at ha
    have hb := card_le_card (touch_sub (S := T) (U := B))
    omega
  have h2 : T.card ≤ Z.card := card_le_card inter_subset_left
  have h3 : T.card + (inside E U).card ≤ A.card := by
    have hdis : Disjoint T (inside E U) := disjoint_left.mpr
      (fun _ ht => (mem_sdiff.mp (mem_inter.mp ht).1).2)
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset inter_subset_right (in_mono (Subset.refl _) hh))
  have h4 : B.card + U.card = H.card := card_sdiff_add_card_eq_card hh
  have h5 : 320*Z.card ≤ 43*d*(d+1) := cross_budget hd hs
  constructor
  · change 320*d*H.card ≤ 320*(2*A.card)+43*d*(d+1)
    change 320*d*U.card ≤ 320*(2*(inside E U).card)+43*d*(d+1) at hs
    nlinarith only [h1,h3,hs,Nat.zero_le B.card,congrArg (d*·) h4]
  · have h6 : 10*B.card ≤ 3*(d+1) := by
      by_contra! hn
      nlinarith only [h1,h2,h5,Nat.mul_le_mul_right (d+1) hn.le,Nat.zero_le d]
    change 2*H.card ≤ _
    omega

end RD.Ze

end

/- ZeFee -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

noncomputable def outside (G : SimpleGraph V) (U : Finset V) (x : V) := (ball G x \ U).card

theorem deg_out (hd : G.maxDegree ≤ d) (hx : x ∈ U) :
    (nei (inside G.edgeFinset U) x).card + outside G U x ≤ d := by
  have he : nei (inside G.edgeFinset U) x ∪ (ball G x \ U) ⊆ nei G.edgeFinset x := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact nei_mono in_sub _ h
    · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      exact mem_nei.mpr (mem_edge.mpr ((mem_ball.mp ha).resolve_left (fun he => hb (he ▸ hx))))
  have hh : Disjoint (nei (inside G.edgeFinset U) x) (ball G x \ U) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_in.mp (mem_nei.mp h)).2.2
  unfold outside
  rw [← card_union_of_disjoint hh]
  exact (card_le_card he).trans (nei_card hd (Subset.refl G.edgeFinset) x)

theorem sum_out (hd : G.maxDegree ≤ d) (hs : Sparse G d U) :
    320*(∑ x ∈ U, outside G U x) ≤ 43*d*(d+1) := by
  have h := max_sum U (fun x => (nei (inside G.edgeFinset U) x).card + outside G U x)
    (fun _ hx => deg_out hd hx)
  rw [sum_add_distrib,total in_sub (supp_in _ _),mul_comm U.card d] at h
  unfold Sparse at hs
  nlinarith only [h,hs]

omit [DecidableRel G.Adj] in
theorem ext_bound (he : ∀ e ∈ S, ∀ z ∈ e, z ∉ U) (x y : V) :
    hits (see G) S s(x,y) ≤ outside G U x * outside G U y := by
  unfold outside hits
  rw [← card_product]
  refine card_le_card_of_surjOn (fun p : V × V => s(p.1,p.2)) ?_
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro h
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    have hi := he _ hs i (by simp)
    have hj := he _ hs j (by simp)
    have h' : (i ∈ ball G x ∧ j ∈ ball G y) ∨ (j ∈ ball G x ∧ i ∈ ball G y) := by
      rw [see_mk,four] at ha
      simp only [mem_ball]
      tauto
    rcases h' with h | h
    · exact ⟨(i,j),mem_product.mpr
        ⟨mem_sdiff.mpr ⟨h.1,hi⟩,mem_sdiff.mpr ⟨h.2,hj⟩⟩, rfl⟩
    · exact ⟨(j,i),mem_product.mpr
        ⟨mem_sdiff.mpr ⟨h.1,hj⟩,mem_sdiff.mpr ⟨h.2,hi⟩⟩, Sym2.eq_swap⟩

theorem fee_bound (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hs : Sparse G d U) (he : ∀ e ∈ S \ inside S U, ∀ z ∈ e, z ∉ U) :
    500 * fee (see G) S (inside S U) ≤ 21 * cap d ^ 2 := by
  let T := inside S U
  let p := outside G U
  let F := hits (see G) (S \ T)
  have ha : ∀ x y, s(x,y) ∈ T → x ∈ U ∧ y ∈ U :=
    fun _ _ h => (mem_in.mp h).2
  have h1 := edge_sum (f := fun x y => F s(x,y)) (g := fun e => 2*F e)
    (in_sub.trans hS) ha (by intro x y h; rw [Sym2.eq_swap (a := y),two_mul])
  have h2 : (∑ x ∈ U, ∑ y ∈ nei T x, F s(x,y)) ≤ (∑ x ∈ U, p x)^2 := by
    rw [sq,sum_mul_sum]
    refine sum_le_sum fun x hx => ?_
    have ht : nei T x ⊆ U := fun y hy => (ha x y (mem_nei.mp hy)).2
    exact (sum_le_sum (fun y _ => ext_bound he x y) (s := nei T x)).trans
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _))
  rw [h1,← Finset.mul_sum] at h2
  have h2' : 2 * fee (see G) S (inside S U) ≤ (∑ x ∈ U, p x)^2 := by
    unfold fee
    convert h2 using 1
    unfold F T
    congr 6
    funext e
    congr 1
    ext x
    simp
  have h3 : 320*(∑ x ∈ U, p x) ≤ 43*d*(d+1) := sum_out hd hs
  rw [mul_assoc,← twice_cap] at h3
  nlinarith only [h2',Nat.pow_le_pow_left h3 2,Nat.zero_le (cap d^2)]

theorem ext_region (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hs : Sparse G d U) :
    ∀ e ∈ S \ inside S (region G d U), ∀ z ∈ e, z ∉ region G d U := by
  intro e he z hz
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hz
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  intro hh
  rcases split_proof hd hS hc hs he with h | h
  · exact hn (mem_in.mpr ⟨he,hh,mem_region.mpr h.2.1⟩)
  · exact (Nat.lt_asymm (mem_region.mp hh) h.1)

theorem ext_cost (hd : G.maxDegree ≤ d) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap d) S) (hs : Sparse G d U)
    (hi : ∀ x ∈ U, Large G d U x) :
    let H := region G d U
    ∀ e ∈ inside S H, 8 * hits (see G) (S \ inside S H) e ≤ 3*cap d := by
  intro H e
  induction e using Sym2.ind with
  | _ i j =>
    intro he
    obtain ⟨he,hi',hj'⟩ := mem_in.mp he
    have hp (x : V) : outside G H x + (ball G x ∩ U).card ≤ d+1 := by
      have hh : ball G x \ H ⊆ ball G x ∩ Uᶜ := by
        intro z hz
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
        exact mem_inter.mpr ⟨ha,mem_compl.mpr fun hx => hb (in_region hi hx)⟩
      exact (Nat.add_le_add_right (card_le_card hh) _).trans
        (by rw [add_comm]; exact inter_compl G hd x U)
    have hhl : 4*(outside G H i + outside G H j) < 3*(d+1) := by
      have hh := mem_region.mp hi'
      have h' := hp i
      have h'' := hp j
      rcases split_proof hd hS hc hs he with h | h <;> omega
    have hh : hits (see G) (S \ inside S H) s(i,j) ≤ outside G H i * outside G H j :=
      ext_bound (ext_region hd hS hc hs) _ _
    have h4 := large_deg hd hS hc
    nlinarith only [hh,twice_cap d,h4,Nat.pow_le_pow_left hhl.le 2,
      sq_nonneg ((outside G H i:ℤ)-outside G H j)]

end RD.Ze

end

/- ZeDef -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

noncomputable def miss (d : ℕ) (T : Finset (Sym2 V)) (x : V) := d - (nei T x).card

theorem miss_deg (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset) (x : V) :
    miss d T x + (nei T x).card = d := Nat.sub_add_cancel (nei_card hd ht x)

theorem miss_sum (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset) (U : Finset V) :
    (∑ x ∈ U, miss d T x) + (touch T U).card + (inside T U).card = U.card*d := by
  rw [add_assoc,← incid ht,← sum_add_distrib]
  simp [miss_deg hd ht]

theorem miss_total (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset) :
    (∑ x ∈ support T, miss d T x) + 2*T.card = (support T).card*d := by
  rw [← total ht (Subset.refl _),← sum_add_distrib]
  simp [miss_deg hd ht]

omit [DecidableRel G.Adj] in
theorem missing_size (x : V) (hu : (ball G x).card ≤ d+1) (U : Finset V) :
    U.card + outside G U x ≤ d+1 + (U \ ball G x).card := by
  have h1 := card_inter_add_card_sdiff U (ball G x)
  have h2 := card_inter_add_card_sdiff (ball G x) U
  rw [inter_comm] at h2
  unfold outside
  omega

omit [DecidableRel G.Adj] in
theorem misses_size (hc : ∀ e ∈ T, see G s(x,y) e)
    (hx : (ball G x).card ≤ d+1) (hy : (ball G y).card ≤ d+1) :
    let U := support T
    let Y := U \ (ball G x ∩ ball G y)
    2*U.card + (outside G U x + outside G U y) ≤ Y.card+2*(d+1) := by
  intro U Y
  have h1 := missing_size x hx U
  have h2 := missing_size y hy U
  have h3 : Y = (U \ ball G x) ∪ (U \ ball G y) := by
    ext z
    simp only [Y,mem_union,mem_inter,mem_sdiff]
    tauto
  have h4 : Disjoint (U \ ball G x) (U \ ball G y) := by
    refine disjoint_left.mpr fun z h h' => ?_
    have hm := mem_union.mp (on_seen hc (mem_sdiff.mp h).1)
    exact hm.elim (mem_sdiff.mp h).2 (mem_sdiff.mp h').2
  rw [h3,card_union_of_disjoint h4]
  omega

theorem misses_point (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset) (he : s(x,y) ∈ T)
    (hc : ∀ e ∈ T, see G s(x,y) e)
    {z : V} (hz : z ∈ support T \ (ball G x ∩ ball G y)) :
    let U := support T
    U.card + (outside G U x + outside G U y) ≤ miss d T z + d+1 := by
  let U := support T
  let Y := U \ (ball G x ∩ ball G y)
  have h1 : Disjoint Y (nei T z) := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (moves hc (mem_sdiff.mp hz).2 h')
  have h2 : ∃ v ∈ U, v ∉ Y ∪ nei T z := by
    have hxy := adj ht he
    have h3 : x ∉ Y := fun hx => (mem_sdiff.mp hx).2 (mem_inter.mpr
      ⟨ball_self,mem_ball.mpr (.inr hxy.symm)⟩)
    have h4 : y ∉ Y := fun hy => (mem_sdiff.mp hy).2 (mem_inter.mpr
      ⟨mem_ball.mpr (.inr hxy),ball_self⟩)
    by_cases h : x ∈ nei T z
    · refine ⟨y,target he,fun h' => ?_⟩
      have ha := (mem_union.mp h').resolve_left h4
      exact (mem_sdiff.mp hz).2 (mem_inter.mpr
        ⟨mem_ball.mpr (.inr (adj ht (mem_nei.mp h)).symm),
          mem_ball.mpr (.inr (adj ht (mem_nei.mp ha)).symm)⟩)
    · exact ⟨x,source he,fun h' => h ((mem_union.mp h').resolve_left h3)⟩
  obtain ⟨v,hv,hv'⟩ := h2
  have h3 : Y.card + (nei T z).card + 1 ≤ U.card := by
    rw [← card_union_of_disjoint h1,← card_insert_of_notMem hv']
    exact card_le_card (insert_subset hv (union_subset sdiff_subset (nei_supp T z)))
  have h4 : 2*U.card + (outside G U x + outside G U y) ≤ Y.card+2*(d+1) :=
    misses_size hc (ball_card hd x) (ball_card hd y)
  have := miss_deg hd ht z
  change U.card + (outside G U x + outside G U y) ≤ _
  omega

theorem outside_miss (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset) (x : V)
    (h : x ∈ support T) : outside G (support T) x ≤ miss d T x := by
  have ht' := deg_out hd h
  have hu : nei T x ⊆ nei (inside G.edgeFinset (support T)) x :=
    nei_mono ((in_supp (Subset.refl _)).trans (in_mono ht (Subset.refl _))) _
  have := card_le_card hu
  unfold miss
  omega

end RD.Ze

end

/- ZeClique -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

variable {X : Finset (Sym2 V)} {r : ℕ}

theorem nonnear (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset)
    (hx : X ⊆ T) (hall : ∀ e ∈ X, ∀ f ∈ T, see G e f)
    (hr : (support T).card = d+1+r) {z : V}
    (hz : z ∈ support T) (hp : miss d T z < r) :
    support T \ ball G z ⊆ support T \ support X := by
  intro a ha
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, fun h => ?_⟩
  obtain ⟨b,hb⟩ := mem_support.mp h
  have hn : z ∈ support T \ (ball G a ∩ ball G b) :=
    mem_sdiff.mpr ⟨hz,fun hh => (mem_sdiff.mp ha).2 (sym (mem_inter.mp hh).1)⟩
  have h0 := misses_point hd ht (hx hb) (hall _ hb) hn
  dsimp only at h0
  omega

theorem clique_ge (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset)
    (hP : ∀ z ∈ U, ∀ a ∈ U, a ∈ ball G z) :
    U.card^2 ≤ U.card + (∑ z ∈ U, miss d T z) + 2*(inside T U).card := by
  have hj (z : V) (hz : z ∈ U) : U.card ≤ 1 + miss d T z + (nei (inside T U) z).card := by
    have hx : nei T z ∪ U ⊆ ball G z := by
      intro a ha
      rcases mem_union.mp ha with h | h
      · exact mem_ball.mpr (.inr (adj ht (mem_nei.mp h)))
      · exact hP _ hz _ h
    have hy : nei T z ∩ U ⊆ nei (inside T U) z := by
      intro a ha
      obtain ⟨h,hu⟩ := mem_inter.mp ha
      exact mem_nei.mpr (mem_in.mpr ⟨mem_nei.mp h,hz,hu⟩)
    have h1 := (card_le_card hx).trans (ball_card hd z)
    have h2 := card_le_card hy
    have h3 := card_union_add_card_inter (nei T z) U
    have h4 := miss_deg hd ht z
    omega
  have h := sum_le_sum hj
  rw [sum_add_distrib,sum_add_distrib,total (in_sub.trans ht) (supp_in _ _)] at h
  simpa [sq] using h

theorem add_def (h : U ⊆ support T) (hs : W ⊆ support T) (hu : Disjoint U W)
    (hr : ∀ z ∈ support T \ (U ∪ W), r ≤ miss d T z) :
    (∑ z ∈ U, miss d T z) + (∑ z ∈ W, miss d T z) + r*(support T).card ≤
      (∑ z ∈ support T, miss d T z) + r*(U.card + W.card) := by
  have hs' := union_subset h hs
  have h0 := sum_le_sum hr
  rw [sum_const,smul_eq_mul] at h0
  have h1 := sum_sdiff hs' (f := miss d T)
  have h2 := card_sdiff_add_card_eq_card hs'
  rw [card_union_of_disjoint hu] at h2
  rw [sum_union hu] at h1
  nlinarith only [h0,h1,congrArg (r*·) h2]

omit [Fintype V] in
theorem avoid_sub {A : Finset (Sym2 V)} {B : Finset V} (h : A ⊆ T)
    (hb : ∀ z ∈ B, ∀ w, s(z,w) ∉ X) : touch A B ⊆ T \ X := by
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro he
    obtain ⟨he,hi⟩ := mem_touch.mp he
    refine mem_sdiff.mpr ⟨h he, ?_⟩
    rcases hi with hi | hi
    · exact hb _ hi _
    · rw [Sym2.eq_swap]
      exact hb _ hi _

theorem bound_nonX (hd : G.maxDegree ≤ d) (ht : T ⊆ G.edgeFinset)
    (hx : X ⊆ T) (hall : ∀ e ∈ X, ∀ f ∈ T, see G e f)
    (hr : (support T).card = d+1+r) (hd' : 2*r < d)
    (hp : ∃ z ∈ support T, miss d T z < r) :
    d*r + 2*T.card ≤ (T \ X).card + 2*r^2 + d*(d+1) := by
  let B := support T \ support X
  have hB : ∀ z ∈ B, ∀ w, s(z,w) ∉ X :=
    fun _ hz _ h => (mem_sdiff.mp hz).2 (source h)
  have hE := miss_total hd ht
  rw [hr] at hE
  by_cases hb : 2*r ≤ B.card
  · obtain ⟨U,hu,hs⟩ := exists_subset_card_eq hb
    have h1 := miss_sum hd ht U
    have h2 := inside_bound ht U
    rw [hs] at h1 h2
    have h3 := sum_le_sum_of_subset_of_nonneg (hu.trans sdiff_subset)
      (f := miss d T) (fun _ _ _ => Nat.zero_le _)
    have h4 := card_le_card (avoid_sub (Subset.refl T) (B := U) (fun z hz => hB z (hu hz)))
    nlinarith only [hE,h1,h2,h3,h4,Nat.zero_le r]
  let P := (support T \ B).filter (fun z => miss d T z < r)
  have hP (z : V) (hz : z ∈ P) : z ∈ support T ∧ z ∉ B ∧ miss d T z < r := by
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,h'⟩
  have hge (z : V) : r ≤ (support T \ ball G z).card := by
    have := missing_size z (ball_card hd z) (support T)
    omega
  have hlo : r ≤ B.card := by
    obtain ⟨z,hz,h⟩ := hp
    exact (hge z).trans (card_le_card (nonnear hd ht hx hall hr hz h))
  have hy : ∀ z ∈ P, support T \ ball G z ⊆ B := by
    intro z hz
    obtain ⟨h,_,h'⟩ := hP z hz
    exact nonnear hd ht hx hall hr h h'
  have hp' : ∀ z ∈ P, ∀ a ∈ P, a ∈ ball G z := by
    intro z hz a ha
    by_contra hn
    exact (hP a ha).2.1 (hy z hz (mem_sdiff.mpr ⟨(hP a ha).1,hn⟩))
  have hs : inside T P ⊆ T \ X := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro h
      obtain ⟨h,hi,hj⟩ := mem_in.mp h
      refine mem_sdiff.mpr ⟨h,fun hh => ?_⟩
      have h1 : Disjoint (support T \ ball G i) (support T \ ball G j) := by
        refine disjoint_left.mpr fun z hz hz' => ?_
        have hm := mem_union.mp (on_seen (hall _ hh) (mem_sdiff.mp hz).1)
        exact hm.elim (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').2
      have h2 := card_le_card (union_subset (hy _ hi) (hy _ hj))
      rw [card_union_of_disjoint h1] at h2
      have := hge i
      have := hge j
      omega
  have hdis : Disjoint B P := disjoint_left.mpr (fun z hz h => (hP z h).2.1 hz)
  have hdis' : Disjoint (touch T B) (inside T P) := by
    apply disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro he he'
      exact (mem_touch.mp he).2.elim
        (fun h => (hP _ (mem_in.mp he').2.1).2.1 h)
        (fun h => (hP _ (mem_in.mp he').2.2).2.1 h)
  have h0 := card_le_card (union_subset (avoid_sub (Subset.refl T) hB) hs)
  rw [card_union_of_disjoint hdis'] at h0
  have h1 := miss_sum hd ht B
  have h2 := inside_bound ht B
  have h3 := clique_ge hd ht hp'
  have h4 := add_def (d := d) (r := r) (U := B) sdiff_subset (fun z hz => (hP z hz).1) hdis (by
    intro z hz
    obtain ⟨h,hh⟩ := mem_sdiff.mp hz
    by_contra! hn
    exact hh (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨h,fun he => hh (mem_union_left _ he)⟩,hn⟩)))
  rw [hr] at h4
  have ht' : (2*r+1)*P.card ≤ P.card^2+r^2+r := by
    rcases le_or_gt P.card r with h | h
    · nlinarith
    · nlinarith [show r+1 ≤ P.card by omega]
  have h5 : B.card^2 + 2*r^2 ≤ 3*r*B.card := by nlinarith only [hlo,hb]
  have h6 := Nat.zero_le (∑ z ∈ P, miss d T z)
  nlinarith only [h0,h1,h2,h3,h4,hE,hlo,hb,hd',Nat.zero_le r,ht',h5,h6]
end RD.Ze

end

/- ZeEnds -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

theorem contra_end {M X : Finset (Sym2 V)} {L : ℕ} (hd : G.maxDegree ≤ d)
    (hS : S ⊆ G.edgeFinset) (hM : M ⊆ S) (hB : Block (see G) M T X L)
    (hJ0 : 36*(cap d+1) ≤ d^2+36*L)
    (he : ∀ e ∈ S \ M, ∀ a ∈ e, a ∉ support T)
    (hx : ∃ e ∈ X, cap d+1 ≤ L + hits (see G) (S \ M) e) : False := by
  have ht := hB.sub.trans (hM.trans hS)
  let E := ∑ z ∈ support T, miss d T z
  have hE : E + 2*T.card = (support T).card*d := miss_total hd ht
  have hL := hB.lower
  have hsize := hB.size
  have hall := hB.all
  have hlow : 3*L + (T \ X).card ≤ 3*T.card := by
    have := card_sdiff_add_card_eq_card hB.inner
    omega
  obtain ⟨e,hx,hcost⟩ := hx
  induction e using Sym2.ind with
  | _ i j =>
    let W := support T
    let Y := W \ (ball G i ∩ ball G j)
    let p := outside G W i
    let q := outside G W j
    let J := min d (3*(p+q))
    have h0 : cap d+1 ≤ L + p*q :=
      hcost.trans (Nat.add_le_add_left (ext_bound he i j) _)
    have hj : J ≤ d := min_le_left _ _
    have hj' : J ≤ 3*(p+q) := min_le_right _ _
    have hJ : 36*(cap d+1) ≤ J^2+36*L := by
      unfold J
      rcases le_total d (3*(p+q)) with h | h
      · rw [min_eq_left h]
        exact hJ0
      · rw [min_eq_right h]
        nlinarith only [h0,sq_nonneg ((p:ℤ)-q)]
    have hu : 6*W.card + J ≤ 3*Y.card + 6*(d+1) := by
      have h' : 2*W.card + (p+q) ≤ Y.card + 2*(d+1) :=
        misses_size (hall _ hx) (ball_card hd i) (ball_card hd j)
      omega
    have hy : ∀ z ∈ Y, 3*W.card + J ≤ 3*miss d T z + 3*(d+1) := by
      intro z hz
      have h' : W.card + (p+q) ≤ miss d T z + d+1 :=
        misses_point hd ht (hB.inner hx) (hall _ hx) hz
      omega
    have hsum : Y.card*(3*W.card+J) ≤ 3*E+3*Y.card*(d+1) := by
      have h1 := sum_le_sum hy
      rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,← Finset.mul_sum] at h1
      have h2 : (∑ z ∈ Y, miss d T z) ≤ E :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      nlinarith only [h1,h2]
    have hL' : E + 2*L ≤ W.card*d := by change E+2*T.card = W.card*d at hE; omega
    have hn := cert1 hL' hj hJ hu hsum
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn.le
    change E + 2*T.card = W.card*d at hE
    rw [hr] at hE hL' hsum hu
    obtain ⟨_,hd',h3,h4⟩ := cert2 hL' hJ hu hsum
    have hp : ∃ z ∈ W, miss d T z < r := by
      by_contra! hn'
      have hy' : ∀ z ∈ W, 3*r + (if z ∈ Y then J else 0) ≤ 3*miss d T z := by
        intro z hz
        by_cases hm : z ∈ Y
        · simp only [hm,↓reduceIte]
          have h := hy z hm
          rw [hr] at h
          omega
        simp only [hm,↓reduceIte]
        simpa only [Nat.add_zero] using Nat.mul_le_mul_left 3 (hn' z hz)
      have hh := sum_le_sum hy'
      rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr (show Y ⊆ W from sdiff_subset),sum_const,smul_eq_mul,
        ← Finset.mul_sum] at hh
      change W.card*(3*r)+Y.card*J ≤ 3*E at hh
      rw [hr] at hh
      nlinarith only [hh,h4]
    exact cert3 hE hL hJ h3 hlow (bound_nonX hd ht hB.inner hall hr hd' hp)

end RD.Ze

end

/- ZeAll -/

section

open Finset
open scoped Classical

namespace RD

namespace Ze

theorem small_barrier (bar : BarrierSmall) {E : Type} [DecidableEq E]
    {R : E → E → Prop} {C : ℕ} {S M : Finset E}
    (hr : ∀ e ∈ S, R e e)
    (hs : ∀ e f, R e f → R f e)
    (hc : Critical R C S)
    (hd : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hC : 10 ≤ C) (hM : M ⊆ S) (hm : M.card*2 ≤ 3*C)
    (hne : M.Nonempty)
    (hcost : ∀ e ∈ M, 8 * hits R (S \ M) e ≤ 3 * C)
    (hfee : 500*fee R S M ≤ 21*C^2) :
    ∃ (L : ℕ) (T X : Finset E), Block R M T X L ∧ 94*C < 100*L ∧
      (C+1-L)*L ≤ fee R S M ∧ ∃ e ∈ X, C+1 ≤ L + hits R (S \ M) e := by
  have hb := bar hr hs hc hd hC hM hm hne
  have he : (fun x y : E => Classical.propDecidable (x = y) : DecidableEq E) = (inferInstance : DecidableEq E) := Subsingleton.elim _ _
  rw [he] at hb
  exact hb hcost hfee

theorem cut_contra (bar : BarrierSmall) {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset (Sym2 V)} {d : ℕ} (hd : G.maxDegree ≤ d)
    (hS : S ⊆ G.edgeFinset) (hc : Critical (see G) (cap d) S)
    (U : Finset V) (hsu : U ⊆ support S)
    (hl : d+1 ≤ 2*U.card) (hu : 5*U.card ≤ 6*(d+1)) :
    320*(2*(inside G.edgeFinset U).card)+43*d*(d+1)<320*d*U.card := by
  by_contra! hs
  have h4 := large_deg hd hS hc
  obtain ⟨W,hw,h0,hs',hi⟩ := trim (G := G) h4 hl hs
  let H := region G d W
  let M := inside S H
  have hw' := card_le_card hw
  obtain ⟨hsH,h1⟩ := region_count hd hs' (by omega) hi
  have h2 : M.card*2 ≤ 3*cap d := by
    have h := maxinc hd hS H
    have h' := card_le_card (inside_touch (S := S) (U := H))
    have hb : 2*H.card ≤ 3*(d+1) := h1
    unfold M
    nlinarith only [h,h',twice_cap d,Nat.mul_le_mul_right d hb]
  have he : ∀ e ∈ S \ M, ∀ z ∈ e, z ∉ H := ext_region hd hS hc hs'
  have hne : M.Nonempty := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨y,hy⟩ := mem_support.mp (hsu (hw hz))
    refine ⟨s(z,y),?_⟩
    by_contra hm
    exact he _ (mem_sdiff.mpr ⟨hy,hm⟩) z (by simp) (in_region hi hz)
  have hfee : 500*fee (see G) S M ≤ 21*cap d^2 := fee_bound hd hS hsH he
  have hC : 10 ≤ cap d := by nlinarith only [twice_cap d,h4]
  obtain ⟨L,T,X,hb,hg,hg',hz⟩ := small_barrier bar
    (fun _ h => see_refl G (SimpleGraph.mem_edgeFinset.mp (hS h))) (see_symm G)
    hc (hit_bds hd hS hc) hC in_sub h2 hne (ext_cost hd hS hc hs' hi) hfee
  exact contra_end hd hS (in_sub (U := H)) hb (hard_one h4 hg hg' hfee)
    (fun e h z hz ht => he e h z hz (supp_in S H (supp_sub hb.sub ht))) hz

end Ze

theorem zeGoals (bar : BarrierSmall) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hc : Critical (see G) (cap G.maxDegree) S) : ZeGoals G S G.maxDegree where
  hit := Ze.hit_bds (le_refl _) hS hc
  deg := Ze.large_deg (le_refl _) hS hc
  local_size := Ze.local_size (le_refl _) hS hc
  cut := Ze.cut_contra bar (le_refl _) hS hc
  overlap x y h := ⟨(Ze.local_props (le_refl _) hS hc h).2.2.1,
    Ze.upper_overlap (le_refl _) hS hc (Ze.cut_contra bar (le_refl _) hS hc) x y h⟩

end RD

end

/- ZeMatrix -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

variable {X M : Finset (Sym2 V)} {L : ℕ}

noncomputable def matrix (G : SimpleGraph V) (T X : Finset (Sym2 V)) (x y : V) : ℕ :=
  if s(x,y) ∈ X then 3 else if s(x,y) ∈ T then 2 else if y ∈ ball G x then 1 else 0

omit [DecidableRel G.Adj] in
theorem matrix_X : matrix G T X x y = 3 ↔ s(x,y) ∈ X := by
  unfold matrix
  split_ifs <;> simp_all

omit [DecidableRel G.Adj] in
theorem matrix_T (hx : X ⊆ T) : 2 ≤ matrix G T X x y ↔ s(x,y) ∈ T := by
  unfold matrix
  by_cases h : s(x,y) ∈ X
  · simp [h,hx h]
  split_ifs <;> simp_all

omit [DecidableRel G.Adj] in
theorem matrix_symm (G : SimpleGraph V) (T X : Finset (Sym2 V)) (x y : V) :
    matrix G T X x y = matrix G T X y x := by
  have he : y ∈ ball G x ↔ x ∈ ball G y := ⟨sym,sym⟩
  unfold matrix
  rw [Sym2.eq_swap (a := x)]
  simp only [he]

theorem matrix_bd (ht : T ⊆ G.edgeFinset) (hx : X ⊆ T) (x y : V) :
    bd (matrix G T X x y) = if y ∈ ball G x then 1 else 0 := by
  unfold matrix bd
  by_cases hy : s(x,y) ∈ T
  · have h : y ∈ ball G x := mem_ball.mpr (.inr (adj ht hy))
    by_cases he : s(x,y) ∈ X <;> simp [h,he,hy]
  have hn : s(x,y) ∉ X := fun h => hy (hx h)
  by_cases h : y ∈ ball G x <;> simp [h,hn,hy]

omit [DecidableRel G.Adj] in
theorem matrix_tt (hx : X ⊆ T) (hT : support T ⊆ U) (G : SimpleGraph V) (x : V) :
    ∑ y ∈ U, tt (matrix G T X x y) = (nei T x).card := by
  have he : U.filter (fun y => s(x,y) ∈ T) = nei T x := by
    ext y
    simp only [mem_filter, mem_nei]
    exact ⟨And.right,fun h => ⟨hT (target h),h⟩⟩
  simp only [tt,matrix_T hx,sum_boole,he,Nat.cast_id]

omit [DecidableRel G.Adj] in
theorem matrix_mx (hx : X ⊆ T) (hT : support T ⊆ U) (G : SimpleGraph V) (x : V) :
    ∑ y ∈ U, mx (matrix G T X x y) = 2*(nei T x).card+(nei X x).card := by
  have he : U.filter (fun y => s(x,y) ∈ X) = nei X x := by
    ext y
    simp only [mem_filter, mem_nei]
    exact ⟨And.right,fun h => ⟨hT (target (hx h)),h⟩⟩
  have hf (y : V) : mx (matrix G T X x y) =
      2*tt (matrix G T X x y)+(if s(x,y) ∈ X then 1 else 0) := by
    unfold mx tt matrix
    by_cases h : s(x,y) ∈ X
    · simp [h]
    by_cases h' : s(x,y) ∈ T
    · simp [h,h']
    by_cases h'' : y ∈ ball G x <;> simp [h,h',h'']
  simp_rw [hf]
  rw [sum_add_distrib,← Finset.mul_sum,matrix_tt hx hT,sum_boole,he,Nat.cast_id]

theorem matrix_sum (ht : T ⊆ G.edgeFinset) (hx : X ⊆ T)
    (hu : x ∈ U) : ∑ y ∈ U, bd (matrix G T X x y) =
      1 + (nei (inside G.edgeFinset U) x).card := by
  have he : U.filter (fun y => y ∈ ball G x) = insert x (nei (inside G.edgeFinset U) x) := by
    ext y
    by_cases h : x = y
    · subst y; simp [hu,near]
    simp [hu,near,eq_comm,h,and_comm]
  have hn : x ∉ nei (inside G.edgeFinset U) x := fun h => (mem_edge.mp (in_sub (mem_nei.mp h))).ne rfl
  simp only [matrix_bd ht hx,sum_boole,he,card_insert_of_notMem hn,Nat.cast_id,add_comm 1]
end RD.Ze

end

/- ZeDense -/

section

open Finset
open scoped Classical

namespace RD.Ze

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset (Sym2 V)} {U W : Finset V} {x y : V} {d : ℕ}

variable {X M : Finset (Sym2 V)} {L : ℕ}

theorem to_nat (hd : 4 ≤ d)
    (hl : theta d * cap d < (L:ℝ)) :
    (433*d+70)*(d+1) < 1000*L := by
  have hpos : 0 < (500:ℝ)*d := by
    have h : 0 < d := by omega
    positivity
  unfold theta at hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ hpos] at hl
  have h1 : (433*d+70)*cap d < L*(500*d) := by exact_mod_cast hl
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  nlinarith only [h1,congrArg ((433*d+70)*·) (twice_cap d)]

theorem dense_of_block (hS : S ⊆ G.edgeFinset) (ze : ZeGoals G S G.maxDegree) (hM : M ⊆ S)
    (b : Block (see G) M T X L) (hl : theta G.maxDegree * cap G.maxDegree < (L:ℝ)) :
    Dense (support T) (matrix G T X) G.maxDegree := by
  let d := G.maxDegree
  let U := support T
  let g := matrix G T X
  have hd : 4 ≤ d := ze.deg
  have ht := b.sub.trans (hM.trans hS)
  have hx := b.inner
  have hs := b.sub.trans hM
  have hus : U ⊆ support S := supp_sub hs
  have hn : (433*d+70)*(d+1) < 1000*L := to_nat hd hl
  have h0 := b.lower
  have hb : support T ⊆ U := Subset.refl _
  have hcut (hlo : d + 1 ≤ 2 * U.card) (hhi : 5 * U.card ≤ 6 * (d+1)) :
      320 * (2 * (inside G.edgeFinset U).card) + 43 * d * (d+1) < 320 * d * U.card :=
    ze.cut _ hus hlo hhi
  have hdeg : 2*T.card ≤ U.card*d := by
    rw [← total ht hb]
    exact max_sum _ _ fun z _ => nei_card (le_refl _) ht z
  have hu : d+1 < U.card := by
    by_contra! he
    have hh : d+1 ≤ 2*U.card := by
      by_contra! hf
      nlinarith only [hn,h0,hdeg,Nat.mul_le_mul_left d hf.le, Nat.zero_le d]
    have hz := hcut hh (by omega)
    have he' := card_le_card ((in_supp hb).trans (in_mono ht (Subset.refl _)))
    nlinarith only [hn,h0,he',hz,Nat.mul_le_mul_left d he,Nat.zero_le d]
  obtain ⟨e,he⟩ := b.nonempty
  have hhi : 2*U.card ≤ 3*(d+1) := by
    induction e using Sym2.ind with
    | _ i j =>
      have h1 : U.card ≤ (ball G i ∪ ball G j).card := card_le_card (on_seen (b.all _ he))
      have h2 := (ze.overlap i j (hs (hx he))).1
      have h3 := card_union_add_card_inter (ball G i) (ball G j)
      have h4 := ball_card (le_refl G.maxDegree) i
      have h5 := ball_card (le_refl G.maxDegree) j
      unfold d at *
      omega
  refine ⟨hd,hu,hhi,?_,matrix_symm _ _ _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i _ j _
    unfold matrix
    split_ifs <;> decide
  · intro i hi
    rw [matrix_sum ht hx hi]
    have hh := nei_card (le_refl _) (in_sub (U := U) |>.trans (Subset.refl G.edgeFinset)) i
    unfold U at hh
    omega
  · intro i hi
    rw [matrix_tt hx hb,matrix_sum ht hx hi]
    exact Nat.add_le_add_left (card_le_card (nei_mono
      ((in_supp hb).trans (in_mono ht (Subset.refl _))) i)) _
  · intro i _ j _ z hz h
    have h1 := mem_union.mp (on_seen (b.all _ (matrix_X.mp h)) hz)
    rw [matrix_bd ht hx,matrix_bd ht hx]
    rcases h1 with h1 | h1 <;> simp [h1]
  · intro i _ j _ z _ w _ h h'
    have h1 := see_mk G i j z w |>.mp (b.all _ (matrix_X.mp h) _ ((matrix_T hx).mp h'))
    simp only [matrix_bd ht hx, mem_ball]
    unfold four at h1
    split_ifs <;> first | decide | tauto
  · have h1 := (ze.hit _ (hs (hx he))).2
    have h2 : T.card ≤ hits (see G) S e := card_le_card
      (show T ⊆ S.filter (see G e) from fun _ h => mem_filter.mpr ⟨hs h,b.all _ he _ h⟩)
    simp_rw [matrix_tt hx (Subset.refl _)]
    rw [total ht hb]
    nlinarith only [h1,h2,twice_cap G.maxDegree]
  · intro hhi'
    have h1 := hcut (by omega) hhi'
    have heq : (∑ i ∈ U, ∑ j ∈ U, bd (g i j)) =
        U.card + 2*(inside G.edgeFinset U).card := by
      calc
        _ = ∑ i ∈ U, (1+(nei (inside G.edgeFinset U) i).card) :=
          sum_congr rfl fun _ hi => matrix_sum ht hx hi
        _ = _ := by
          rw [sum_add_distrib,total in_sub (supp_in _ _)]
          simp
    change 320 * (∑ i ∈ U, ∑ j ∈ U, bd (g i j)) + 43*d*(d+1) ≤ 320*(d+1)*U.card
    rw [heq]
    nlinarith only [h1]
  · simp_rw [matrix_mx hx (Subset.refl _)]
    rw [sum_add_distrib,← Finset.mul_sum,total ht hb,total (hx.trans ht) (supp_sub hx)]
    unfold d at hn
    nlinarith only [hn,b.size]

end RD.Ze

namespace RD
open Finset

theorem block_bound (no : NoDense) {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S M T X : Finset (Sym2 V)} {L : ℕ}
    (hS : S ⊆ G.edgeFinset) (ze : ZeGoals G S G.maxDegree) (hM : M ⊆ S)
    (b : Block (see G) M T X L) : (L:ℝ) ≤ theta G.maxDegree * cap G.maxDegree := by
  by_contra! h
  exact no (Ze.dense_of_block hS ze hM b h)

end RD

end
