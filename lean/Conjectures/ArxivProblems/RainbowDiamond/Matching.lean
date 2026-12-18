import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-
Peel vertices with many conflicts outside the set. Pair nonconflicting vertices
and split pairs in small deficient families of lists. Hall's theorem and
the perfect matching criterion then give a block of edges T and a nonempty
subset X that sees all of T. The small-cut version also locates a singleton
with many forbidden colors.
-/

/- TrParts -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M : Finset E} {P : Finset (Finset E)}

structure Parts (R : E → E → Prop) (M : Finset E) (P : Finset (Finset E)) : Prop where
  sub : ∀ A ∈ P, A ⊆ M
  cover : ∀ e ∈ M, ∃ A ∈ P, e ∈ A
  uniq : ∀ A ∈ P, ∀ B ∈ P, ∀ e ∈ A, e ∈ B → A = B
  ne : ∀ A ∈ P, A.Nonempty
  size : ∀ A ∈ P, A.card ≤ 2
  sep : ∀ A ∈ P, ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬R e f

theorem Parts.solo (R : E → E → Prop) (M : Finset E) :
    Parts R M (M.image fun e => {e}) := by
  constructor
  · simp
  · intro e he
    exact ⟨_, mem_image_of_mem _ he, mem_singleton_self e⟩
  · simp
  · simp
  · simp
  · simp

theorem Parts.sum (h : Parts R M P) (w : E → ℕ) :
    ∑ A ∈ P, ∑ e ∈ A, w e = ∑ e ∈ M, w e := by
  have hdis : (↑P : Set (Finset E)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact disjoint_left.mpr fun {e} he hf => hne (h.uniq A hA B hB e he hf)
  have heq : P.biUnion id = M := by
    ext e
    rw [mem_biUnion]
    exact ⟨fun ⟨A,hA,he⟩ => h.sub A hA he, h.cover e⟩
  exact (sum_biUnion (f := w) hdis).symm.trans (congrArg (fun Q => ∑ e ∈ Q, w e) heq)

theorem Parts.trim (h : Parts R M P) {T : Finset E} (ht : T ⊆ M) :
    ∃ Q : Finset (Finset E), Parts R T Q ∧ Q.card ≤ P.card := by
  let Q := (P.image (fun A => A ∩ T)).filter Finset.Nonempty
  have hQ : ∀ B ∈ Q, ∃ A ∈ P, A ∩ T = B := by
    intro B hB
    exact mem_image.mp (mem_filter.mp hB).1
  refine ⟨Q, ?_, le_trans (card_filter_le _ _) card_image_le⟩
  constructor
  · intro B hB
    obtain ⟨A, _, rfl⟩ := hQ B hB
    exact inter_subset_right
  · intro e he
    obtain ⟨A,hA,heA⟩ := h.cover e (ht he)
    have hm := mem_inter.mpr ⟨heA,he⟩
    exact ⟨A ∩ T, mem_filter.mpr ⟨mem_image_of_mem _ hA, e, hm⟩, hm⟩
  · intro B hB D hD e he hf
    obtain ⟨A,hA,rfl⟩ := hQ B hB
    obtain ⟨A',hA',rfl⟩ := hQ D hD
    rw [h.uniq A hA A' hA' e (mem_inter.mp he).1 (mem_inter.mp hf).1]
  · exact fun _ hB => (mem_filter.mp hB).2
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := hQ B hB
    exact le_trans (card_le_card inter_subset_left) (h.size A hA)
  · intro B hB e he f hf hne
    obtain ⟨A,hA,rfl⟩ := hQ B hB
    exact h.sep A hA e (mem_inter.mp he).1 f (mem_inter.mp hf).1 hne

theorem Parts.split (h : Parts R M P) {J : Finset (Finset E)} (hj : J ⊆ P) :
    ∃ Q : Finset (Finset E), Parts R M Q ∧ Q.card ≤ P.card + J.card ∧
      ∀ Y ⊆ Q, ∃ Z ⊆ P \ J, Z ⊆ Y ∧ Y.card ≤ Z.card + 2*J.card ∧
        (Z = Y ∨ ∃ e ∈ M, ({e} : Finset E) ∈ Y) := by
  let T := J.biUnion id
  let W := T.image (fun e => ({e} : Finset E))
  have ht : T ⊆ M := by
    intro e he
    obtain ⟨A,hA,h₁⟩ := mem_biUnion.mp he
    exact h.sub A (hj hA) h₁
  have hw : W.card ≤ 2*J.card := by
    rw [mul_comm]
    exact le_trans card_image_le
      (card_biUnion_le_card_mul J id 2 fun _ hA => h.size _ (hj hA))
  have hsep : ∀ A ∈ P \ J, ∀ e ∈ A, e ∉ T := by
    intro A hA e he hT
    obtain ⟨B,hB,heB⟩ := mem_biUnion.mp hT
    obtain ⟨hp,hno⟩ := mem_sdiff.mp hA
    exact hno ((h.uniq A hp B (hj hB) e he heB).symm ▸ hB)
  refine ⟨(P \ J) ∪ W, ?_, ?_, ?_⟩
  · have hW := Parts.solo R T
    constructor
    · intro A hA
      rcases mem_union.mp hA with hA|hA
      · exact h.sub _ (mem_sdiff.mp hA).1
      · exact Subset.trans (hW.sub _ hA) ht
    · intro e he
      obtain ⟨A,hA,heA⟩ := h.cover e he
      by_cases ha : A ∈ J
      · have hh : e ∈ T := mem_biUnion.mpr ⟨A, ha, heA⟩
        exact ⟨{e}, mem_union_right _ (mem_image_of_mem _ hh), mem_singleton_self e⟩
      · exact ⟨A,mem_union_left _ (mem_sdiff.mpr ⟨hA,ha⟩),heA⟩
    · intro A hA B hB e he hf
      rcases mem_union.mp hA with hA|hA <;> rcases mem_union.mp hB with hB|hB
      · exact h.uniq _ (mem_sdiff.mp hA).1 _ (mem_sdiff.mp hB).1 e he hf
      · exact (hsep A hA e he (hW.sub B hB hf)).elim
      · exact (hsep B hB e hf (hW.sub A hA he)).elim
      · exact hW.uniq _ hA _ hB e he hf
    · exact fun _ hA => (mem_union.mp hA).elim
        (fun hA => h.ne _ (mem_sdiff.mp hA).1) (hW.ne _)
    · exact fun _ hA => (mem_union.mp hA).elim
        (fun hA => h.size _ (mem_sdiff.mp hA).1) (hW.size _)
    · exact fun _ hA => (mem_union.mp hA).elim
        (fun hA => h.sep _ (mem_sdiff.mp hA).1) (hW.sep _)
  · have h₁ := card_union_le (P \ J) W
    rw [card_sdiff_of_subset hj] at h₁
    have h₂ := card_le_card hj
    omega
  · intro Y hY
    refine ⟨Y ∩ (P \ J), inter_subset_right, inter_subset_left, ?_, ?_⟩
    · have hh : Y ⊆ (Y ∩ (P \ J)) ∪ W := by
        intro A ha
        exact mem_union.mpr ((mem_union.mp (hY ha)).imp_left fun h₁ => mem_inter.mpr ⟨ha,h₁⟩)
      have h₁ := (card_le_card hh).trans (card_union_le _ _)
      omega
    · by_cases h₁ : Y ⊆ P \ J
      · exact .inl (inter_eq_left.mpr h₁)
      · obtain ⟨A,hA,ha⟩ := not_subset.mp h₁
        obtain ⟨e,he,rfl⟩ := mem_image.mp ((mem_union.mp (hY hA)).resolve_left ha)
        exact .inr ⟨e, ht he, hA⟩

end RD.Tr

end

/- TrMate -/

section

open scoped Classical
open Finset SimpleGraph

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {M : Finset E}

/-- Add a group of universal vertices to the compatibility graph. -/
def aug (R : E → E → Prop) (M : Finset E) (n : ℕ) : SimpleGraph (↥M ⊕ Fin n) where
  Adj x y := x ≠ y ∧ ∀ a b : ↥M, x = .inl a → y = .inl b → ¬R a b ∧ ¬R b a
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun a b ha hb => (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem group_bound {V : Type} [Fintype V] (f : V → Finset E) (p : V → V)
    (heq : ∀ x, f (p x) = f x) (hne : ∀ x, p x ≠ x) :
    2*(univ.image f).card ≤ Fintype.card V := by
  let g (A : Finset E) := (univ : Finset V).filter (fun x => f x = A)
  have hdis : (↑(univ.image f) : Set (Finset E)).PairwiseDisjoint g := by
    intro A _ B _ hne'
    exact disjoint_left.mpr fun x ha hb =>
      hne' ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hs : ∀ A ∈ univ.image f, 2 ≤ (g A).card := by
    intro A ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    have ht : {p x,x} ⊆ g (f x) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> simp [g,heq]
    simpa [hne] using card_le_card ht
  calc
    _ = ∑ _ ∈ univ.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ A ∈ univ.image f, (g A).card := sum_le_sum hs
    _ = ((univ.image f).biUnion g).card := (card_biUnion hdis).symm
    _ ≤ _ := card_le_univ _

theorem perfect_parts {n : ℕ} (Q : (aug R M n).Subgraph) (hq : Q.IsPerfectMatching) :
    ∃ P : Finset (Finset E), Parts R M P ∧ 2*P.card ≤ M.card + n := by
  let V := ↥M ⊕ Fin n
  have hx := Subgraph.isPerfectMatching_iff.mp hq
  let p (x : V) := (hx x).choose
  have ha (x : V) : Q.Adj x (p x) := (hx x).choose_spec.1
  have hp (x : V) : p (p x) = x := hq.1.eq_of_adj_left (ha _) (ha x).symm
  let f (x : V) := M.filter fun y => ∃ a : ↥M, a.val = y ∧ (x = .inl a ∨ p x = .inl a)
  have heq (x : V) : f (p x) = f x := by
    ext y
    simp only [f,mem_filter,hp,or_comm]
  have hm (a : ↥M) (x : V) : a.val ∈ f x ↔ x = .inl a ∨ p x = .inl a := by
    refine ⟨fun hh => ?_,fun hh => mem_filter.mpr ⟨a.property,a,rfl,hh⟩⟩
    obtain ⟨b,hba,hb⟩ := (mem_filter.mp hh).2
    rwa [Subtype.ext hba] at hb
  have hc (x : V) : (f x).card ≤ 2 := by
    let k : ↥(f x) → V := fun y => Sum.inl ⟨y.val,(mem_filter.mp y.property).1⟩
    have hk : Function.Injective k := by
      intro y z hy
      have hst : (⟨y.val,(mem_filter.mp y.property).1⟩ : ↥M) =
          ⟨z.val,(mem_filter.mp z.property).1⟩ := Sum.inl.inj hy
      exact Subtype.ext (congrArg (fun a : ↥M => a.val) hst)
    have hsub : univ.image k ⊆ {x,p x} := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      have hh := (hm ⟨z.val,(mem_filter.mp z.property).1⟩ x).mp z.property
      exact mem_insert.mpr (hh.imp (fun ht => ht.symm) (fun ht => mem_singleton.mpr ht.symm))
    have hd := card_le_card hsub
    rw [card_image_of_injective _ hk,card_univ,Fintype.card_coe] at hd
    exact hd.trans (card_le_two)
  let P := (univ.image f).filter Finset.Nonempty
  have hP : ∀ A ∈ P, ∃ x : V, f x = A := by
    intro A ha'
    obtain ⟨x,_,hx'⟩ := mem_image.mp (mem_filter.mp ha').1
    exact ⟨x,hx'⟩
  refine ⟨P,?_,?_⟩
  · constructor
    · intro A hA
      obtain ⟨x,rfl⟩ := hP A hA
      exact filter_subset _ _
    · intro y hy
      have hh := (hm ⟨y,hy⟩ (.inl ⟨y,hy⟩)).mpr (.inl rfl)
      exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),y,hh⟩,hh⟩
    · intro A hA B hB y hy hz
      obtain ⟨x,rfl⟩ := hP A hA
      obtain ⟨z,rfl⟩ := hP B hB
      let a : ↥M := ⟨y,(mem_filter.mp hy).1⟩
      have h₁ (w : V) (hw : a.val ∈ f w) : f w = f (.inl a) := by
        rcases (hm a w).mp hw with h₁|h₁
        · rw [h₁]
        · rw [← h₁,heq]
      exact (h₁ x hy).trans (h₁ z hz).symm
    · exact fun _ hA => (mem_filter.mp hA).2
    · intro A hA
      obtain ⟨x,rfl⟩ := hP A hA
      exact hc x
    · intro A hA y hy z hz hne
      obtain ⟨x,rfl⟩ := hP A hA
      let a : ↥M := ⟨y,(mem_filter.mp hy).1⟩
      let b : ↥M := ⟨z,(mem_filter.mp hz).1⟩
      have hh := (ha x).adj_sub
      have h₀ (w : V) (h₁ : w = .inl a) (h₂ : w = .inl b) : False :=
        hne (congrArg Subtype.val (Sum.inl.inj (h₁.symm.trans h₂)))
      rcases (hm a x).mp hy with h₁|h₁ <;> rcases (hm b x).mp hz with h₂|h₂
      · exact (h₀ _ h₁ h₂).elim
      · exact (hh.2 a b h₁ h₂).1
      · exact (hh.2 b a h₂ h₁).2
      · exact (h₀ _ h₁ h₂).elim
  · have hb := group_bound f p heq fun x => (ha x).adj_sub.ne.symm
    simp only [V,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at hb
    exact (Nat.mul_le_mul_left 2 (card_filter_le _ _)).trans hb

end RD.Tr

end

/- TrTutte -/

section

open scoped Classical
open Finset SimpleGraph

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {M : Finset E} {L : ℕ}

private theorem gap_two {V : Type} [Finite V] (G : SimpleGraph V)
    (heven : Even (Nat.card V)) {u : Set V} (hu : G.IsTutteViolator u) :
    u.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard := by
  let J := ((⊤ : G.Subgraph).deleteVerts u).coe
  have hcard : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = uᶜ.ncard := by
    rw [Nat.card_coe_set_eq]
    simp [Set.sdiff_eq]
  have hsum := Set.ncard_add_ncard_compl u
  have hodd : Odd J.oddComponents.ncard ↔ Odd uᶜ.ncard :=
    (odd_ncard_oddComponents J).trans (congrArg Odd hcard).to_iff
  change u.ncard < J.oddComponents.ncard at hu
  change _ ≤ J.oddComponents.ncard
  rw [Nat.odd_iff,Nat.odd_iff] at hodd
  rw [Nat.even_iff] at heven
  omega

private theorem dummy_mem {n : ℕ} {u : Set (↥M ⊕ Fin n)}
    (h : u.ncard + 2 ≤ ((⊤ : (aug R M n).Subgraph).deleteVerts u).coe.oddComponents.ncard)
    (z : Fin n) : Sum.inr z ∈ u := by
  by_contra hz
  let J := ((⊤ : (aug R M n).Subgraph).deleteVerts u).coe
  let t : ((⊤ : (aug R M n).Subgraph).deleteVerts u).verts := ⟨.inr z,by trivial,hz⟩
  have hs : J.oddComponents ⊆ {J.connectedComponentMk t} := by
    intro c _
    obtain ⟨w,rfl⟩ := c.exists_rep
    apply Set.mem_singleton_iff.mpr
    by_cases hw : w = t
    · rw [hw]; rfl
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    refine Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
      ⟨by trivial,w.property.2,by trivial,t.property.2,?_⟩)
    exact ⟨fun heq => hw (Subtype.ext heq),fun _ _ _ hb => by cases hb⟩
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_singleton] at hc
  exact (by omega : ¬ u.ncard + 2 ≤ 1) (h.trans hc)

theorem leave_graph (hSymm : ∀ e f, R e f → R f e)
    (hmin : ∀ P, Parts R M P → L ≤ P.card)
    (hL : M.card+2 ≤ 2*L) :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V) (g : V → E),
      Function.Injective g ∧ (∀ x, g x ∈ M) ∧
      (∀ x y, ¬R (g x) (g y) → x ≠ y → J.Adj x y) ∧
      2*L ≤ Fintype.card V + J.oddComponents.ncard := by
  let n := 2*L-M.card-2
  let G := aug R M n
  have hsize : Nat.card (↥M ⊕ Fin n) + 2 = 2*L := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    dsimp [n]
    omega
  have hev : Even (Nat.card (↥M ⊕ Fin n)) := by rw [Nat.even_iff]; omega
  have hbad : ∀ Q : G.Subgraph, ¬Q.IsPerfectMatching := by
    intro Q hq
    obtain ⟨P,hP,hp⟩ := perfect_parts Q hq
    have := hmin P hP
    dsimp [n] at hp
    omega
  obtain ⟨u,hu⟩ := exists_isTutteViolator hbad hev
  have hgap := gap_two G hev hu
  let W := ((⊤ : G.Subgraph).deleteVerts u)
  let V := ↥W.verts
  have hin : ∀ x : V, ∃ a : ↥M, x.val = Sum.inl a := by
    rintro ⟨x,hx⟩
    rcases x with a|z
    · exact ⟨a,rfl⟩
    · exact (hx.2 (dummy_mem hgap z)).elim
  choose f hf using hin
  let g (x : V) := (f x).val
  let : Fintype V := Fintype.ofFinite V
  refine ⟨V, inferInstance, W.coe, g, ?_, fun x => (f x).property, ?_, ?_⟩
  · intro x y h
    have heq : f x = f y := Subtype.ext h
    exact Subtype.ext ((hf x).trans ((congrArg Sum.inl heq).trans (hf y).symm))
  · intro x y hne hxy
    refine Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
      ⟨by trivial,x.property.2,by trivial,y.property.2,?_⟩)
    change (aug R M n).Adj x.val y.val
    refine ⟨fun h => hxy (Subtype.ext h),fun a b ha hb => ?_⟩
    have h₁ : f x = a := Sum.inl.inj ((hf x).symm.trans ha)
    have h₂ : f y = b := Sum.inl.inj ((hf y).symm.trans hb)
    subst a b
    exact ⟨hne,fun hr => hne (hSymm _ _ hr)⟩
  · have hv : Fintype.card V = uᶜ.ncard := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card W.verts = _
      rw [Nat.card_coe_set_eq]
      simp [W,Set.sdiff_eq]
    have hsum := Set.ncard_add_ncard_compl u
    rw [hv]
    change _ ≤ uᶜ.ncard + ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard
    omega

end RD.Tr

end

/- TrCount -/

section

open scoped Classical
open Finset SimpleGraph

namespace RD.Tr

variable {E V : Type} [Fintype V] {R : E → E → Prop}
  {S M : Finset E} {C : ℕ} {J : SimpleGraph V} {g : V → E}

private theorem sum_sup_le (J : SimpleGraph V) (Z : Finset V) :
    ∑ c ∈ J.oddComponents.toFinset, (c.supp.toFinset ∩ Z).card ≤ Z.card := by
  let f (c : J.ConnectedComponent) := c.supp.toFinset ∩ Z
  have hd : (↑J.oddComponents.toFinset : Set J.ConnectedComponent).PairwiseDisjoint f := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ ha hb =>
      hne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp (mem_inter.mp ha).1)
        (Set.mem_toFinset.mp (mem_inter.mp hb).1))
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp h).2

private theorem sum_sup (J : SimpleGraph V) :
    ∑ c ∈ J.oddComponents.toFinset, c.supp.toFinset.card ≤ Fintype.card V := by
  simpa only [inter_univ,card_univ] using sum_sup_le J univ

theorem count (hRefl : ∀ e ∈ S, R e e)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hM : M ⊆ S) (hg : Function.Injective g) (hgm : ∀ x, g x ∈ M)
    (hJ : ∀ x y, ¬R (g x) (g y) → x ≠ y → J.Adj x y) :
    ∃ T ⊆ M, ∃ X ⊆ T, (∀ e ∈ X, ∀ f ∈ T, R e f) ∧ T.card = Fintype.card V ∧
      3*J.oddComponents.ncard ≤ T.card + 2*X.card ∧
      J.oddComponents.ncard * (8*T.card+8) ≤ 8*T.card + J.oddComponents.ncard * (9*C) := by
  let Z := univ.filter fun x : V => ∀ y, R (g x) (g y)
  let T := univ.image g
  let X := Z.image g
  let Q := J.oddComponents.toFinset
  have ht : T ⊆ M := by
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact hgm x
  have hc : T.card = Fintype.card V := (card_image_of_injective _ hg).trans card_univ
  have hq : Q.card = J.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hx : X.card = Z.card := card_image_of_injective _ hg
  refine ⟨T,ht,X,image_mono g (filter_subset _ _),?_,hc,?_,?_⟩
  · intro e he f hf
    obtain ⟨x,hx',rfl⟩ := mem_image.mp he
    obtain ⟨y,_,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp hx').2 y
  · rw [← hq,hc,hx]
    calc
      _ = ∑ _ ∈ Q, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ Q, (c.supp.toFinset.card + 2*(c.supp.toFinset ∩ Z).card) := by
        refine sum_le_sum fun c hc' => ?_
        have ho : Odd c.supp.ncard := Set.mem_toFinset.mp hc'
        rw [Set.ncard_eq_toFinset_card'] at ho
        by_cases h₃ : 3 ≤ c.supp.toFinset.card
        · omega
        have h₁ : c.supp.toFinset.card = 1 := by
          rw [Nat.odd_iff] at ho
          omega
        obtain ⟨x,hx'⟩ := c.nonempty_supp
        have hxx := Set.mem_toFinset.mpr hx'
        have hz : x ∈ Z := by
          refine mem_filter.mpr ⟨mem_univ x,fun y => ?_⟩
          by_contra hh
          have hxy : x ≠ y := by rintro rfl; exact hh (hRefl _ (hM (hgm x)))
          have hy := Set.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp hx' (hJ x y hh hxy))
          exact hxy (card_le_one.mp h₁.le x hxx y hy)
        have hh := card_pos.mpr (show (c.supp.toFinset ∩ Z).Nonempty from
          ⟨x,mem_inter.mpr ⟨hxx,hz⟩⟩)
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum]
        exact Nat.add_le_add (sum_sup J) (Nat.mul_le_mul_left 2 (sum_sup_le J Z))
  · rw [← hq]
    calc
      _ = ∑ _ ∈ Q, (8*T.card+8) := by simp
      _ ≤ ∑ c ∈ Q, (8*c.supp.toFinset.card + 9*C) := by
        refine sum_le_sum fun c _ => ?_
        obtain ⟨x,hx'⟩ := c.nonempty_supp
        have hxx := Set.mem_toFinset.mpr hx'
        have hsub : T ⊆ S.filter (fun y => R (g x) y) ∪ (c.supp.toFinset.erase x).image g := by
          intro e he
          obtain ⟨y,_,rfl⟩ := mem_image.mp he
          by_cases hr : R (g x) (g y)
          · exact mem_union_left _ (mem_filter.mpr ⟨hM (hgm y),hr⟩)
          have hne : x ≠ y := by rintro rfl; exact hr (hRefl _ (hM (hgm x)))
          have hy := Set.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp hx' (hJ x y hr hne))
          exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,hy⟩))
        have h₁ := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_image_le _))
        have h₂ := (hdeg _ (hM (hgm x))).2
        have h₃ := card_erase_add_one hxx
        unfold hits at h₂
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 (sum_sup J)) _

end RD.Tr

end

/- TrBlock -/

section

open scoped Classical
open Finset SimpleGraph

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M : Finset E} {L C : ℕ}

private theorem large_lower (hC : 10 ≤ C) (h₀ : 86*C < 100*L)
    (hcase : 15 ≤ C ∨ 90*C < 100*L) :
    16 + 9*C < 12*L ∧ 24*C + 3*C*(3*C+8) < 4*L*(3*C+8) := by
  refine ⟨by omega,?_⟩
  by_cases hc : 16 ≤ C
  · nlinarith [show 22*C < 400*L - 300*C by omega,
      mul_lt_mul_of_pos_right h₀ (show 0 < 3*C+8 by omega)]
  by_cases hc' : C = 15
  · subst C
    omega
  by_cases hc'' : C = 10
  · subst C
    omega
  have h₁ : 90*C < 100*L := by omega
  have h₂ : 41 ≤ 3*C+8 := by omega
  nlinarith [mul_lt_mul_of_pos_right h₁ (show 0 < 3*C+8 by omega)]

private theorem width {q t : ℕ} (hC : 10 ≤ C) (h₀ : 86*C < 100*L)
    (hcase : 15 ≤ C ∨ 90*C < 100*L)
    (ht : 2*t ≤ 3*C) (hq : 2*L ≤ t+q)
    (h : q * (8*t+8) ≤ 8*t + q * (9*C)) : 3*L > 2*t ∨ 3*q > t := by
  by_contra! hw
  obtain ⟨hlo,hhi⟩ := large_lower hC h₀ hcase
  have hlt : 3*L ≤ 2*t := by omega
  have hlp : 0 < L := by omega
  zify at *
  have hqt : (2*(L:ℤ)-t)*(8*t+8-9*C) ≤ 8*t := by
    nlinarith only [h,mul_nonneg (show (0:ℤ) ≤ t+q-2*L by omega)
      (show (0:ℤ) ≤ 8*t+8-9*C by omega)]
  have hlo' := mul_pos (show (0:ℤ) < 12*L-9*C-16 by omega) hlp
  have hhi' : (0:ℤ) < (4*L-3*C)*(3*C+8)-24*C := by linarith
  have hpos : (L:ℤ) < C := by
    by_contra! hh
    have heq : 2*(t:ℤ)=3*C := by omega
    nlinarith only [hqt,heq,hhi']
  have haux : (0:ℤ) < (3*C-2*t)*(12*L-9*C-16)*L +
      (2*t-3*L)*((4*L-3*C)*(3*C+8)-24*C) := by
    have h₁ : (0:ℤ) ≤ 3*C-2*t := by omega
    have h₂ : (0:ℤ) ≤ 2*t-3*L := by omega
    rw [mul_assoc]
    rcases eq_or_lt_of_le h₁ with h₁|h₁
    · rw [← h₁,zero_mul,zero_add]
      exact mul_pos (by omega) hhi'
    · exact add_pos_of_pos_of_nonneg (mul_pos h₁ hlo') (mul_nonneg h₂ hhi'.le)
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℤ) ≤ 3*C-3*L by omega) (sub_nonpos.mpr hqt)
  have hnn := mul_nonneg (show (0:ℤ) ≤ 3*C-3*L by omega)
    (mul_nonneg (show (0:ℤ) ≤ 3*C-2*t by omega) (show (0:ℤ) ≤ 2*t-3*L by omega))
  linarith only [hneg,hnn,haux]

theorem block_of_min (hRefl : ∀ e ∈ S, R e e)
    (hSymm : ∀ e f, R e f → R f e)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hC : 10 ≤ C) (hM : M ⊆ S) (hsmall : M.card*2 ≤ 3*C)
    (hmin : ∀ P, Parts R M P → L ≤ P.card)
    (h₀ : 86*C < 100*L) (hcase : 15 ≤ C ∨ 90*C < 100*L) :
    ∃ T X, Block R M T X L := by
  obtain ⟨V,inst,J,g,hg,hm,hJ,hq⟩ := leave_graph hSymm hmin (by omega)
  obtain ⟨T,ht,X,hx,hall,hcard,hsize,hwidth⟩ := count hRefl hdeg hM hg hm hJ
  have hh := card_le_card ht
  have hi := card_le_card hx
  rw [← hcard] at hq
  have hw := width hC h₀ hcase (by omega) hq hwidth
  exact ⟨T,X,ht,hx,card_pos.mp (by omega),hall,by omega,by omega⟩

theorem best_parts (R : E → E → Prop) (M : Finset E) :
    ∃ P, Parts R M P ∧ ∀ Q, Parts R M Q → P.card ≤ Q.card := by
  have hq : ∃ n : ℕ, ∃ P, Parts R M P ∧ P.card = n :=
    ⟨_,_,Parts.solo R M,rfl⟩
  obtain ⟨P,hP,hp⟩ := Nat.find_spec hq
  exact ⟨P,hP,fun Q hQ => hp.le.trans (Nat.find_min' hq ⟨Q,hQ,rfl⟩)⟩

end RD.Tr

end

/- TrHall -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M : Finset E} {P : Finset (Finset E)} {C : ℕ}

private theorem paint_union (hSymm : ∀ e f, R e f → R f e)
    (h : Parts R M P) (c : E → ℕ)
    (hc : ∀ e ∈ S \ M, c e < C)
    (hr : ∀ e ∈ S \ M, ∀ f ∈ S \ M, e ≠ f → R e f → c e ≠ c f)
    (g : ↥P → ℕ) (hg : Function.Injective g)
    (hc' : ∀ i, g i < C)
    (hok : ∀ i : ↥P, ∀ e ∈ i.val, ∀ f ∈ S \ M, R e f → g i ≠ c f) :
    Paint R C S := by
  have hrep : ∀ (e : E), e ∈ M → ∃ i : ↥P, e ∈ i.val := by
    intro e he
    obtain ⟨A,hA,heA⟩ := h.cover e he
    exact ⟨⟨A,hA⟩,heA⟩
  let a (e : E) (he : e ∈ M) := (hrep e he).choose
  have ha (e : E) (he : e ∈ M) : e ∈ (a e he).val := (hrep e he).choose_spec
  refine ⟨fun e => if he : e ∈ M then g (a e he) else c e, ?_, ?_⟩
  · intro e he
    dsimp only
    split
    · exact hc' _
    · exact hc e (mem_sdiff.mpr ⟨he, by assumption⟩)
  · intro e he f hf hne hR
    dsimp only
    split_ifs with he' hf' hf'
    · intro heq
      have heq' := hg heq
      exact h.sep _ (a f hf').property e (heq' ▸ ha e he') f (ha f hf') hne hR
    · exact hok _ e (ha e he') f (mem_sdiff.mpr ⟨hf,hf'⟩) hR
    · exact (hok _ f (ha f hf') e (mem_sdiff.mpr ⟨he,he'⟩) (hSymm e f hR)).symm
    · exact hr e (mem_sdiff.mpr ⟨he,he'⟩) f (mem_sdiff.mpr ⟨hf,hf'⟩) hne hR

theorem bad (hSymm : ∀ e f, R e f → R f e) (hcrit : Critical R C S)
    (hm : M ⊆ S) (hne : M.Nonempty) (h : Parts R M P) :
    ∃ Y ⊆ P, Y.Nonempty ∧ ∀ A ∈ Y, C+1 ≤ Y.card + ∑ e ∈ A, hits R (S \ M) e := by
  have hss : S \ M ⊂ S := by
    obtain ⟨e,he⟩ := hne
    exact ⟨sdiff_subset,fun hc => (mem_sdiff.mp (hc (hm he))).2 he⟩
  obtain ⟨c,hc,hr⟩ := hcrit.2 _ hss
  let forbidden (e : E) := ((S \ M).filter (R e)).image c
  let choices (i : ↥P) := range C \ i.val.biUnion forbidden
  have hfail : ¬ ∀ Y : Finset (↥P), Y.card ≤ (Y.biUnion choices).card := by
    intro hall
    obtain ⟨g,hg,hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
    apply hcrit.1
    refine paint_union hSymm h c hc hr g hg (fun i => mem_range.mp (mem_sdiff.mp (hg' i)).1) ?_
    intro i e he f hf hR heq
    exact (mem_sdiff.mp (hg' i)).2
      (mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hR⟩,heq.symm⟩⟩)
  obtain ⟨Y,hY⟩ := not_forall.mp hfail
  have hcard : (Y.image Subtype.val).card = Y.card :=
    card_image_of_injective _ Subtype.val_injective
  refine ⟨Y.image Subtype.val, ?_, card_pos.mp (by omega), ?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact i.property
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    have hsub : range C ⊆ Y.biUnion choices ∪ i.val.biUnion forbidden := by
      intro y hy
      by_cases hw : y ∈ i.val.biUnion forbidden
      · exact mem_union_right _ hw
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hy,hw⟩⟩)
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h₁
    have h₂ : (i.val.biUnion forbidden).card ≤ ∑ e ∈ i.val, hits R (S \ M) e :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    omega

theorem Parts.lower (h : Parts R M P) {Y : Finset (Finset E)} (hy : Y ⊆ P)
    {n : ℕ} (hw : ∀ A ∈ Y, n ≤ ∑ e ∈ A, hits R (S \ M) e) :
    Y.card*n ≤ fee R S M := by
  unfold fee
  rw [← h.sum]
  calc
    _ = ∑ _A ∈ Y, n := by simp
    _ ≤ ∑ A ∈ Y, ∑ e ∈ A, hits R (S \ M) e := sum_le_sum hw
    _ ≤ _ := sum_le_sum_of_subset hy

end RD.Tr

end

/- TrSplit -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M : Finset E} {P : Finset (Finset E)} {C K : ℕ}

private theorem outside {x : ℕ} (h : x*(C+1-x) < K*(C+1-K)) :
    x < C+1-K ∨ K < x := by
  by_contra! he
  have ht : K < C+1 := by
    by_contra! h₁
    rw [Nat.sub_eq_zero_of_le h₁, mul_zero] at h
    omega
  have h₁ := Nat.sub_add_cancel ht.le
  have h₂ := Nat.sub_add_cancel (he.2.trans ht.le)
  nlinarith [Nat.mul_le_mul_left (C+1-K) he.2, Nat.mul_le_mul_left x he.2]

private theorem two_cost {x t : ℕ} (hK : 2*(C+1-K) ≤ K)
    (ht : t < C+1-K) (hx : K < x) (hy : x ≤ K+t) :
    K*(C+1-K) ≤ t*(C+1-t) + (x-2*t)*(C+1-x) := by
  have hk : K ≤ C+1 := by omega
  have h₁ := Nat.sub_add_cancel hk
  have h₂ := Nat.sub_add_cancel (show x ≤ C+1 by omega)
  have h₃ := Nat.sub_add_cancel (show t ≤ C+1 by omega)
  have h₄ := Nat.sub_add_cancel (show 2*t ≤ x by omega)
  have hw : (0 : ℤ) ≤ ((K:ℤ)+t-x) * ((x:ℤ) - (C+1-K:ℕ) - t) :=
    mul_nonneg (by omega) (by omega)
  zify at *
  nlinarith only [h₁,h₂,h₃,h₄,hw]

private theorem large_sets (h : Parts R M P) (hK : 2*(C+1-K) ≤ K)
    (hf : fee R S M < K*(C+1-K)) :
    ∃ J ⊆ P, J.card < C+1-K ∧
      (∀ A ∈ J, C+1 ≤ J.card + ∑ e ∈ A, hits R (S \ M) e) ∧
      ∀ Y ⊆ P \ J, Y.Nonempty →
        (∀ A ∈ Y, C+1 ≤ Y.card + ∑ e ∈ A, hits R (S \ M) e) → C+1-K ≤ Y.card := by
  let B (J : Finset (Finset E)) :=
    ∀ A ∈ J, C+1 ≤ J.card + ∑ e ∈ A, hits R (S \ M) e
  let Q := P.powerset.filter fun J => J.card < C+1-K ∧ B J
  have hpos : 0 < C+1-K := by
    by_contra! hn
    rw [show C+1-K=0 by omega,mul_zero] at hf
    omega
  have hq : Q.Nonempty := ⟨∅, by simp [Q,hpos,B]⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image Q card hq
  obtain ⟨hJP,hJk,hB⟩ := mem_filter.mp hJ
  have hj := mem_powerset.mp hJP
  refine ⟨J,hj,hJk,hB,?_⟩
  intro Y hY hye hfee
  by_contra! hy
  have hd : Disjoint J Y :=
    disjoint_left.mpr fun _ hj₁ hy₁ => (mem_sdiff.mp (hY hy₁)).2 hj₁
  have hcard := card_union_of_disjoint hd
  have hsub : J ∪ Y ⊆ P := union_subset hj (Subset.trans hY sdiff_subset)
  have hb : B (J ∪ Y) := by
    intro A hA
    rcases mem_union.mp hA with hA|hA
    · have := hB A hA
      omega
    · have := hfee A hA
      omega
  have hs : (J ∪ Y).card < C+1-K := by
    have hc := h.lower (S:=S) hsub (n:= C+1-(J ∪ Y).card)
      (fun A hA => by have := hb A hA; omega)
    exact (outside (hc.trans_lt hf)).resolve_right (by omega)
  have hm := hmax (J ∪ Y) (mem_filter.mpr ⟨mem_powerset.mpr hsub,hs,hb⟩)
  have hp := card_pos.mpr hye
  omega

theorem high_count (hSymm : ∀ e f, R e f → R f e) (hcrit : Critical R C S)
    (hm : M ⊆ S) (hne : M.Nonempty) (h : Parts R M P)
    (hK : 2*(C+1-K) ≤ K) (hf : fee R S M < K*(C+1-K))
    (hv : ∀ e ∈ M, hits R (S \ M) e ≤ K) :
    K < P.card := by
  by_contra! hp
  obtain ⟨J,hJ,ht,hlarge,hmax⟩ := large_sets h hK hf
  obtain ⟨Q,hQ,hcount,hs⟩ := h.split hJ
  obtain ⟨Y,hY,hneY,hy⟩ := bad hSymm hcrit hm hne hQ
  obtain ⟨Z,hZ,hzy,hsize,hcase⟩ := hs Y hY
  have hk : C+1-K ≤ Y.card := by
    rcases hcase with hcase|⟨e,he,hm'⟩
    · subst Z
      exact hmax Y hZ hneY hy
    · have hh := hy {e} hm'
      rw [sum_singleton] at hh
      have := hv e he
      omega
  have hpay := hQ.lower (S:=S) hY (n:=C+1-Y.card) fun A hA => by have := hy A hA; omega
  have hx := (outside (hpay.trans_lt hf)).resolve_left (by omega)
  have hyq := card_le_card hY
  have hd : Disjoint J Z :=
    disjoint_left.mpr fun _ hj hz => (mem_sdiff.mp (hZ hz)).2 hj
  have hsub : J ∪ Z ⊆ P := union_subset hJ (Subset.trans hZ sdiff_subset)
  have hsum : J.card * (C+1-J.card) + (Y.card-2*J.card) * (C+1-Y.card) ≤ fee R S M := by
    let f (A : Finset E) := ∑ e ∈ A, hits R (S \ M) e
    calc
      _ ≤ J.card * (C+1-J.card) + Z.card * (C+1-Y.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = (∑ _ ∈ J, (C+1-J.card)) + (∑ _ ∈ Z, (C+1-Y.card)) := by simp
      _ ≤ (∑ A ∈ J, f A) + (∑ A ∈ Z, f A) := by
        exact Nat.add_le_add (sum_le_sum (fun A hA => by dsimp [f]; have := hlarge A hA; omega))
          (sum_le_sum (fun A hA => by dsimp [f]; have := hy A (hzy hA); omega))
      _ = ∑ A ∈ J ∪ Z, f A := (sum_union hd).symm
      _ ≤ ∑ A ∈ P, f A := sum_le_sum_of_subset hsub
      _ = fee R S M := h.sum _
  exact (Nat.not_le.mpr hf) ((two_cost hK ht hx (by omega)).trans hsum)

end RD.Tr

end

/- TrPeel -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M : Finset E} {P : Finset (Finset E)} {C K : ℕ}

theorem hits_mono {T : Finset E} (R : E → E → Prop) (h : T ⊆ S) (e : E) :
    hits R T e ≤ hits R S e := card_le_card (filter_subset_filter _ h)

theorem hits_add (R : E → E → Prop) (hm : M ⊆ S) (e : E) :
    hits R M e + hits R (S \ M) e = hits R S e := by
  unfold hits
  rw [← card_union_of_disjoint ?_,← filter_union,union_sdiff_of_subset hm]
  exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (mem_filter.mp hq).1).2 (mem_filter.mp hp).1

private theorem erase_fee (hSymm : ∀ e f, R e f → R f e)
    (_hm : M ⊆ S) {e : E} (he : e ∈ M) :
    fee R S (M.erase e) + hits R (S \ M) e ≤ fee R S M + hits R M e := by
  have hu : (∑ x ∈ M.erase e, hits R (S \ M.erase e) x) ≤
      ∑ x ∈ M.erase e, (hits R (S \ M) x + if R e x then 1 else 0) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hr : R e x
    · rw [ite_eq_left hr]
      have hh : (S \ M.erase e).filter (R x) ⊆ insert e ((S \ M).filter (R x)) := by
        intro a ha
        obtain ⟨ha,hxa⟩ := mem_filter.mp ha
        obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
        by_cases h₁ : a = e
        · exact mem_insert.mpr (.inl h₁)
        · exact mem_insert.mpr (.inr (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨hs,fun h => hn (mem_erase.mpr ⟨h₁,h⟩)⟩,hxa⟩))
      exact (card_le_card hh).trans (card_insert_le _ _)
    · rw [ite_eq_right hr, add_zero]
      refine card_le_card (fun a ha => ?_)
      obtain ⟨ha,hxa⟩ := mem_filter.mp ha
      obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
      have h₁ : a ≠ e := by rintro rfl; exact hr (hSymm _ _ hxa)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,fun h => hn (mem_erase.mpr ⟨h₁,h⟩)⟩,hxa⟩
  rw [sum_add_distrib,← sum_filter] at hu
  simp only [sum_const,smul_eq_mul,mul_one] at hu
  have hg := hits_mono R (erase_subset e M) e
  have hw := sum_erase_add _ (hits R (S \ M)) he
  unfold fee
  unfold hits at *
  omega

private theorem peel (hSymm : ∀ e f, R e f → R f e)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hm : M ⊆ S) (hcost : 8 * fee R S M < 3*C*M.card) (hk : 3*C ≤ 4*K) :
    ∃ T ⊆ M, T.Nonempty ∧ fee R S T ≤ fee R S M ∧ ∀ e ∈ T, hits R (S \ T) e ≤ K := by
  let Q := M.powerset.filter fun T => 8 * fee R S T + 3*C*M.card ≤ 8 * fee R S M + 3*C*T.card
  have hQ : Q.Nonempty := ⟨M,by simp [Q]⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image Q card hQ
  obtain ⟨hTM,hb⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hTM
  refine ⟨T,ht,?_,?_,?_⟩
  · apply card_pos.mp
    by_contra! hz
    rw [show T.card=0 by omega, mul_zero] at hb
    omega
  · have := Nat.mul_le_mul_left (3*C) (card_le_card ht)
    omega
  · intro e he
    by_contra! hd
    have hts := Subset.trans ht hm
    have h₁ := erase_fee hSymm hts he
    have h₂ := hits_add R hts e
    have h₃ := (hdeg e (hts he)).2
    have hc := card_erase_add_one he
    have h₄ : 3*C * (T.erase e).card + 3*C = 3*C*T.card := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,hc]
    have hqt : T.erase e ∈ Q := by
      exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) ht),by omega⟩
    have := hmin _ hqt
    omega

theorem lower_standard (hSymm : ∀ e f, R e f → R f e)
    (hcrit : Critical R C S)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hC : 10 ≤ C) (hm : M ⊆ S) (hbig : C ≤ 2*M.card)
    {θ : ℝ} (hlo : 86/100 ≤ θ) (hhi : θ < 1)
    (hfee : (fee R S M : ℝ) < θ*(1-θ)*(C:ℝ)^2)
    (h : Parts R M P) : θ*C < (P.card:ℝ) := by
  let k := ⌊θ*C⌋₊
  have hc : (10:ℝ) ≤ C := by exact_mod_cast hC
  have hz : 0 ≤ θ*C := mul_nonneg (by linarith) (by positivity)
  have h₁ : (k:ℝ) ≤ θ*C := Nat.floor_le hz
  have h₂ : θ*C < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (86:ℝ)*C ≤ 100*(θ*C) := by nlinarith
  have h₄ : θ*C ≤ (C:ℝ) := by nlinarith
  have h₅ : 3*C ≤ 4*k := by
    have : (3:ℝ)*C ≤ 4*k := by linarith
    exact_mod_cast this
  have hk : 2*(C+1-k) ≤ k := by omega
  have hp : k ≤ C := by exact_mod_cast h₁.trans h₄
  have hf : fee R S M < k*(C+1-k) := by
    have hh : (fee R S M : ℝ) < k*((C:ℝ)+1-k) := by
      apply hfee.trans_le
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
        (show 0 ≤ θ*C+(k:ℝ)-C by linarith)]
    have hkc : (↑(C+1-k) : ℝ) = (C:ℝ)+1-k := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← hkc] at hh
    exact_mod_cast hh
  have hcost : 8 * fee R S M < 3*C*M.card := by
    have hm' : (C:ℝ) ≤ 2*M.card := by exact_mod_cast hbig
    have hw : θ*(1-θ) ≤ 3/16 := by nlinarith
    have hu := mul_le_mul_of_nonneg_right hw (sq_nonneg (C:ℝ))
    have : (8:ℝ)*fee R S M < 3*C*M.card := by nlinarith
    exact_mod_cast this
  obtain ⟨T,ht,hne,hft,hv⟩ := peel hSymm hdeg hm hcost h₅
  obtain ⟨Q,hQ,hqp⟩ := h.trim ht
  have hq := high_count hSymm hcrit (Subset.trans ht hm) hne hQ hk (hft.trans_lt hf) hv
  have : (k:ℝ)+1 ≤ P.card := by exact_mod_cast Nat.succ_le_of_lt (hq.trans_le hqp)
  exact h₂.trans_le this

end RD.Tr

end

/- TrSmall -/

section

open scoped Classical
open Finset

namespace RD.Tr

variable {E : Type} {R : E → E → Prop} {S M T X : Finset E}
  {P Y : Finset (Finset E)} {C : ℕ}

private theorem many (hP : Parts R M P) (hY : Y ⊆ P)
    (hNe : Y.Nonempty) (hy : ∀ A ∈ Y, C+1 ≤ Y.card + ∑ e ∈ A, hits R (S \ M) e)
    (hC : 10 ≤ C) (hcost : ∀ e ∈ M, 8 * hits R (S \ M) e ≤ 3 * C)
    (hfee : 500*fee R S M ≤ 21*C^2) :
    94*C < 100*Y.card ∧ (C+1-P.card)*P.card ≤ fee R S M := by
  obtain ⟨A,hA⟩ := hNe
  have h₁ : 8 * (∑ e ∈ A, hits R (S \ M) e) ≤ 6*C := by
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun e he => hcost e (hP.sub A (hY hA) he))).trans ?_
    simpa [← mul_assoc] using (Nat.mul_le_mul_right (3*C) (hP.size A (hY hA)))
  have h₂ := hy _ hA
  have hp := hP.lower (S := S) (n := C+1-Y.card) hY (fun A hA => by
    have := hy A hA
    omega)
  have hb : 94*C < 100*Y.card := by
    by_contra! hw
    zify at hfee
    have hn := Nat.sub_add_cancel (show Y.card ≤ C+1 by omega)
    zify at hp hn
    nlinarith only [hp, hfee, congrArg (fun t : ℤ => (Y.card:ℤ) * t) hn,
      mul_nonneg (show (0:ℤ) ≤ 100*Y.card-6*C by omega)
        (show (0:ℤ) ≤ 94*C-100*Y.card by omega),
      show (10:ℤ) ≤ C by omega]
  refine ⟨hb,?_⟩
  have hc := card_le_card hY
  by_cases hw : P.card ≤ C+1
  · have hn := Nat.sub_add_cancel (show Y.card ≤ C+1 by omega)
    have hn' := Nat.sub_add_cancel hw
    zify at hp hn hn' ⊢
    nlinarith only [hp, congrArg (fun t : ℤ => (Y.card:ℤ) * t) hn,
      congrArg (fun t : ℤ => (P.card:ℤ) * t) hn',
      mul_nonneg (show (0:ℤ) ≤ P.card-Y.card by omega)
        (show (0:ℤ) ≤ P.card+Y.card-C-1 by omega)]
  · simp [show C+1-P.card=0 by omega]

private theorem count_covered (hP : Parts R M P) (hY : Y ⊆ P)
    (hb : Block R M T X P.card) (h : ∀ e ∈ X, {e} ∉ Y) :
    X.card ≤ (M.card-T.card)+(P.card-Y.card) := by
  let I := X.filter (fun e => {e} ∈ P)
  have hI : I.card ≤ (P \ Y).card := by
    refine card_le_card_of_injOn (fun e => {e}) ?_ ?_
    · intro e he
      obtain ⟨hx,hp⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨hp,h e hx⟩
    · intro i _ j _ hij
      simpa using hij
  have hw : ∀ e : ↥(X \ I), ∃ z ∈ M \ T, ∃ A ∈ P, e.val ∈ A ∧ z ∈ A := by
    intro e
    obtain ⟨he,hne⟩ := mem_sdiff.mp e.property
    obtain ⟨A,hA,hea⟩ := hP.cover _ (hb.sub (hb.inner he))
    by_contra! hnone
    apply hne
    refine mem_filter.mpr ⟨he,?_⟩
    suffices hh : A = {e.val} by rwa [← hh]
    ext z
    rw [mem_singleton]
    refine ⟨fun hz => ?_, fun h => h.symm ▸ hea⟩
    by_contra hz'
    have hnt : z ∉ T := fun hzt => hP.sep A hA e.val hea z hz (Ne.symm hz') (hb.all _ he z hzt)
    exact hnone z (mem_sdiff.mpr ⟨hP.sub _ hA hz,hnt⟩) A hA hea hz
  choose z hz h using hw
  have hinj : Function.Injective (fun e => (⟨z e,hz e⟩ : ↥(M \ T))) := by
    intro e f hef
    have heq : z e = z f := congrArg Subtype.val hef
    obtain ⟨A,hA,he,hze⟩ := h e
    obtain ⟨B,hB,hf,hzf⟩ := h f
    have heq' := hP.uniq A hA B hB (z f) (heq ▸ hze) hzf
    subst B
    apply Subtype.ext
    by_contra hne
    exact hP.sep A hA _ he _ hf hne
      (hb.all _ (mem_sdiff.mp e.property).1 _ (hb.inner (mem_sdiff.mp f.property).1))
  have hx : (X \ I).card ≤ (M \ T).card := by
    simpa using Fintype.card_le_of_injective _ hinj
  rw [card_sdiff_of_subset (show I ⊆ X from filter_subset _ _),
    card_sdiff_of_subset hb.sub] at hx
  rw [card_sdiff_of_subset hY] at hI
  omega

theorem small (hRefl : ∀ e ∈ S, R e e) (hSymm : ∀ e f, R e f → R f e)
    (hcrit : Critical R C S)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hC : 10 ≤ C) (hM : M ⊆ S) (hsmall : M.card*2 ≤ 3*C) (hne : M.Nonempty)
    (hcost : ∀ e ∈ M, 8 * hits R (S \ M) e ≤ 3 * C)
    (hfee : 500*fee R S M ≤ 21*C^2) :
    ∃ (L : ℕ) (T X : Finset E), Block R M T X L ∧ 94*C < 100*L ∧
      (C+1-L)*L ≤ fee R S M ∧ ∃ e ∈ X, C+1 ≤ L + hits R (S \ M) e := by
  obtain ⟨P,hP,hmin⟩ := best_parts R M
  obtain ⟨Y,hY,hn,hy⟩ := bad hSymm hcrit hM hne hP
  obtain ⟨hL,hf⟩ := many hP hY hn hy hC hcost hfee
  have hle := card_le_card hY
  obtain ⟨T,X,hb⟩ := block_of_min hRefl hSymm hdeg hC hM hsmall hmin
    (by omega) (.inr (by omega))
  refine ⟨P.card,T,X,hb,by omega,hf,?_⟩
  by_contra! hw
  have hh : ∀ e ∈ X, {e} ∉ Y := by
    intro e he hy'
    have h₁ := hy _ hy'
    rw [sum_singleton] at h₁
    have := hw e he
    omega
  have h₁ := count_covered hP hY hb hh
  have h₂ := card_le_card hb.sub
  have h₃ := hb.size
  obtain ⟨e,he⟩ := hb.nonempty
  have h₄ := (hdeg _ (hM (hb.sub (hb.inner he)))).2
  have h₅ : T.card ≤ hits R S e :=
    card_le_card fun f hf => mem_filter.mpr ⟨hM (hb.sub hf),hb.all e he f hf⟩
  omega

end RD.Tr

end

/- TrAll -/

section

open scoped Classical
open Finset

namespace RD

theorem barrierAlt {E : Type} {R : E → E → Prop} {C : ℕ} {S M : Finset E}
    (hRefl : ∀ e ∈ S, R e e)
    (hSymm : ∀ e f, R e f → R f e)
    (hcrit : Critical R C S)
    (hdeg : ∀ e ∈ S, C+1 ≤ hits R S e ∧ 8*hits R S e ≤ 9*C)
    (hC : 10 ≤ C) (hM : M ⊆ S) (hsmall : M.card*2 ≤ 3*C)
    (hbig : C ≤ 2*M.card) {θ : ℝ}
    (hlo : 86/100 ≤ θ) (hhi : θ < 1) (hcase : 15 ≤ C ∨ 90/100 ≤ θ)
    (hfee : (fee R S M : ℝ) < θ*(1-θ)*(C:ℝ)^2) :
    ∃ (L : ℕ) (T X : Finset E), Block R M T X L ∧ θ*C < (L:ℝ) := by
  obtain ⟨P,hP,hmin⟩ := Tr.best_parts R M
  have hp := Tr.lower_standard hSymm hcrit hdeg hC hM hbig hlo hhi hfee hP
  have hn : 0 ≤ (C:ℝ) := by positivity
  have h₀ : 86*C < 100*P.card := by
    have : (86:ℝ)*C < 100*P.card := by nlinarith
    exact_mod_cast this
  have h₁ : 15 ≤ C ∨ 90*C < 100*P.card := by
    rcases hcase with h|h
    · exact .inl h
    right
    have : (90:ℝ)*C < 100*P.card := by nlinarith
    exact_mod_cast this
  obtain ⟨T,X,hb⟩ := Tr.block_of_min hRefl hSymm hdeg hC hM hsmall hmin h₀ h₁
  exact ⟨P.card,T,X,hb,hp⟩

theorem barrier : Barrier := by
  intro E R C S M hRefl hSymm hcrit hdeg hC hM hsmall hbig θ hlo hhi hfee
  exact barrierAlt hRefl hSymm hcrit hdeg (by omega) hM hsmall hbig hlo hhi (.inl hC) hfee

theorem barrierSmall : BarrierSmall := by
  intro E R C S M hRefl hSymm hcrit hdeg hC hM hsmall hne hcost hfee
  exact Tr.small hRefl hSymm hcrit hdeg hC hM hsmall hne hcost hfee

end RD

end
