/-
Copyright 2026 chanatunbuilds.
SPDX-License-Identifier: Apache-2.0
-/
module

public import WOWII392e.Bridge

/-!
# A 27-vertex counterexample to WOWII Conjecture 392e

The graph has 27 vertices and 35 edges (graph6 `ZpCOYCL_??_@?A????G?@?@C??g?_???C??A???G???_??A???B???O_??@g`).
It was obtained by deleting vertices and edges from a member of Ronak Patel's family of
counterexamples (github.com/ronak14p/wowii-392e-lean). Here $\gamma_2 = 15$, the matching number
is 12, the induced graph on $N(A_2)$ has no edges, and two vertices have the minimum degree 1, so
$15 > 12 + 0 + 2$. The file proves $\gamma_2 \ge 15$, $\mu \le 12$, $\mu(G[N(A_2)]) \le 0$
and $|A_d| = 2$, which suffices.
-/

@[expose] public section

open Finset SimpleGraph

namespace WOWII392e

namespace Small27


abbrev Vertex := Fin 9 ⊕ Fin 8 ⊕ Fin 9 ⊕ Unit

/-- Position of each vertex in the graph6 labelling (0..26). -/
def idx : Vertex → ℕ
  | .inl a => a.val
  | .inr (.inl b) => 10 + b.val
  | .inr (.inr (.inl c)) => 18 + c.val
  | .inr (.inr (.inr _)) => 9

/-- Neighbour lists in the graph6 labelling. -/
def nbrs : List (List ℕ) :=
  [[1,2,9],[0,7],[0,3],[2,4,5],[3,6,8],[3,6,8],[4,5,7],[1,6,8],[4,5,7],
   [0,10,18],[9,11,12],[10,16],[10],[14],[13,15,17],[14,16],[11,15,17],[14,16],
   [9,19,20],[18,25],[18,21],[20,22,23],[21,24,26],[21,24,26],[22,23,25],
   [19,24,26],[22,23,25]]

def relation (v w : Vertex) : Prop := idx w ∈ nbrs.getD (idx v) []
instance (v w : Vertex) : Decidable (relation v w) := by unfold relation; infer_instance

def graph : SimpleGraph Vertex where
  Adj := relation
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (relation x y))

def hub : Vertex := .inr (.inr (.inr ()))

/- ### Connectivity -/

/-- Distance to the hub. -/
def height (v : Vertex) : ℕ :=
  [1,2,2,3,4,4,4,3,4,0,1,2,2,6,5,4,3,4,1,2,2,3,4,4,4,3,4].getD (idx v) 0

theorem connected : graph.Connected := by
  have descend : ∀ x, x ≠ hub → ∃ y, graph.Adj x y ∧ height y < height x := by decide +kernel
  have path (x : Vertex) : graph.Reachable x hub := by
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases eq : x = hub
      · subst x; exact .refl _
      obtain ⟨y,hy,lt⟩ := descend x eq
      exact hy.reachable.trans (ih y lt)
  exact {preconnected := fun x y => (path x).trans (path y).symm, nonempty := ⟨hub⟩}

/- ### Lower bound γ₂ ≥ 15 -/

def condA (B : Finset (Fin 9)) : Prop := ∀ x : Fin 9, x ≠ 0 → x ∉ B →
  2 ≤ (B.filter fun z => graph.Adj (.inl x) (.inl z)).card
def condB (B : Finset (Fin 8)) : Prop := ∀ x : Fin 8, x ≠ 0 → x ∉ B →
  2 ≤ (B.filter fun z => graph.Adj (.inr (.inl x)) (.inr (.inl z))).card
def condC (B : Finset (Fin 9)) : Prop := ∀ x : Fin 9, x ≠ 0 → x ∉ B →
  2 ≤ (B.filter fun z => graph.Adj (.inr (.inr (.inl x))) (.inr (.inr (.inl z)))).card
instance (B : Finset (Fin 9)) : Decidable (condA B) := by unfold condA; infer_instance
instance (B : Finset (Fin 8)) : Decidable (condB B) := by unfold condB; infer_instance
instance (B : Finset (Fin 9)) : Decidable (condC B) := by unfold condC; infer_instance

theorem countA : ∀ B : Finset (Fin 9), condA B → 5 ≤ B.card := by decide +kernel
theorem countB : ∀ B : Finset (Fin 8), condB B → 5 ≤ B.card := by decide +kernel
theorem countC : ∀ B : Finset (Fin 9), condC B → 5 ≤ B.card := by decide +kernel

theorem localA : ∀ x : Fin 9, x ≠ 0 → ∀ y : Vertex, graph.Adj (.inl x) y →
    ∃ z : Fin 9, y = .inl z := by decide +kernel
theorem localB : ∀ x : Fin 8, x ≠ 0 → ∀ y : Vertex, graph.Adj (.inr (.inl x)) y →
    ∃ z : Fin 8, y = .inr (.inl z) := by decide +kernel
theorem localC : ∀ x : Fin 9, x ≠ 0 → ∀ y : Vertex, graph.Adj (.inr (.inr (.inl x))) y →
    ∃ z : Fin 9, y = .inr (.inr (.inl z)) := by decide +kernel

/-- If the neighbours of every non-port vertex of a block stay inside the block,
a 2-dominating set restricts to a set satisfying the block's local condition. -/
theorem block {k : ℕ} (e : Fin (k+1) ↪ Vertex) (D : Finset Vertex) (dom : IsKDominating graph 2 D)
    (loc : ∀ x : Fin (k+1), x ≠ 0 → ∀ y : Vertex, graph.Adj (e x) y → ∃ z, y = e z) :
    ∀ x : Fin (k+1), x ≠ 0 → x ∉ (univ.filter fun z => e z ∈ D) →
      2 ≤ ((univ.filter fun z => e z ∈ D).filter fun z => graph.Adj (e x) (e z)).card := by
  intro x hx hout
  have out : e x ∉ D := fun h => hout (by simp [h])
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (dom _ out)
  rw [mem_filter] at ha hb
  obtain ⟨u,rfl⟩ := loc x hx a ha.2
  obtain ⟨v,rfl⟩ := loc x hx b hb.2
  exact one_lt_card.mpr ⟨u, by simp [ha.1, ha.2], v, by simp [hb.1, hb.2],
    fun h => ne (congrArg e h)⟩

def eA : Fin 9 ↪ Vertex := ⟨Sum.inl, Sum.inl_injective⟩
def eB : Fin 8 ↪ Vertex := ⟨fun b => .inr (.inl b), fun _ _ h => by simpa using h⟩
def eC : Fin 9 ↪ Vertex := ⟨fun c => .inr (.inr (.inl c)), fun _ _ h => by simpa using h⟩

theorem lower : 15 ≤ kDominationNumber graph 2 := by
  apply le_csInf (s := {n | ∃ D : Finset Vertex, IsKDominating graph 2 D ∧ D.card = n})
  · exact ⟨_,univ,(fun v out => False.elim (out (mem_univ v))),rfl⟩
  rintro _ ⟨D,dom,rfl⟩
  have hA := countA _ (block eA D dom localA)
  have hB := countB _ (block eB D dom localB)
  have hC := countC _ (block eC D dom localC)
  let w (x : Vertex) : ℕ := if x ∈ D then 1 else 0
  have all : D.card = ∑ x : Vertex, w x := by simp [w]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at all
  have sA : 5 ≤ ∑ x : Fin 9, w (.inl x) := hA.trans (le_of_eq (by rw [card_filter]; rfl))
  have sB : 5 ≤ ∑ x : Fin 8, w (.inr (.inl x)) := hB.trans (le_of_eq (by rw [card_filter]; rfl))
  have sC : 5 ≤ ∑ x : Fin 9, w (.inr (.inr (.inl x))) :=
    hC.trans (le_of_eq (by rw [card_filter]; rfl))
  omega

/- ### Degrees, minimum-degree vertices, and N(A₂) -/

def degreeValue (v : Vertex) : ℕ := (nbrs.getD (idx v) []).length
theorem degrees : ∀ x, graph.degree x = degreeValue x := by decide +kernel

/- ### Matching number ≤ 12 (Tutte–Berge with tutte = {hub, B4, B6}) -/

def tutte : Finset Vertex := {hub, .inr (.inl 4), .inr (.inl 6)}

/-- Components of G − tutte: 0 = block A, 1 = block C, 2 = {B0,B1,B2}, 3 = anything else. -/
def comp : Vertex → Fin 4
  | .inl _ => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inl b) => if b.val ≤ 2 then 2 else 3
  | .inr (.inr (.inr _)) => 3

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
theorem edge_comp : ∀ u v : Vertex, graph.Adj u v ∧ u ∉ tutte ∧ v ∉ tutte →
    comp u = comp v ∧ comp u ≠ 3 := by decide +kernel

theorem S_card : tutte.card = 3 := by decide
theorem comp_size0 : (univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = 0).card = 9 := by decide
theorem comp_size1 : (univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = 1).card = 9 := by decide
theorem comp_size2 : (univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = 2).card = 3 := by decide

section
variable {k : ℕ} (f : (Fin k × Bool) ↪ Vertex)
  (hf : ∀ i, graph.Adj (f (i,false)) (f (i,true)))
include hf

/-- Edges that meet tutte. -/
def touch : Finset (Fin k) := univ.filter fun i => f (i,false) ∈ tutte ∨ f (i,true) ∈ tutte
/-- Edges inside component c. -/
def inside (c : Fin 4) : Finset (Fin k) :=
  univ.filter fun i => f (i,false) ∉ tutte ∧ f (i,true) ∉ tutte ∧ comp (f (i,false)) = c

omit hf in
theorem touch_le : (touch f).card ≤ 3 := by
  classical
  rw [← S_card]
  let g : Fin k → Vertex := fun i => if f (i,false) ∈ tutte then f (i,false) else f (i,true)
  apply card_le_card_of_injOn g
  · intro i hi
    simp [touch] at hi
    simp only [g]
    split <;> simp_all
  · intro i _ j _ h
    simp only [g] at h
    split at h <;> split at h <;>
      · have := f.injective h
        simp_all

theorem inside_le (c : Fin 4) :
    2 * (inside f c).card ≤ (univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = c).card := by
  classical
  have hmap : ((inside f c) ×ˢ (univ : Finset Bool)).map f ⊆
      univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = c := by
    intro v hv
    simp only [mem_map, mem_product, inside, mem_filter, mem_univ, true_and] at hv
    obtain ⟨⟨i,b⟩,⟨⟨h0,h1,hc⟩,_⟩,rfl⟩ := hv
    have := edge_comp _ _ ⟨hf i, h0, h1⟩
    cases b <;> simp_all
  have := card_le_card hmap
  rw [card_map, card_product, card_univ, Fintype.card_bool] at this
  omega

theorem cover : (univ : Finset (Fin k)) ⊆
    touch f ∪ inside f 0 ∪ inside f 1 ∪ inside f 2 := by
  intro i _
  by_cases t : f (i,false) ∈ tutte ∨ f (i,true) ∈ tutte
  · simp [touch, t]
  · simp only [not_or] at t
    have := edge_comp _ _ ⟨hf i, t.1, t.2⟩
    have h3 := this.2
    simp only [touch, inside, mem_union, mem_filter, mem_univ, true_and]
    generalize comp (f (i,false)) = c at h3 ⊢
    fin_cases c <;> simp_all

theorem k_le : k ≤ 12 := by
  classical
  have h := card_le_card (cover f hf)
  have u1 := card_union_le (touch f ∪ inside f 0 ∪ inside f 1) (inside f 2)
  have u2 := card_union_le (touch f ∪ inside f 0) (inside f 1)
  have u3 := card_union_le (touch f) (inside f 0)
  have t := touch_le f
  have a0 := inside_le f hf 0
  have a1 := inside_le f hf 1
  have a2 := inside_le f hf 2
  rw [comp_size0] at a0
  rw [comp_size1] at a1
  rw [comp_size2] at a2
  rw [card_univ, Fintype.card_fin] at h
  omega
end


theorem minDeg : graph.minDegree = 1 := by
  apply le_antisymm
  · have := graph.minDegree_le_degree (.inr (.inl 2))
    rw [degrees] at this
    exact this.trans (by decide)
  · apply le_minDegree_of_forall_le_degree
    intro v
    rw [degrees]
    revert v
    decide +kernel

theorem ad_card {_ : DecidablePred fun v => graph.degree v = graph.minDegree} :
    (univ.filter fun v => graph.degree v = graph.minDegree).card = 2 := by
  have : (univ.filter fun v => graph.degree v = graph.minDegree) =
      univ.filter fun v => degreeValue v = 1 := by
    ext v; simp [degrees, minDeg]
  rw [this]
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nA2_indep : ∀ x y : Vertex, (∃ u, degreeValue u = 2 ∧ graph.Adj u x) →
    (∃ u, degreeValue u = 2 ∧ graph.Adj u y) → ¬ graph.Adj x y := by decide +kernel

theorem refutes : ¬ Statement := by
  intro h
  have H := @h Vertex _ _ graph _ connected (by decide)
  dsimp only at H
  have hm : matchingNumber graph ≤ ((12 : ℕ) : ℝ) := matching_le 12 (fun n f hf => k_le f hf)
  refine absurd H (not_le.mpr (lt_of_le_of_lt (add_le_add (add_le_add hm
    (induced_le_zero _ ?_)) (le_of_eq (congrArg (fun n : ℕ => (n : ℝ)) ad_card))) ?_))
  · intro x hx y hy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, degrees] at hx hy
    obtain ⟨u,hu,hux⟩ := hx
    obtain ⟨w,hw,hwy⟩ := hy
    exact nA2_indep x y ⟨u, hu, hux⟩ ⟨w, hw, hwy⟩
  · have : (15 : ℝ) ≤ kDominationNumber graph 2 := by exact_mod_cast lower
    push_cast
    linarith

end Small27

end WOWII392e
