/-
Copyright 2026 Ronak Patel (Avon Labs)
Modifications copyright 2026 chanatunbuilds.
SPDX-License-Identifier: Apache-2.0

The graph and the block-counting argument below follow Ronak Patel's formalization
github.com/ronak14p/wowii-392e-lean (commit 6f8839e), licensed under Apache-2.0; this file
adapts them to the 3-arm member of his family and to the formal-conjectures definitions.
-/
module

public import WOWII392e.Bridge

/-!
# Ronak Patel's 31-vertex counterexample to WOWII Conjecture 392e

The 3-arm member of Ronak Patel's family: $\gamma_2 = 17$, the matching number is at most 14,
the induced graph on $N(A_2)$ has no edges, and $|A_d| = 2$, so $17 > 14 + 0 + 2$.
-/

@[expose] public section

open Finset SimpleGraph

namespace WOWII392e

namespace Arms3


abbrev Slot := Fin 9
abbrev Vertex := (Fin 3 × Slot) ⊕ Fin 4
def arm (i : Fin 3) (x : Slot) : Vertex := .inl (i,x)
def core (x : Fin 4) : Vertex := .inr x
def row (x : Slot) : Finset Slot :=
  #[{4,5}, {5,6,8}, {6,7,8}, {6,7,8}, {0,7}, {0,1}, {1,2,3}, {2,3,4}, {1,2,3}][x.val]!
def spine (a b : Fin 4) : Prop := (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)
def relation : Vertex → Vertex → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ y ∈ row x
  | .inl (_,x), .inr b | .inr b, .inl (_,x) => x = 0 ∧ b = 0
  | .inr a, .inr b => spine a b
instance (v w : Vertex) : Decidable (relation v w) := by
  rcases v with ⟨i,x⟩|a <;> rcases w with ⟨j,y⟩|b <;> simp only [relation,spine] <;> infer_instance
def graph : SimpleGraph Vertex where
  Adj := relation
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (relation x y))

def height : Vertex → ℕ
  | .inl (_,x) => #[1,3,4,4,2,2,4,3,4][x.val]!
  | .inr a => if a = 0 then 0 else if a = 1 then 1 else 2
theorem connected : graph.Connected := by
  have descend : ∀ x, x ≠ core 0 → ∃ y, graph.Adj x y ∧ height y < height x := by decide +kernel
  have path (x : Vertex) : graph.Reachable x (core 0) := by
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases eq : x = core 0
      · subst x; exact .refl _
      obtain ⟨y,hy,lt⟩ := descend x eq
      exact hy.reachable.trans (ih y lt)
  exact {preconnected := fun x y => (path x).trans (path y).symm, nonempty := ⟨core 0⟩}

def localCondition (B : Finset Slot) := ∀ x : Slot, x ≠ 0 → x ∉ B → 2 ≤ (row x ∩ B).card
instance (B : Finset Slot) : Decidable (localCondition B) := by unfold localCondition; infer_instance
theorem local_count : ∀ B : Finset Slot, localCondition B → 5 ≤ B.card := by decide +kernel
def selected (D : Finset Vertex) (i : Fin 3) := univ.filter fun x => arm i x ∈ D

theorem neighbor_local (i : Fin 3) (x : Slot) (hx : x ≠ 0) (y : Vertex)
    (h : graph.Adj (arm i x) y) : ∃ z ∈ row x, y = arm i z := by
  rcases y with ⟨j,z⟩|a
  · change i = j ∧ z ∈ row x at h
    obtain ⟨rfl,hz⟩ := h
    exact ⟨z,hz,rfl⟩
  · exact False.elim (hx h.1)

theorem count_block (D : Finset Vertex) (dom : IsKDominating graph 2 D) (i : Fin 3) :
    5 ≤ (selected D i).card := by
  apply local_count
  intro x hx hout
  have out : arm i x ∉ D := fun h => hout (by simp [selected,h])
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (dom _ out)
  rw [mem_filter] at ha hb
  obtain ⟨u,hu,rfl⟩ := neighbor_local i x hx a ha.2
  obtain ⟨v,hv,rfl⟩ := neighbor_local i x hx b hb.2
  exact one_lt_card.mpr ⟨u,mem_inter.mpr ⟨hu,by simpa [selected] using ha.1⟩,
    v,mem_inter.mpr ⟨hv,by simpa [selected] using hb.1⟩,fun e => ne (congrArg (arm i) e)⟩

theorem leaf_in (D : Finset Vertex) (dom : IsKDominating graph 2 D) (v : Fin 4)
    (hv : v = 2 ∨ v = 3) : core v ∈ D := by
  by_contra out
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (dom _ out)
  rw [mem_filter] at ha hb
  have onlyNeighbor : ∀ (w : Fin 4), w = 2 ∨ w = 3 → ∀ x, graph.Adj (core w) x → x = core 1 := by
    decide +kernel
  exact ne ((onlyNeighbor v hv a ha.2).trans (onlyNeighbor v hv b hb.2).symm)

theorem lower : 17 ≤ kDominationNumber graph 2 := by
  apply le_csInf (s := {n | ∃ D : Finset Vertex, IsKDominating graph 2 D ∧ D.card = n})
  · exact ⟨_,univ,(fun v out => False.elim (out (mem_univ v))),rfl⟩
  rintro _ ⟨D,dom,rfl⟩
  let w (x : Vertex) : ℕ := if x ∈ D then 1 else 0
  have all : D.card = ∑ x : Vertex, w x := by simp [w]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at all
  have blocks : ∑ _ : Fin 3, 5 ≤ ∑ i : Fin 3, ∑ x : Slot, w (arm i x) := by
    apply sum_le_sum
    intro i _
    simpa [selected,w] using count_block D dom i
  have end1 := leaf_in D dom 2 (Or.inl rfl)
  have end2 := leaf_in D dom 3 (Or.inr rfl)
  have tailSum : 2 ≤ ∑ x : Fin 4, w (core x) := by
    have enumerated : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
    rw [enumerated]
    simp (disch := decide) only [sum_insert,sum_singleton]
    have h2 : w (core 2) = 1 := by simp [w,end1]
    have h3 : w (core 3) = 1 := by simp [w,end2]
    omega
  change D.card = (∑ i : Fin 3, ∑ x : Slot, w (arm i x)) + ∑ x : Fin 4, w (core x) at all
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at blocks
  omega

def degreeValue : Vertex → ℕ
  | .inl (_,x) => if x = 4 ∨ x = 5 then 2 else 3
  | .inr a => if a = 0 then 4 else if a = 1 then 3 else 1
theorem degrees : ∀ x, graph.degree x = degreeValue x := by decide +kernel
/- ### Matching number ≤ 14 (Tutte–Berge with tutte = {core 0}) -/

def tutte : Finset Vertex := {core 0}

/-- Components of G − tutte: arm i ↦ i, cores 1..3 ↦ 3, core 0 ↦ 4 (in tutte). -/
def comp : Vertex → Fin 5
  | .inl (i,_) => ⟨i.val, by omega⟩
  | .inr a => if a = 0 then 4 else 3

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
theorem edge_comp : ∀ u v : Vertex, graph.Adj u v ∧ u ∉ tutte ∧ v ∉ tutte →
    comp u = comp v ∧ comp u ≠ 4 := by decide +kernel

theorem S_card : tutte.card = 1 := by decide
theorem comp_size : ∀ c : Fin 4,
    (univ.filter fun v : Vertex => v ∉ tutte ∧ comp v = c.castSucc).card ≤ if c = 3 then 3 else 9 := by
  decide +kernel

section
variable {k : ℕ} (f : (Fin k × Bool) ↪ Vertex)
  (hf : ∀ i, graph.Adj (f (i,false)) (f (i,true)))
include hf

def touch : Finset (Fin k) := univ.filter fun i => f (i,false) ∈ tutte ∨ f (i,true) ∈ tutte
def inside (c : Fin 5) : Finset (Fin k) :=
  univ.filter fun i => f (i,false) ∉ tutte ∧ f (i,true) ∉ tutte ∧ comp (f (i,false)) = c

omit hf in
theorem touch_le : (touch f).card ≤ 1 := by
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

theorem inside_le (c : Fin 5) :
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
    touch f ∪ inside f 0 ∪ inside f 1 ∪ inside f 2 ∪ inside f 3 := by
  intro i _
  by_cases t : f (i,false) ∈ tutte ∨ f (i,true) ∈ tutte
  · simp [touch, t]
  · simp only [not_or] at t
    have := edge_comp _ _ ⟨hf i, t.1, t.2⟩
    have h4 := this.2
    simp only [touch, inside, mem_union, mem_filter, mem_univ, true_and]
    generalize comp (f (i,false)) = c at h4 ⊢
    fin_cases c <;> simp_all

theorem k_le : k ≤ 14 := by
  classical
  have h := card_le_card (cover f hf)
  have u0 := card_union_le (touch f ∪ inside f 0 ∪ inside f 1 ∪ inside f 2) (inside f 3)
  have u1 := card_union_le (touch f ∪ inside f 0 ∪ inside f 1) (inside f 2)
  have u2 := card_union_le (touch f ∪ inside f 0) (inside f 1)
  have u3 := card_union_le (touch f) (inside f 0)
  have t := touch_le f
  have a0 := (inside_le f hf 0).trans (comp_size 0)
  have a1 := (inside_le f hf 1).trans (comp_size 1)
  have a2 := (inside_le f hf 2).trans (comp_size 2)
  have a3 := (inside_le f hf 3).trans (comp_size 3)
  simp only [show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, ite_false, ite_true] at a0 a1 a2 a3
  rw [card_univ, Fintype.card_fin] at h
  omega
end


theorem minDeg : graph.minDegree = 1 := by
  apply le_antisymm
  · have := graph.minDegree_le_degree (core 2)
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
  have hm : matchingNumber graph ≤ ((14 : ℕ) : ℝ) := matching_le 14 (fun n f hf => k_le f hf)
  refine absurd H (not_le.mpr (lt_of_le_of_lt (add_le_add (add_le_add hm
    (induced_le_zero _ ?_)) (le_of_eq (congrArg (fun n : ℕ => (n : ℝ)) ad_card))) ?_))
  · intro x hx y hy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, degrees] at hx hy
    obtain ⟨u,hu,hux⟩ := hx
    obtain ⟨w,hw,hwy⟩ := hy
    exact nA2_indep x y ⟨u, hu, hux⟩ ⟨w, hw, hwy⟩
  · have : (17 : ℝ) ≤ kDominationNumber graph 2 := by exact_mod_cast lower
    push_cast
    linarith

end Arms3

end WOWII392e
