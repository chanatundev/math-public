/-
Copyright 2026 chanatunbuilds.
SPDX-License-Identifier: Apache-2.0
-/
module

public import WOWII392e.Defs

/-!
# Matching-number bounds from injective edge lists

A matching with `n` edges gives an injective map `Fin n × Bool ↪ V` whose two ends of each
`i` are adjacent. Bounding the size of such maps bounds `matchingNumber`.
-/

@[expose] public section

open Finset SimpleGraph

namespace WOWII392e

section Bridge
variable {V : Type} {G : SimpleGraph V}

/-- Edges of a matching, listed as ordered pairs, give an injective map. -/
theorem matching_card_le (K : ℕ)
    (hK : ∀ n (f : Fin n × Bool ↪ V), (∀ i, G.Adj (f (i,false)) (f (i,true))) → n ≤ K)
    (M : G.Subgraph) (hM : M.IsMatching) {_ : Fintype M.edgeSet} :
    M.edgeSet.toFinset.card ≤ K := by
  classical
  have hex : ∀ e : Sym2 V, ∃ p : V × V, s(p.1, p.2) = e :=
    fun e => Sym2.ind (fun a b => ⟨(a,b), rfl⟩) e
  choose pick hpick using hex
  let E := M.edgeSet.toFinset
  let eqv : Fin E.card ≃ E := E.equivFin.symm
  let a : Fin E.card → V := fun i => (pick (eqv i).1).1
  let b : Fin E.card → V := fun i => (pick (eqv i).1).2
  have hab : ∀ i, s(a i, b i) = (eqv i).1 := fun i => hpick _
  have hadj : ∀ i, M.Adj (a i) (b i) := by
    intro i
    have h1 := (eqv i).2
    rw [Set.mem_toFinset, ← hab i] at h1
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp h1
  have same : ∀ i j v w w', M.Adj v w → s(v,w) = (eqv i).1 → M.Adj v w' →
      s(v,w') = (eqv j).1 → i = j := by
    intro i j v w w' h1 e1 h2 e2
    have := hM.eq_of_adj_left h1 h2
    subst this
    exact eqv.injective (Subtype.ext (e1.symm.trans e2))
  let g : Fin E.card × Bool → V := fun ib => if ib.2 then b ib.1 else a ib.1
  have inj : Function.Injective g := by
    rintro ⟨i, c⟩ ⟨j, d⟩ hij
    have hji : i = j := by
      cases c <;> cases d <;> simp only [g, ite_true, ite_false, Bool.false_eq_true] at hij
      · exact same i j (a i) (b i) (b j) (hadj i) (hab i)
          (by rw [hij]; exact hadj j) (by rw [hij]; exact hab j)
      · exact same i j (a i) (b i) (a j) (hadj i) (hab i)
          (by rw [hij]; exact (hadj j).symm) (by rw [hij, Sym2.eq_swap]; exact hab j)
      · exact same i j (b i) (a i) (b j) (hadj i).symm (by rw [Sym2.eq_swap]; exact hab i)
          (by rw [hij]; exact hadj j) (by rw [hij]; exact hab j)
      · exact same i j (b i) (a i) (a j) (hadj i).symm (by rw [Sym2.eq_swap]; exact hab i)
          (by rw [hij]; exact (hadj j).symm) (by rw [hij, Sym2.eq_swap]; exact hab j)
    subst hji
    cases c <;> cases d
    · rfl
    · simp only [g, ite_true, ite_false, Bool.false_eq_true] at hij
      exact absurd hij (hadj i).ne
    · simp only [g, ite_true, ite_false, Bool.false_eq_true] at hij
      exact absurd hij.symm (hadj i).ne
    · rfl
  have := hK E.card ⟨g, inj⟩ (fun i => M.adj_sub (hadj i))
  exact this

theorem matching_le {_ : Fintype V} {_ : DecidableRel G.Adj} (K : ℕ)
    (hK : ∀ n (f : Fin n × Bool ↪ V), (∀ i, G.Adj (f (i,false)) (f (i,true))) → n ≤ K) :
    matchingNumber G ≤ K := by
  unfold matchingNumber
  apply csSup_le
  · refine ⟨_, ⊥, fun v hv => absurd hv (by simp), rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    dsimp only
    exact Nat.cast_le.mpr (matching_card_le K hK M hM)

theorem induced_le_zero (s : Set V)
    {_ : Fintype s} {_ : DecidableRel (G.induce s).Adj}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) : matchingNumber (G.induce s) ≤ 0 := by
  have h : matchingNumber (G.induce s) ≤ ((0 : ℕ) : ℝ) :=
    matching_le (G := G.induce s) 0 (fun n f hf => by
    by_contra hn
    have h0 := hf ⟨0, by omega⟩
    exact hs _ (f (⟨0, by omega⟩, false)).2 _ (f (⟨0, by omega⟩, true)).2 h0)
  simpa using h

end Bridge

end WOWII392e
