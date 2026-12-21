/-
Copyright 2025-2026 The Formal Conjectures Authors.
Modifications copyright 2026 chanatunbuilds.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

/-!
# WOWII Conjecture 392e is false

Written on the Wall II (E. DeLaViña, conjectures of Graffiti.pc), Conjecture 392e, claims that
for every simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |A_d|,$$
where $\gamma_2(G)$ is the 2-domination number (the least size of a set $D$ such that every vertex
outside $D$ has at least two neighbours in $D$), $\mu(H)$ is the matching number of $H$,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, $A_2$ is the set of vertices of
degree two, and $A_d$ is the set of vertices of minimum degree.

The statement below is the formal statement of google-deepmind/formal-conjectures
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture392e.lean`, commit 8d74a57), negated.
Its three definitions are copied from that repository's `FormalConjecturesForMathlib`; only
their namespace changes, because a Palomar statement may import only Lean core and Mathlib.
-/

@[expose] public section

namespace WOWII392e

section Domination
variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

end Domination

section Matching
variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : SimpleGraph.Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end Matching

open scoped Classical in
/-- WOWII Conjecture 392e is false: some connected graph on more than two vertices has
$\gamma_2(G) > \mu(G) + \mu(G[N(A_2)]) + |A_d|$. -/
theorem not_conjecture392e :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (kDominationNumber G 2 : ℝ) ≤
        matchingNumber G + matchingNumber (G.induce (↑(N A2) : Set α)) + Ad.card := by
  sorry

end WOWII392e
