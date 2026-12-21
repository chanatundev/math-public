/-
Copyright 2025-2026 The Formal Conjectures Authors.
Modifications copyright 2026 chanatunbuilds.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Definitions used in the statement of WOWII Conjecture 392e

These three definitions are copied unchanged, apart from their namespace, from
google-deepmind/formal-conjectures at commit 8d74a57
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean`).
`Challenge.lean` repeats them verbatim; `lake comparator` checks that the two copies agree.

The `Decidable` instance below is used only by the proof development.
-/

@[expose] public section

namespace WOWII392e

section Domination
variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (IsKDominating G k D) := by
  unfold IsKDominating; infer_instance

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
/-- The statement of WOWII Conjecture 392e, exactly as in `Challenge.lean` but without the
negation. The proof development refutes this proposition. -/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card α →
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (kDominationNumber G 2 : ℝ) ≤
      matchingNumber G + matchingNumber (G.induce (↑(N A2) : Set α)) + Ad.card

end WOWII392e
