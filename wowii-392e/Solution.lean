/-
Copyright 2026 chanatunbuilds.
SPDX-License-Identifier: Apache-2.0
-/
module

public import WOWII392e

/-!
# Proof of the advertised statement

`WOWII392e.Small27.refutes` refutes the statement with a connected graph on 27 vertices and
35 edges. `WOWII392e.Arms3.refutes` refutes it a second time with Ronak Patel's 31-vertex graph.
-/

@[expose] public section

namespace WOWII392e

open scoped Classical in
theorem not_conjecture392e :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (kDominationNumber G 2 : ℝ) ≤
        matchingNumber G + matchingNumber (G.induce (↑(N A2) : Set α)) + Ad.card :=
  Small27.refutes

end WOWII392e
