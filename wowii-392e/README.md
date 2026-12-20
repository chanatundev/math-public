# A 27-vertex counterexample to WOWII Conjecture 392e

Written on the Wall II Conjecture 392e (Graffiti.pc) claims that every connected graph $G$ on
more than two vertices satisfies
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |A_d|,$$
where $\gamma_2$ is the 2-domination number, $\mu$ the matching number, $N(A_2)$ the
neighbourhood of the degree-two vertices and $A_d$ the set of minimum-degree vertices.

This project proves the statement false, in the exact form used by
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57/FormalConjectures/WrittenOnTheWallII/GraphConjecture392e.lean).
It is not the first counterexample and not the smallest; the history below says where it
stands.

Checked against GitHub, Palomar, formal-conjectures and the Written on the Wall II register on
2026-12-19.

## History

Dates are as each source gives them. Results by others are described as their authors and the
register report them; we have not checked them except where this section says so.

- **28 November 2026.** Ronak Patel published a family of connected counterexamples on $9t+4$
  vertices ($t \ge 3$, so 31 vertices at the smallest), with a Lean proof against his own
  definitions
  ([ronak14p/wowii-392e-lean](https://github.com/ronak14p/wowii-392e-lean/tree/6f8839e), commit
  dated 03:31 UTC).
- **28 November 2026.** Yuval Dobzinski submitted a counterexample to the Written on the Wall II
  register. In a comment dated 14 December 2026 the register's author reviewed his AI-assisted
  family on $9k+2$ vertices ($k \ge 2$, so 20 vertices at the smallest), and the register now
  lists 392e as closed by counterexample
  ([register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)).
- **12 and 13 December 2026.** We obtained the 27-vertex graph in this project by deleting
  vertices and edges from Patel's 31-vertex graph, and proved both graphs are counterexamples
  in Lean against the formal-conjectures statement. On those days the smallest published
  counterexample we found was Patel's 31-vertex graph; the register then listed Dobzinski's
  submission as not yet reviewed.
- **17 December 2026.** seryn33 opened
  [formal-conjectures pull request #10720](https://github.com/google-deepmind/formal-conjectures/pull/10720)
  with a 20-vertex counterexample and a Lean proof in
  [seryn33/wowii-lean](https://github.com/seryn33/wowii-lean/tree/3f1dd06). On 2026-12-19 the
  pull request was open and awaiting its author. We checked that its graph is isomorphic to the
  20-vertex member of Dobzinski's family as the register describes it.
- **19 December 2026.** No Palomar entry for a counterexample to 392e.

So this project is an independent Lean check of 392e's failure against the formal-conjectures
definitions, with a counterexample derived from Patel's, between his 31 vertices and the
20 vertices of Dobzinski's family.

## Credit

Ronak Patel's construction is the one this project builds on: the 27-vertex graph comes from a
member of his family, and `WOWII392e/Arms3.lean` checks his 31-vertex member and adapts his graph
encoding and block-counting argument. Yuval Dobzinski's family, reviewed on the Written on the
Wall II register, gives smaller counterexamples, down to 20 vertices; seryn33 proved its
20-vertex member in Lean.

## The counterexample

27 vertices and 35 edges, graph6 `ZpCOYCL_??_@?A????G?@?@C??g?_???C??A???G???_??A???B???O_??@g`.
Its 2-domination number is 15, its matching number is 12, the graph induced on $N(A_2)$ has no
edges, and two vertices have the minimum degree 1. So $15 > 12 + 0 + 2$.

## How it was found

Our own search found nothing small: no connected graph on at most 11 vertices violates 392e
(all of them were checked), and simulated annealing on 12 to 28 vertices found no violation
either. After Patel's construction appeared, we checked his graphs with our own checker (an exact
integer program for the 2-domination number at these sizes), then shrank his 31-vertex member
greedily: delete a vertex, or failing that an edge, whenever the graph stays connected and still
violates the bound, over several random orders. Every order stopped at 27 vertices and 35
edges; this folder proves one of those graphs.
The Lean proof bounds the matching number from above with a Tutte-Berge set and the
2-domination number from below by counting inside blocks; finite facts are checked with
`decide +kernel`.

## Layout

- `Challenge.lean`: the statement to audit. Its three definitions are copied from
  formal-conjectures' `FormalConjecturesForMathlib`, with only the namespace changed, because a
  Palomar statement may import only Lean core and Mathlib.
- `Solution.lean`: the same statement, proved.
- `WOWII392e/`: the proof. `Bridge.lean` bounds matching numbers, `Small27.lean` is the
  27-vertex graph, `Arms3.lean` is Patel's 31-vertex graph.
- `certificates/`: the 27-vertex graph and Patel's family in graph6.
- `scripts/compare-with-formal-conjectures.py`: checks the statement and definitions against a
  formal-conjectures checkout, as text.

## Verify

Needs Linux, Git, Python 3, Ruby and `bwrap` (bubblewrap), with `elan` installed. From the
repository root:

```sh
python3 scripts/check-lean-sources.py
(cd wowii-392e && lake exe cache get && lake build)
ruby scripts/validate-formalization.rb wowii-392e/formalization.yaml
./scripts/verify-comparator.sh wowii-392e
python3 wowii-392e/scripts/compare-with-formal-conjectures.py /path/to/formal-conjectures
```

Only `propext`, `Classical.choice` and `Quot.sound` are used.

## Registry

Prepared for [Palomar](https://palomar-registry.org/), through
[the submission form](https://submit.palomar-registry.org/), with `wowii-392e` as the selected
project.

Apache-2.0 (the repository's `LICENSE`). See `NOTICE` for the parts adapted from
formal-conjectures and from Patel's formalization. An AI agent did the search, the checking
program and the Lean proof under the maintainer's direction; no one outside has reviewed the
27-vertex graph yet.
