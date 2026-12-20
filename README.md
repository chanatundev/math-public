# math-public

Machine-checked solutions to open conjectures. Each result is a self-contained Lean 4 project,
proved against a published formal statement of the problem and registered with
[Palomar](https://palomar-registry.org/) as its own entry
([submission form](https://submit.palomar-registry.org/)).

## Results

| Folder | Problem | Outcome |
| --- | --- | --- |
| [`wowii-392e`](wowii-392e/) | Written on the Wall II Conjecture 392e (Graffiti.pc) | Disproved: 27-vertex counterexample |

Each folder's `README.md` gives the statement, how the result was found, and whose work it
builds on. Its `formalization.yaml` carries the same in Palomar's metadata format, and its
`NOTICE` lists adapted material.

## Building and verifying a result

Needs Linux, Git, Python 3, Ruby and `bwrap` (bubblewrap), with `elan` installed. From the
repository root, with `<folder>` one of the folders above:

```sh
python3 scripts/check-lean-sources.py
(cd <folder> && lake exe cache get && lake build)
ruby scripts/validate-formalization.rb <folder>/formalization.yaml
./scripts/verify-comparator.sh <folder>
```

`verify-comparator.sh` checks the folder's `Solution` against its `Challenge` with the
`lake comparator` of the folder's own toolchain, replaying the proof through Lean's kernel,
NanoDa and con-ron. CI runs the same checks for every folder.

## Provenance

The searches and Lean proofs were produced with AI assistance under the maintainer's
direction. A result is labelled unreviewed until someone outside has checked it; each folder
says where it stands.

## Licence

Apache-2.0, in `LICENSE`.
