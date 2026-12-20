#!/usr/bin/env python3
"""Check that Challenge.lean states the formal-conjectures statement of WOWII 392e, negated.

Usage: python3 scripts/compare-with-formal-conjectures.py PATH/TO/formal-conjectures

It checks, as text up to whitespace, that
- the formal-conjectures theorem `conjecture392e` has the hypotheses G connected and
  2 < card, over the file's variables `{α : Type*} [Fintype α] [DecidableEq α]`;
- Challenge.lean quantifies over the same data at `α : Type` and negates;
- the conclusions agree once the dot-notation calls are rewritten for the new namespace;
- the three definitions agree with their formal-conjectures sources the same way.
Universe: formal-conjectures states the conjecture for `α : Type*`; a counterexample at
`Type` refutes it at every universe, and the PR states the disproof at `Type`.
"""
import re
import sys
from pathlib import Path

if len(sys.argv) != 2:
    raise SystemExit(__doc__)
fc = Path(sys.argv[1])
here = Path(__file__).resolve().parent.parent
challenge = (here / "Challenge.lean").read_text(encoding="utf-8")
official = (fc / "FormalConjectures/WrittenOnTheWallII/GraphConjecture392e.lean").read_text(encoding="utf-8")
dom = (fc / "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean").read_text(encoding="utf-8")
mat = (fc / "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean").read_text(encoding="utf-8")


def squash(text: str) -> str:
    return " ".join(text.split())


def body(text: str, start: str, stop: str) -> str:
    i = text.index(start)
    j = text.index(stop, i)
    return squash(text[i + len(start):j])


def rewrite(text: str) -> str:
    text = re.sub(r"\(G\.induce (\(.*?\)) \)\.matchingNumber", r"matchingNumber (G.induce \1 )", text)
    text = re.sub(r"\(G\.induce (.*?)\)\.matchingNumber", r"matchingNumber (G.induce \1)", text)
    text = text.replace("G.matchingNumber", "matchingNumber G")
    text = text.replace("G.kDominationNumber 2", "kDominationNumber G 2")
    text = text.replace("G.IsKDominating k D", "IsKDominating G k D")
    text = text.replace("Subgraph G", "SimpleGraph.Subgraph G")
    return text


checks = [
    ("statement hypotheses",
     body(official, "theorem conjecture392e", "let Ad"),
     "(G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) (hn : 2 < Fintype.card α) :"),
    ("Challenge hypotheses",
     body(challenge, "theorem not_conjecture392e :", "let Ad"),
     "¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj], "
     "G.Connected → 2 < Fintype.card α →"),
    ("statement conclusion",
     rewrite(body(official, "theorem conjecture392e", ":= by").split("let Ad", 1)[1]),
     body(challenge, "theorem not_conjecture392e :", ":= by").split("let Ad", 1)[1]),
    ("variables",
     body(official, "variable", "open scoped Classical in"),
     "{α : Type*} [Fintype α] [DecidableEq α]"),
    ("IsKDominating",
     rewrite(body(dom, "def IsKDominating", "instance")),
     body(challenge, "def IsKDominating", "/--")),
    ("kDominationNumber",
     rewrite(body(dom, "noncomputable def kDominationNumber", "omit")),
     body(challenge, "noncomputable def kDominationNumber", "end Domination")),
    ("matchingNumber",
     rewrite(body(mat, "noncomputable def matchingNumber", "/--")),
     body(challenge, "noncomputable def matchingNumber", "end Matching")),
]
failed = False
for name, a, b in checks:
    if a == b:
        print(f"ok   {name}")
    else:
        failed = True
        print(f"DIFF {name}\n  formal-conjectures: {a}\n  Challenge.lean:     {b}")
raise SystemExit(1 if failed else 0)
