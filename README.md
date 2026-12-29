# Vanishing total regret with few questions to a mentor

[Paper](paper.pdf) · [Lean statements](AskingForHelpChallenge.lean) · [Lean proof](AskingForHelp)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Benjamin Plaut, Hanlin Zhu and Stuart Russell, 2025](https://arxiv.org/abs/2402.08062), Section 6): an agent sees one input after another, and each time it acts or asks a mentor. It never sees its payoffs, but what the mentor does at a nearby input is almost as good as what the mentor does at the present one. If the mentor's policy comes from a known class of finite VC dimension, can the agent's expected total loss tend to zero while the expected fraction of rounds in which it asks tends to zero too, with the same bounds against every adversary?

**Answer:** Not in general. There is a class of VC dimension 3 on the interval [0,1] for which this is impossible.

## Details

- **Which classes work:** we give an exact condition, for every metric space and every finite set of actions. It bounds the average depth of certain finite trees.
- **For two actions:** on bounded sets of real numbers, VC dimension at most 2 is always enough, and on bounded sets in higher dimensions, VC dimension at most 1. On the unit cube, half-spaces work in every dimension, and the class of all convex regions exactly in dimension at most 2.
- **What it means:** the positive results say that agents exist, one for each number of rounds, and not how to compute them. The impossibility results hold for every agent. The paper states all conventions.
- **Known before:** the problem and the case of finite Littlestone dimension, for two actions on bounded subsets of Euclidean space, are the authors'. The paper credits the earlier ideas that we use. We found no earlier answer to the question, but could not search everywhere.
- **In Lean:** all four main theorems of the paper, with nothing assumed beyond Lean's standard axioms. The paper says what is outside the formalization.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`AskingForHelpChallenge.lean`](AskingForHelpChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

The VC dimension comes from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The first build compiles the part of it that is used, which takes a few minutes.

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
