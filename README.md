# Vanishing total regret with few questions to a mentor

[Paper](paper.pdf) · [Lean statements](AskingForHelpChallenge.lean) · [Lean proof](AskingForHelp)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Benjamin Plaut, Hanlin Zhu and Stuart Russell, 2025](https://arxiv.org/abs/2402.08062), Section 6): an agent sees one input after another. Each time it either acts or asks a mentor, whose policy comes from a known class. It never sees its payoffs, but what the mentor does at a nearby input is almost as good as what the mentor does at the present one. Can its expected total loss, compared with the mentor, tend to zero as the number of rounds grows, while the expected fraction of rounds with a question tends to zero too, with the same bounds against every adversary? For two actions, the authors show that on bounded subsets of Euclidean space finite Littlestone dimension of the class is enough, and that some classes with infinite Littlestone dimension work too. They write: "we have not resolved whether our problem is tractable for finite VC dimension and fully adversarial inputs".

**Answer:** Not in general. There is a class of VC dimension 3 on the interval [0,1] for which this is impossible: if an agent asks at most q questions in expectation in T rounds, whatever the adversary does, then some adversary makes its expected total loss at least (1 − q/T)/8. This is for the constant 1 in the assumption on nearby inputs.

So which classes work?
- **All classes:** we give an exact condition, for every metric space and every finite set of actions. It bounds the average depth of certain finite trees.
- **VC dimension**, for two actions: on bounded sets of real numbers, VC dimension at most 2 is always enough, and on bounded sets in higher dimensions, VC dimension at most 1. No larger number is always enough.
- **Shapes**, for two actions: on the unit cube, half-spaces work in every dimension. The class of all convex regions works exactly in dimension at most 2. In the plane it has infinite VC dimension, so finite VC dimension is not necessary either.

The results rest on these conventions:
- The positive results say that agents exist, one for each number of rounds. They say nothing about how to compute them. The impossibility results hold for every agent, however it is computed.
- The agent knows the class, the number of rounds and the positive constant that says how much is lost by using the mentor's action from a nearby input.
- The adversary fixes the mentor's policy first. It then chooses inputs and payoffs one round at a time, and sees the agent's earlier decisions.
- Payoffs lie between 0 and 1. Both of the authors' regrets are covered. The first sums the mentor's payoff minus the agent's payoff, and the second sums the logarithm of the mentor's payoff minus the logarithm of the agent's payoff. For the second one the mentor's payoffs are at least a fixed positive number, which the agent knows, and a payoff of zero for the agent counts as an infinite loss.

## Details

- **The condition:** in a balanced tree, every action would be costly on average, at every internal node, for the policies below that node. The condition says that the supremum of the average depths of the leaves in trees balanced at scale r grows more slowly than 1/r as r tends to 0.
- **Known before:** the problem, both regrets and the case of finite Littlestone dimension are the authors'. That a learner can manage with labels at random times is an old idea in label-efficient prediction, and the authors' algorithm uses it too. Trees with a mean depth, and trees with question nodes, were used before for other losses. The paper gives the references. We found no earlier answer to the question, but could not search everywhere.
- **In Lean:** all four main theorems of the paper, which contain the answer above, with nothing assumed beyond Lean's standard axioms. The conventions are choices of definitions. The example in Section 4 of the paper is not formalized.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`AskingForHelpChallenge.lean`](AskingForHelpChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

The VC dimension comes from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The first build compiles the part of it that is used, which takes a few minutes.

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
