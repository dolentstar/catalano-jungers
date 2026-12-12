# Reset thresholds for the Catalano–Jungers automata

[![Verify](https://github.com/dolentstar/catalano-jungers/actions/workflows/verify.yml/badge.svg)](https://github.com/dolentstar/catalano-jungers/actions/workflows/verify.yml)
[Lean 4.19.0](lean-toolchain) · [Proof](Proof.md) · [Formal statement](CJ/Conjecture.lean#L187) · [Axiom audit](Audit.lean)

A Lean 4 proof of **Conjecture 16** of [Catalano and Jungers, MFCS 2018](https://doi.org/10.4230/LIPIcs.MFCS.2018.48). We compute the reset threshold of every synchronizing member of the family and characterize all maximizing ordered pairs.

<details>
<summary>What does the theorem say?</summary>

Imagine a machine with eight states. You cannot see its current state. Two buttons swap neighboring states in alternating pairs. A third sends state 1 to state 6 and leaves every other state alone.

Can a fixed sequence of button presses bring the machine to a single state, regardless of where it started? In this example the shortest such sequence has **31** presses. Changing the third button can make the task easier or even impossible. Among the choices for which it is possible, exactly six require 31 presses.

The proof works backwards from the final state. In the right circular order, the set of possible starting states grows one point at a time. Between two growths there are just two moves to compare.

</details>

## Theorem

On $1,\dots,n$ with $n\ge 3$, let $a=(2\ 3)(4\ 5)\cdots$ and $b=(1\ 2)(3\ 4)\cdots$, fixing unmatched states. The third letter of $A_{ij}$ sends $i$ to $j\ne i$ and fixes the other states. Write $\tau$ for the least length of a word of rank one.

Let $d$ be the largest integer below $n/2$ coprime to $n$. Then

$$
\max_{A_{ij}\text{ synchronizing}}\tau(A_{ij})
= n-1+2d(n-1-d)
= \frac{n^2-1-(n-1-2d)^2}{2}.
$$

**Equality cases.** Take the $d$ arrows $i\mapsto 2d+1-i$ for $1\le i\le d$ and their reflections under $x\mapsto n+1-x$. These are exactly the $2d$ maximizing ordered pairs, counted on the original labels.

| Family | Order | Witness in Conjecture 16 | Maximum | Ordered pairs |
|:--|:--|:--|--:|--:|
| $E_n$ | $4k,\ k\ge2$ | $1\to n-2$ | $(n^2-2)/2$ | $n-2$ |
| $E'_n$ | $4k+2,\ k\ge2$ | $1\to n-4$ | $(n^2-10)/2$ | $n-4$ |
| $O_n$ | $4k+1,\ k\ge1$ | $(n-1)/2\to(n+1)/2$ | $(n^2-1)/2$ | $n-1$ |
| $O'_n$ | $4k+3,\ k\ge1$ | $(n-1)/2\to(n+1)/2$ | $(n^2-1)/2$ | $n-1$ |

The [proof](Proof.md) derives the individual thresholds and the equality cases from a single interval argument. The [subset theorem](Subsets.md) also implies Cardoso's bound on this family.

## Verification

With [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10+ on Linux or macOS, run

```sh
git clone https://github.com/dolentstar/catalano-jungers.git
cd catalano-jungers
./verify.sh
```

The first run downloads the pinned toolchain and dependencies. The script builds the Lean library, checks the axiom reports and runs independent finite searches. The Lean proofs have no dependency on Python. To build just the library after setup, use `lake build CJ`.

| Source | Main declarations |
|:--|:--|
| [Conjecture](CJ/Conjecture.lean) | `step`, `Reset`, `ExactMax`, `reset_iff`, `Conjecture16`, `noCycle` |
| [Intervals](CJ/Intervals.lean) | `forced`, `cover`, `lower`, `upper` |
| [Threshold](CJ/Threshold.lean) | `formula`, `bound`, `winner` |
| [Extremal pairs](CJ/Extremal.lean) | `onlySteps`, `sources`, `count` |
| [Subsets](CJ/Subsets.lean) | `subsets`, `pairBound`, `CardosoFamily` |

The formal classification uses the two signed steps and counts the admissible sources. The explicit arrow list above is derived in [the proof](Proof.md#equality-cases). The [finite checks](checks/) test both descriptions against the original transitions.

## Provenance

The conjecture is due to Costanza Catalano and Raphaël M. Jungers. See [Definition 14 and Conjecture 16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.48/LIPIcs.MFCS.2018.48.pdf#page=13) and [Catalano's doctoral thesis, Conjecture 4.25](https://iris.gssi.it/handle/20.500.12571/9726).

The mathematical argument, formalization and exposition were developed with OpenAI Codex. This repository is open for independent review. No claim of historical priority is made.
