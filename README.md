# Reset thresholds for the Catalano–Jungers automata

[![Verify](https://github.com/dolentstar/catalano-jungers/actions/workflows/verify.yml/badge.svg)](https://github.com/dolentstar/catalano-jungers/actions/workflows/verify.yml)
[Read the proof](Proof.md) · [Subset synchronization](Subsets.md) · [Paper (PDF)](https://github.com/dolentstar/catalano-jungers/releases/download/v1.0.0/cj16.pdf) · [LaTeX](paper/cj16.tex) · [Lean 4.19.0](CJ.lean)

A Lean 4 proof of **Conjecture 16** of [Catalano and Jungers, MFCS 2018](https://doi.org/10.4230/LIPIcs.MFCS.2018.48). We compute the reset threshold of every synchronizing member of the family, characterize all maximizing ordered pairs and prove that every synchronizing member has a unique shortest reset word.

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

**Uniqueness.** Each synchronizing automaton has exactly one shortest reset word over the given three-letter alphabet. The [argument](Proof.md#uniqueness) uses the opposite parities of the two possible costs at each stage.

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
| [Extremal arrows](CJ/Targets.lean) | `targets` |
| [Shortest words](CJ/Unique.lean) | `Shortest`, `uniqueShortest` |
| [Subsets](CJ/Subsets.lean) | `subsets`, `pairBound`, `CardosoFamily` |

See the [axiom audit](Audit.lean) and [computational checks](checks/) for the verification details. To build the paper, run `pdflatex cj16.tex` twice in `paper/`.

## Provenance

The conjecture is due to Costanza Catalano and Raphaël M. Jungers. See [Definition 14 and Conjecture 16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.48/LIPIcs.MFCS.2018.48.pdf#page=13) and [Catalano's doctoral thesis, Conjecture 4.25](https://iris.gssi.it/handle/20.500.12571/9726).

AI tools assisted with the mathematical argument, the Lean formalization and the writing.
