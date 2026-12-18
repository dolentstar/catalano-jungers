# Exact reset thresholds for the Catalano–Jungers automata

[Threshold](#the-threshold-formula) · [Extremal arrows](#equality-cases) · [Uniqueness](#uniqueness) · [Subsets](Subsets.md) · [Lean](#formal-correspondence)

For $n\ge 3$, the automaton $A_{ij}$ has state set $\{1,\ldots,n\}$. The letters $a=(2\ 3)(4\ 5)\cdots$ and $b=(1\ 2)(3\ 4)\cdots$ exchange the endpoints of alternate edges of a path. The letter $t$ sends $i$ to $j\ne i$ and fixes the other states. We seek the shortest word mapping all states to one state, and the arrows $i\to j$ for which its length is largest.

## The threshold formula

Write $\lVert x\rVert_m$ for distance from zero in $\mathbb Z/m\mathbb Z$. Label the states $1,\ldots,n$ by $0,1,-1,2,-2,\ldots$ modulo $n$. Thus $\xi(2r)=r$ and $\xi(2r+1)=-r$. In these coordinates the three letters act as

$$
a(x)=-x,\qquad b(x)=1-x,\qquad t\colon p\longmapsto p+u,
$$

where $p=\xi(i)$, $u=\xi(j)-p$ and $t$ fixes every other point. Put

$$
d=\lVert u\rVert_n,\qquad L(c)=\lVert 2c-1\rVert_{2n},\qquad F(c)=\min(2d,L(c)).
$$

**Theorem.** The automaton synchronizes exactly when $u$ is a unit modulo $n$. In that case its reset threshold is

$$
\boxed{\tau(A_{ij})=n-1+2d(n-d)-F(2p)-F(2p+u).}
$$

The formula concerns the path cases (4) and (6) of [Catalano and Jungers](https://doi.org/10.4230/LIPIcs.MFCS.2018.48). The even cycle (5) is treated below.

## A forced interval

If $g=\gcd(n,u)>1$, all three letters induce permutations modulo $g$, precluding a reset. Otherwise the step $u$ defines a cyclic ordering. Let

$$
I_k=\{p+ru:0\le r<k\}.
$$

Read a word backwards from a singleton, taking full preimages. It resets the full state set to that singleton exactly when the final preimage is the whole set. In a shortest reset word every inverse step under $t$ must add $p$. Otherwise the new set is contained in the old one and deletion preserves the reset property by monotonicity of preimages.

The first growth gives $I_2$. Both reflections preserve intervals in the step-$u$ order. Immediately before a growth an interval must contain $p+u$ and omit its predecessor $p$, so its first point is forced. By induction every subsequent stage has the form

$$
I_k \longrightarrow I_k+u \xrightarrow{t^{-1}} I_{k+1}
\qquad (2\le k<n).
$$

The first arrow is a dihedral isometry. It must carry the first point to the first or the last point, according to orientation. The only choices are

$$
x\longmapsto x+u,\qquad x\longmapsto 2p+ku-x.
$$

Both work. Their costs can therefore be minimized independently. This also constructs a reset word, starting from $\{p+u\}$.

## Summing the costs

Cancelling adjacent equal permutation letters leaves an alternating word. Length $2s$ gives translations by $\pm s$, and length $2s+1$ gives reflections with constants $-s$ or $1+s$. The two moves cost $2d$ and $L(2p+ku)$ respectively. No outer permutation blocks are necessary, since the starting singleton is free and the full set invariant. Hence

$$
\tau=n-1+\sum_{k=2}^{n-1}F(2p+ku).
$$

Since $u$ is a unit, only the constants $2p$ and $2p+u$ are missing. As $c$ runs through all residues, $2c-1$ runs through the odd points modulo $2n$. Each odd distance below $2d$ occurs twice, giving

$$
\sum_c F(c)=2dn-2\sum_{r=1}^d(2r-1)=2d(n-d).
$$

Subtracting the two missing terms proves the theorem.

## Equality cases

On the circle of circumference $2n$, mark $A=4p-1$ and $B=A+2u$. Their distance is $2d<n$. The missing terms are their distances to zero capped at $2d$. Their sum is at least $2d$ by the triangle inequality. Equality holds precisely when the shorter arc from $A$ to $B$ contains zero. Indeed, both endpoints are odd, so if either distance reaches the cap, the other contributes strictly positively.

Consequently

$$
\tau\le n-1+2d(n-1-d)=\frac{n^2-1-(n-1-2d)^2}{2}.
$$

For a fixed source, exactly one of the directions $u=\pm d$ crosses zero if $\lVert A\rVert_{2n}<2d$, and neither does otherwise. Since $A=\pm(2i-1)$, the admissible sources are precisely the first and last $d$ labels.

For $1\le i\le d$ the target is **$j=2d+1-i$**. For odd $i$ we have $A=-(2i-1)$ and $\xi(j)-\xi(i)=d$. For even $i$ both signs reverse. Reversing the path by $x\mapsto n+1-x$ preserves the two matchings as an unordered pair and supplies all remaining arrows. There are exactly $2d$ ordered pairs attaining the bound at this distance.

The bound increases strictly over integers $1\le d<n/2$. The largest coprime choice is $(n-1)/2$ for odd $n$, $n/2-1$ for $4\mid n$ and $n/2-2$ for $n\equiv2\pmod4$. In the last case $n/2-1$ is even, while every common divisor of $n/2-2$ and $n$ divides four and is odd.

For even $n$ take the first maximizing arrow $1\to 2d$. For odd $n$ take the last arrow in the first block, $d\to d+1$. These give exactly the four witnesses and values in [Conjecture 16](README.md#theorem). ∎

## Uniqueness

**Corollary.** Every synchronizing $A_{ij}$ has a unique shortest reset word.

A shortest reset word begins and ends with $t$, since an outer permutation block could be deleted. At each intervening stage the two costs have opposite parity. The smaller is at most $2d<n$. For a fixed positive length $\ell<n$, the two alternating words give translations whose offsets differ by $\ell$ if $\ell$ is even, or reflections whose constants differ by $\ell$ if $\ell$ is odd. In either case the maps are distinct modulo $n$. Thus the cheaper block is unique at every stage. ∎

## The even cycle

In case (5), both letters are alternating perfect matchings of an even cycle. If $i,j$ have the same parity, all letters permute the two parity classes. Otherwise pair each $x$ with $i+j-x$ modulo $n$ in the original labels. The partners have opposite parity, so each matching moves them in opposite directions and preserves their sum. The two matchings permute these pairs and the merge acts within one pair. For $n\ge4$ either partition obstructs synchronization.

## Formal correspondence

[`CJ.reset_iff`](CJ/Conjecture.lean#L174) connects the original forward semantics to the exact budget. The formal lower bound [`CJ.cover`](CJ/Intervals.lean) covers arbitrary reverse traces by intervals, even when some steps shrink the preimage. [`CJ.formula`](CJ/Threshold.lean#L113) writes the identity additively to avoid truncated subtraction on natural numbers. [`CJ.sources`, `CJ.count` and `CJ.onlySteps`](CJ/Extremal.lean) give the equality cases in signed-step coordinates.

[`CJ.targets`](CJ/Targets.lean#L56) expresses the equality cases directly on the original labels. [`CJ.uniqueShortest`](CJ/Unique.lean#L195) reconstructs the forward word from a tight interval cover. Every optimal word agrees with the same reconstruction.

[Continue to subset synchronization and Cardoso’s bound →](Subsets.md)
