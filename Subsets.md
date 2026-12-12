# Resetting a subset

Keep the notation of the [threshold theorem](Proof.md). Assume $u$ is a unit. The same interval argument determines the minimum length $\tau(S)$ of a word constant on any nonempty subset $S$.

Write $H_k(x)=\{x+ru:0\le r<k\}$. The cost of reaching $I_k=H_k(p)$ immediately after the $(k-1)$st growth is

$$
P_k=k-1+\sum_{r=2}^{k-1}F(2p+ru).
$$

For $2\le k<n$ the cost of transporting $I_k$ to $H_k(x)$ is

$$
T_k(x)=\min\left(2\lVert x-p\rVert_n,\ L(x+p+(k-1)u)\right).
$$

Set $T_n(x)=0$. Then $\tau(S)=0$ for a singleton, and otherwise

$$
\tau(S)=\min_{S\subseteq H_k(x),\ 2\le k\le n}\bigl(P_k+T_k(x)\bigr).
$$

Indeed the full preimage of a final singleton need only contain $S$. Its last reverse growth produces some $I_k$. The remaining permutation sends the first point to one of the two endpoints of an interval containing $S$, giving the two terms in $T_k(x)$. Conversely each such interval yields a word constant on $S$. The minimum allows $k>|S|$ because a shortest word may reset additional states.

[`CJ.subsets`](CJ/Subsets.lean) gives the equivalent budget criterion with both orientations explicit.

## Cardoso's bound on this family

For $m=|S|$ and $q=\lceil n/m\rceil$ put

$$
B(n,m)=(n-1)^2-(q-1)(2n-mq-1).
$$

The subtracted term is the maximum of $r(2n-1-m(r+1))$ over nonnegative integers $r$, since the increment at $r$ is $2n-1-2mr$. Thus $B(n,m)$ is nondecreasing in $m$.

For $m=1$ the bound is zero. For $m=2$, a shortest path to a singleton visits no pair twice, so it has length at most $\binom{n}{2}=B(n,2)$. For $m\ge3$ the threshold theorem gives

$$
\tau(S)\le \tau(A_{ij})\le\lfloor n^2/2\rfloor
\le \lfloor 2n(n-1)/3\rfloor=B(n,3)\le B(n,m).
$$

The middle inequality holds before rounding for $n\ge4$ and after rounding for $n=3$. The identity for $B(n,3)$ follows by considering $n$ modulo three.

This proves [Cardoso's Conjecture 5.1.1](https://repositorio-aberto.up.pt/bitstreams/163bc2a4-5105-44ee-a4e5-1e877926dcda/download) **for the family considered here**. The formal theorem is `CJ.CardosoFamily`. The argument does not address arbitrary synchronizing automata.
