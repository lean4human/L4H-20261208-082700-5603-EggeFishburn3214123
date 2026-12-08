# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, equation (42), on Fibonacci counts of Fishburn permutations avoiding 321 and 4123

## Original statement

    A permutation $\pi=\pi_1\cdots\pi_n$ of $\{1,\ldots,n\}$ is Fishburn if there are no indices $1\le i<i+1<j\le n$ satisfying $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if it has no subsequence with the same relative order as the pattern. Write $F_n(\sigma_1,\ldots,\sigma_k)$ for the set of length-$n$ Fishburn permutations avoiding each classical pattern $\sigma_1,\ldots,\sigma_k$.
    
    Define the Fibonacci numbers by $F_0=F_1=1$ and $F_m=F_{m-1}+F_{m-2}$ for $m\ge 2$. Egge conjectured that for every integer $n\ge 1$,
    
    $$
    \lvert F_n(321,1423,4123)\rvert=\lvert F_n(321,3124,4123)\rvert=F_{n+1}-1.
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.17, equation (42), p. 39. §1, pp. 1 and 3, defines Fishburn permutations and classical pattern avoidance. §1, p. 4, and §7, p. 24, give the Fibonacci indexing.

## Definitions and assumptions

    $n$ is an integer with $n\ge 1$. The two classes both avoid the classical patterns $321$ and $4123$. The first also avoids $1423$ and the second also avoids $3124$. The Fibonacci indexing starts with $F_0=F_1=1$.
