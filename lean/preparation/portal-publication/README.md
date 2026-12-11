# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sign of the reverse-alternating sum by length parity, and the count identities

## Original statement

    For a partition $\lambda=(\lambda_1\ge\dots\ge\lambda_k>0)$ let $R(\lambda)=\sum_{i=1}^k(-1)^{k-i}\lambda_i$ (reverse-alternating sum, $R(\varnothing)=0$). Let $O(m),E(m)$ be the numbers of partitions of $m$ with an odd/even number of parts (the empty partition is even), $p=O+E$, $C(m)=\#\{\lambda\vdash m:R(\lambda)\ge0\}$, $N(m)=\#\{\lambda\vdash m:R(\lambda)<0\}$, and $o(\lambda')$ the number of odd parts of the conjugate partition. Then for every partition $\lambda$ of length $k$: (i) $k$ odd implies $R(\lambda)>0$; (ii) $k$ even implies $R(\lambda)\le0$, with equality iff $\lambda_{2i-1}=\lambda_{2i}$ for all $i\le k/2$; (iii) if $k>0$ then $R(\lambda)=(-1)^{k-1}o(\lambda')$. Consequently, for all $m$, $C(m)=O(m)+[m\text{ even}]\,p(m/2)$ and $N(m)=E(m)-[m\text{ even}]\,p(m/2)$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    None beyond $\lambda$ being a partition; the conjugate formula assumes $k>0$.
