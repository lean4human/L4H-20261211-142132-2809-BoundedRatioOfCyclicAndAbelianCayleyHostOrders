# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the ratio of minimum cyclic to abelian Cayley host orders bounded?

## Original statement

    Does there exist an absolute constant $C>0$ such that
    $$\frac{\eta_{\mathrm{cyc}}(G)}{\eta(G)}\le C$$
    for every finite simple graph $G$?

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós, arXiv, version one, 28 November 2026. Section Nine, Problem Four, page fifteen.

## Definitions and assumptions

    Let $\Gamma$ be a finite abelian group written additively. A connection set $S\subseteq\Gamma$ satisfies $S=-S$ and $0\notin S$. Two vertices $x,y\in\Gamma$ are adjacent in $\operatorname{Cay}(\Gamma,S)$ exactly when $x-y\in S$. Empty connection sets and disconnected Cayley hosts are allowed.
    
    An induced embedding of $G$ is an injection $f\colon V(G)\to\Gamma$ such that, for all distinct $u,v\in V(G)$, the pair $u,v$ is adjacent in $G$ exactly when $f(u)-f(v)\in S$.
    
    The invariant $\eta(G)$ is the least order $|\Gamma|$ among all such finite abelian hosts. The invariant $\eta_{\mathrm{cyc}}(G)$ is the least order among such hosts with $\Gamma$ cyclic. Both minima exist because sufficiently large finite cyclic groups contain Sidon sets of any prescribed finite size.
