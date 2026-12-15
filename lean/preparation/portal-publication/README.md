# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nath et al.’s Conjecture 1 on common-neighborhood energy of toroidal graphs

## Original statement

    Let $G$ be a finite simple undirected graph on $n$ vertices, with neighbor set $N(u)$ at vertex $u$. Its common-neighborhood matrix $C$ has entries $C_{uu}=0$ and $C_{uv}=|N(u)\cap N(v)|$ for $u\ne v$. If $\lambda_1,\ldots,\lambda_n$ are the real eigenvalues of $C$ counted with algebraic multiplicity, its common-neighborhood energy is $E_{\mathrm{CN}}(G)=\sum_{i=1}^n|\lambda_i|$.
    
    The conjecture asserts that if $G$ is toroidal, then
    $$
    E_{\mathrm{CN}}(G)\le E_{\mathrm{CN}}(K_n).
    $$
    Here $K_n$ is the complete graph on the same number of vertices.

## Source or original work

    Rajat Kanti Nath, Walaa Nabil Taha Fasfous, Kinkar Chandra Das, and Yilun Shang. Common Neighborhood Energy of Commuting Graphs of Finite Groups. Symmetry 13(9), 1651 (2021). DOI 10.3390/sym13091651. Section 4, Conjecture 1, printed page 11. Toroidal graph case. The genus convention is in Section 1, printed page 2.

## Definitions and assumptions

    The graph is finite, simple, and undirected. Here toroidal means orientable genus one, so the graph embeds in $S^1\times S^1$ and admits no embedding in $\mathbb R^2$. An embedding sends vertices to distinct points and each edge to a continuous injective arc from $[0,1]$ joining its endpoint images. The interior of each arc avoids all vertex images. Distinct edges may meet only at a shared endpoint.
