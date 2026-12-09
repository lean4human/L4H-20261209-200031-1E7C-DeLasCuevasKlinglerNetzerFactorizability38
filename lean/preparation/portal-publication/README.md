# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are all weighted simplicial complexes with a finite group action factorizable?

## Original statement

    Is every pair $(\Omega,G)$ satisfying the assumptions below factorizable?
    
    For any finite index set $I$ and global labeling $\alpha:\widetilde{\mathcal F}\to I$, write $\alpha|_i$ for its restriction to $\widetilde{\mathcal F}_i$. Set
    $$
    K_\alpha =
    \left|\left\{\gamma:\widetilde{\mathcal F}\to I \ \middle|\
    \forall i\in[n]\ \exists g_i\in G,\quad
    g_i i=i\ \text{and}\ ({}^{g_i}\gamma)|_i=\alpha|_i
    \right\}\right|.
    $$
    Here $({}^g\gamma)(x)=\gamma(g^{-1}x)$. For a local labeling $\beta:\widetilde{\mathcal F}_i\to I$, the same inverse pullback defines $({}^g\beta)(x)=\beta(g^{-1}x)$ on $\widetilde{\mathcal F}_{gi}$.
    
    The pair is factorizable if for every finite $I$ there are strictly positive real numbers $C^{[i]}_\beta$ for all vertices $i$ and local labelings $\beta:\widetilde{\mathcal F}_i\to I$, such that
    $$
    C^{[gi]}_{{}^g\beta}=C^{[i]}_\beta
    \quad\text{for all }g\in G,\ i\in[n],\ \beta:\widetilde{\mathcal F}_i\to I,
    $$
    and
    $$
    \prod_{i\in[n]} C^{[i]}_{\alpha|_i}=K_\alpha^{-1}
    \quad\text{for every }\alpha:\widetilde{\mathcal F}\to I.
    $$
    A negative answer to the universal statement gives the non-factorizable structure asked for in Question 38.

## Source or original work

    Question 38 in §4.1 of arXiv:2109.06680v2, p. 28. Definition 36 and Eq. (9) on p. 27 give factorizability.

## Definitions and assumptions

    Take any $n\in\mathbb N$ and any weight function $\Omega:\mathcal P([n])\to\mathbb N$ on $[n]=\{0,\ldots,n\}$ with $\Omega(S)\mid\Omega(T)$ whenever $S\subseteq T$ and $\Omega(\{i\})\ne 0$ for each vertex $i$. A facet is an inclusion-maximal subset of nonzero weight. The set $\widetilde{\mathcal F}$ consists of $\Omega(F)$ distinct copies of each facet $F$. Write $c$ for the map sending each copy to its underlying facet and $\widetilde{\mathcal F}_i=\{x\in\widetilde{\mathcal F}:i\in c(x)\}$. The finite group $G$ acts on vertices and on multifacets. The actions satisfy $\Omega(gS)=\Omega(S)$ and $c(gx)=g\,c(x)$ for all $g\in G$, vertex subsets $S$ and multifacets $x$.
