# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The unitary Hadamard product bound for rank-two matrices

## Original statement

    For each family of normalized unitarily invariant norms $\{\|\cdot\|_{\mathrm{ui},n}\}_{n\ge 1}$, does there exist a real constant $c_0\ge 1$, depending only on the family, such that for every integer $n\ge 1$ and every $G\in\mathbb C^{n\times n}$ with $\operatorname{rank}(G)=2$,
    $$
    c_0 \min_{W\in\mathrm U(n)}\|W\circ G\|_{\mathrm{ui},n}
    \;\ge\;
    \min_{P\in\mathcal P_n}\|P\circ G\|_{\mathrm{ui},n}\,?
    $$
    Here $\mathrm U(n)$ is the set of complex unitary matrices of size $n$, and $\mathcal P_n$ is the set of permutation matrices of size $n$.

## Source or original work

    Lei-Hong Zhang and Ren-Cang Li, On a Conjecture Related to Eigenvalue Perturbations, 2026. The rank-two question is posed in Section Five on page nine. The unitary inequality is equation one point three in Section One on page two.

## Definitions and assumptions

    For every $n\ge 1$, the norm $\|\cdot\|_{\mathrm{ui},n}$ on $\mathbb C^{n\times n}$ is invariant under left and right multiplication by unitary matrices and agrees with the spectral norm $\|\cdot\|_2$ on matrices of rank one. The Hadamard product is given by $(A\circ B)_{ij}=A_{ij}B_{ij}$.
