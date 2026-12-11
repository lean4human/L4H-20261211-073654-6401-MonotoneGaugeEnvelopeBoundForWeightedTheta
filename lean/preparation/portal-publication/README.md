# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Monotone gauge envelope bound for weighted theta

## Original statement

    Let $G=(V,E)$ be a finite simple graph and let $k$ be real with $0\le k\le |V|$. For $w\in\mathbb R_{\ge 0}^{V}$ write $s_i=\sqrt{w_i}$ and define the weighted Narasimhan–Manber parameter by
    $$
    \vartheta_k(G,w)
    =\max\{s^{\mathsf T}Xs:\ X=X^{\mathsf T},\ 0\preceq X\preceq I,\ \operatorname{tr}X=k,\ X_{ij}=0\text{ if }\{i,j\}\in E\}.
    $$
    Let $\vartheta_k^{\mathrm{conv}}(G,\cdot)$ be the pointwise largest monotone gauge on $\mathbb R_{\ge0}^{V}$ dominated by $\vartheta_k(G,\cdot)$.
    
    Let $\operatorname{TH}(G)$ be the theta body. A vector $x\in\mathbb R^V$ belongs to it if there is a real symmetric matrix $Y$ indexed by $V$ such that
    $$
    \operatorname{diag}Y=x,\qquad Y_{ij}=0\text{ if }\{i,j\}\in E,\qquad
    \begin{pmatrix}1&x^{\mathsf T}\\x&Y\end{pmatrix}\succeq0.
    $$
    Write $\operatorname{TH}_k(G)=k\operatorname{TH}(G)\cap[0,1]^V$ and $\theta_k(G,w)=\max\{\sum_{i\in V}w_i x_i:x\in\operatorname{TH}_k(G)\}$.
    
    Does
    $$
    \vartheta_k^{\mathrm{conv}}(G,w)\le\theta_k(G,w)
    $$
    hold for every such graph $G$, every such real $k$, and every nonnegative weight vector $w$?

## Source or original work

    Marcel K. Carli Silva, Gabriel Coutinho, Thiago Oliveira, and Levent Tunçel, arXiv preprint 2609.06312, first version, 2026. Section Seven, Open Questions, first item, second displayed inequality, page seventeen.

## Definitions and assumptions

    All matrix entries are real, $I$ is the identity, and $\preceq$ denotes positive semidefinite order. The bound $k\le |V|$ is the feasibility bound imposed by the exact trace of a positive semidefinite contraction. The graph is allowed to be empty, in which case $k=0$ and there is a single weight vector.
    
    A monotone gauge here is a finite nonnegative function $\kappa$ on the nonnegative orthant such that, for $u,v\ge0$ and $t\ge0$,
    $$
    \kappa(tu)=t\kappa(u),\qquad
    \kappa(u+v)\le\kappa(u)+\kappa(v),\qquad
    u\le v\ \Longrightarrow\ \kappa(u)\le\kappa(v),
    $$
    where vector inequalities are coordinatewise. The largest dominated gauge is the pointwise supremum of all such $\kappa$ with $\kappa(u)\le\vartheta_k(G,u)$ for every $u\ge0$. For $0<k\le |V|$ it is positive definite. At $k=0$ the envelope and the support function are both zero.
