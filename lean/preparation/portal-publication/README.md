# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Global convexity of the Greenberger–Horne–Zeilinger (GHZ) measure

## Original statement

    Let $H=(\mathbb{C}^2)^{\otimes 3}$ and let $\rho$ be a density matrix on $H$. For $u=(u_x,u_y,u_z)\in\mathbb{R}^3$, put $\sigma_u=u_xX+u_yY+u_zZ$, where $X,Y,Z$ are the Pauli matrices. Define the three-qubit correlator
    $$
    T_\rho(u,v,w)=\operatorname{Re}\operatorname{tr}\!\left[(\sigma_u\otimes\sigma_v\otimes\sigma_w)\rho\right].
    $$
    Choose ordered orthonormal pairs $a=(a_1,a_2)$, $b=(b_1,b_2)$ and $c=(c_1,c_2)$ in $\mathbb{R}^3$ independently, one at each qubit. Set
    $$
    \begin{aligned}
    I^\star(a,b,c;\rho)
    &=T_\rho(a_1,b_1,c_1)\\
    &\quad-T_\rho(a_1,b_2,c_2)\,T_\rho(a_2,b_1,c_2)\,T_\rho(a_2,b_2,c_1),\\
    E_{\mathrm{GHZ}}(\rho)&=\tfrac12\sup_{a,b,c}\left|I^\star(a,b,c;\rho)\right|.
    \end{aligned}
    $$
    The supremum runs over all such triples of pairs.
    
    Does the inequality
    $$
    E_{\mathrm{GHZ}}\!\left(\sum_i p_i\rho_i\right)
    \le \sum_i p_i E_{\mathrm{GHZ}}(\rho_i)
    $$
    hold for every finite family of three-qubit density matrices $\rho_i$ and every choice of weights $p_i\ge 0$ with $\sum_i p_i=1$? Prove the inequality or give a counterexample.

## Source or original work

    Shengjun Wu, Kaichen Zhong and Jeffery Wu, “A measure for genuine tripartite entanglement,” arXiv:2605.02876v3 (2026). § V.D, Proposition 4 (P6) and the paragraph ending “A proof (or refutation) of global convexity is left open,” p. 7.

## Definitions and assumptions

    Each $\rho_i$ is a positive semidefinite operator on $H$ with $\operatorname{tr}(\rho_i)=1$. The weights $p_i$ are nonnegative real numbers and sum to one.
