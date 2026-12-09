# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Complete Maximal Identity on Odd-Order Biconnected Graphs (Gao–Li, Question 3.5)

## Original statement

    Let \(G\) be a finite simple biconnected graph with an odd number \(n>1\) of vertices. Suppose \(G\) has the complete maximal identity property. Must \(G\) be isomorphic to the cycle \(C_n\) or the complete graph \(K_n\)?

## Source or original work

    Yibo Gao and Rupert Li, Compatible recurrent identities of the sandpile group and maximal stable configurations, arXiv:2008.10079v1 (23 August 2020), §3, Question 3.5, p. 11.

## Definitions and assumptions

    Biconnected means that \(G\) is connected and deleting any one vertex and its incident edges leaves a connected graph. For each vertex \(s\), regard \(s\) as a sink that never fires and omit its chip count. The maximal stable configuration on the remaining vertices is \(m_s(v)=\deg_G(v)-1\), using the degree in \(G\). The complete maximal identity property requires that \(m_s\) be the recurrent identity in the sandpile group for every sink \(s\). The maximal stable configuration is always recurrent, and the recurrent identity is the unique recurrent representative of zero. Equivalently, for each \(s\) there is an integer vector \(f_s\) on \(V(G)\setminus\{s\}\) with \(L_s f_s=m_s\), where \(L_s\) is obtained from the Laplacian of \(G\) by deleting the row and column for \(s\).
