# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wu’s generating function and recurrence for ordered rooted trees (OEIS A358588)

## Original statement

    Show that $T_n$ is finite for every $n\ge 0$. For the count $a(n)=|T_n|$, prove that $a(0)=0$ and that the initial values are
    
    $$
    (a(1),a(2),a(3),a(4),a(5),a(6),a(7))=(0,0,0,0,1,8,41).
    $$
    
    Prove the ordinary generating-function identity in the formal power-series ring $\mathbb{Z}[[x]]$
    
    $$
    \sum_{n\ge 0} a(n)x^n = \frac{x^5(-x^2+x-1)}{(x-1)^3(x^2-3x+1)^2}.
    $$
    
    Prove also that for every integer index $n>7$, the following recurrence holds over $\mathbb{Z}$
    
    $$
    \begin{aligned}
    a(n)={}&9a(n-1)-32a(n-2)+58a(n-3)-58a(n-4)\\
          &+32a(n-5)-9a(n-6)+a(n-7).
    \end{aligned}
    $$

## Source or original work

    OEIS A358588, revision 12. Gus Wiseman submitted the sequence on November 25, 2022. Chai Wah Wu proposed both formulas in the formula block dated April 14, 2024.

## Definitions and assumptions

    For each nonnegative integer $n$, let $T_n$ be the set of shapes of rooted trees on $n$ vertices in which the children of each vertex are linearly ordered, and the vertex height equals the number of nonleaf vertices. Vertex height is the number of vertices on a longest path from the root to a leaf, so a singleton has height one. The set $T_0$ is empty.
