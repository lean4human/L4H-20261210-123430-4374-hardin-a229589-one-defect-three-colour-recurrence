# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229589 recurrence for one-defect three-colour strips

## Original statement

    For each $n\ge 1$, colour the cells $(i,j)$ of a $4\times n$ array with values in $\{0,1,2\}$, using rows $0\le i<4$ and columns $0\le j<n$. Join $(i,j)$ to $(i,j+1)$ for $0\le i<4$ and $0\le j<n-1$, and join $(i,j+1)$ to $(i+1,j)$ for $0\le i<3$ and $0\le j<n-1$. A bond is defective if the two cells have the same colour.
    
    Scan each row from left to right, starting at the top row. At every cell of colour $c$, require that every colour smaller than $c$ has already appeared. Let $a(n)$ count the arrays satisfying this rule and having exactly one defective bond.
    
    Prove that for every integer $n\ge 13$,
    $$
    a(n)=18a(n-1)-111a(n-2)+282a(n-3)-333a(n-4)+180a(n-5)-36a(n-6).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229589 (entry dated 26 September 2013). OEIS A229589, FORMULA, the line beginning “Empirical: a(n) = 18*a(n-1)” and ending “for n > 12.” The entry title defines the count, and OFFSET gives the first index as 1.

## Definitions and assumptions

    The strip has four rows, and its length $n$ is the number of columns. There are no vertical or wraparound bonds. A colour need not occur. The recurrence uses integer arithmetic.
