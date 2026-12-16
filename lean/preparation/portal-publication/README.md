# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Correctness of the growth algorithm for directed animals in a half plane

## Original statement

    For every $n\ge0$, does the listed growth algorithm, initialized with the origin as its only pending and seen site and size zero, return exactly $a(n)$ when the stopping size is $n+1$?

## Source or original work

    Jeff Sponaugle supplied the growth algorithm in December 2026 in Alain Denise’s OEIS entry A011791, revision twenty.

## Definitions and assumptions

    A directed animal is a finite set containing $(0,0)$. Every site has a path from the origin within the set using steps $(k,1)$ with $k\in\{0,1,2,3\}$. For $n\ge0$, let $a(n)$ count such sets of size $n+1$ with $2i\le3j$ at every site $(i,j)$. Interpret the listing as a mathematical recursion with unbounded natural numbers and lists. The last pending site is popped first. Each recursive branch adds unseen legal children to the end in order of increasing horizontal increment. Already seen sites stay excluded from discovery.
