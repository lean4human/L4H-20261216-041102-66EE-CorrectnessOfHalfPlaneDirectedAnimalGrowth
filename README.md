# Correctness of the growth algorithm for directed animals in a half plane

## Original statement

For every $n\ge0$, does the listed growth algorithm, initialized with the origin as its only pending and seen site and size zero, return exactly $a(n)$ when the stopping size is $n+1$?

## Source or original work

Jeff Sponaugle supplied the growth algorithm in December 2026 in Alain Denise’s OEIS entry A011791, revision twenty.

## Definitions and assumptions

A directed animal is a finite set containing $(0,0)$. Every site has a path from the origin within the set using steps $(k,1)$ with $k\in\{0,1,2,3\}$. For $n\ge0$, let $a(n)$ count such sets of size $n+1$ with $2i\le3j$ at every site $(i,j)$. Interpret the listing as a mathematical recursion with unbounded natural numbers and lists. The last pending site is popped first. Each recursive branch adds unseen legal children to the end in order of increasing horizontal increment. Already seen sites stay excluded from discovery.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Directed animals in a half plane on the lattice with four outgoing steps

https://raw.githubusercontent.com/oeis/oeisdata/4061f521d552fb414d05d1b7d3d77ef55902cbfb/seq/A011/A011791.seq

File SHA-256: 2da61a60b1fbd71958aa9ca2b39bcfa33a28b09121efd4a703b32395740c97ab

Enumeration by growth, lines 12 to 22

%o A011791 (Python)
%o A011791 def A011791(n):  # direct enumeration (slow)
%o A011791     def grow(untried, seen, size):
%o A011791         if size == n + 1: return 1
%o A011791         total, untried = 0, list(untried)
%o A011791         while untried:
%o A011791             i, j = untried.pop()
%o A011791             new = [(i+k, j+1) for k in range(4) if 2*(i+k) <= 3*(j+1) and (i+k, j+1) not in seen]
%o A011791             total += grow(untried + new, seen | set(new), size + 1)
%o A011791         return total
%o A011791     return grow([(0, 0)], {(0, 0)}, 0) # _Jeff Sponaugle_, Dec 03 2026
