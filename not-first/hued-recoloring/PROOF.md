# m_r(K4-minor-free) = floor(3r/2)+3 for every odd r>=5 (answers problem (1), arXiv:2612.46373v1 Sec. 5, negatively)

Not first in public: github.com/blakestone-x/math posted the same answer on 30 Dec 2026, 11:47 UTC. This file dates from 07:35 UTC the same day but was never public.

Construction. r=2n+1, n>=2, k=3n+3=floor(3r/2)+2. Hubs u0..u5 (indices mod 6).
j even: edge u_j u_{j+1}, plus n-1 degree-2 vertices joined to u_j,u_{j+1}. X_j := {u_j,u_{j+1}} + these (n+1 vertices).
j odd: no hub edge; n+1 degree-2 vertices joined to u_j,u_{j+1}. X_j := these (n+1 vertices).
X_0..X_5 partition V(G), |V|=6n+6. G is a 6-cycle with edges replaced by parallel edges / 2-paths, so K4-minor-free.
Each hub has degree 1+(n-1)+(n+1)=r, others degree 2; so max degree = r and a (k',r)-colouring of G is
exactly a proper k'-colouring of G^2.
Colouring c: colour sets C_0,C_1,C_2 disjoint of size n+1; X_j coloured bijectively by C_{j mod 3}.

Proper on G^2: vertices of equal colour lie in opposite blocks X_j, X_{j+3}. One block is even (contains its hubs), the
other odd (contains no hub). Say j even, j+3 odd. Hub sets {u_j,u_{j+1}} and {u_{j+3},u_{j+4}}: every path from X_j to X_{j+3}
passes from {u_j,u_{j+1}} to {u_{j+3},u_{j+4}}, i.e. crosses an odd gap (hub distance 2, no edge), then a last edge to
the degree-2 vertex: distance >=3.

Frozen: every closed neighbourhood in G^2 contains three consecutive blocks, hence all k colours.
 * odd j, x in X_j: N[u_j] = X_{j-1}+X_j (u_j adjacent to u_{j-1}, to the mids of X_{j-1}, and to X_j); N[u_{j+1}] = X_j+X_{j+1}.
   So N_{G^2}[x] contains X_{j-1},X_j,X_{j+1}.
 * even j, x in X_j: x is in N[u_j] and N[u_{j+1}], N[u_j]=X_{j-1}+X_j, N[u_{j+1}]=X_j+X_{j+1}. Same conclusion.
   (for x=u_j: u_{j+1} is its neighbour, so N(u_{j+1}) is within distance 2.)
So no single vertex can be recoloured: c is isolated in R_k^r(G), while permuting colours gives other vertices.
R_k^r(G) is disconnected, so m_r >= k+1 = floor(3r/2)+3. The paper's Lemma 4.2 + Prop 2.3 give m_r <= d_r+2 = floor(3r/2)+3. QED
