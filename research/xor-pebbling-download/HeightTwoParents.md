# Complete parent derivation on a height-two pyramid

The bottom vertices are $a,b,c$, the next row is $x,y$, and the sink is $h$. The parent pairs of $x,y,h$ are $(a,b),(b,c),(x,y)$, respectively. For a vertex $z$, let $Q_z^+=z_0\lor z_1$, $Q_z^-=\neg z_0\lor\neg z_1$, $P_0(z)=\neg z_0\lor z_1$, and $P_1(z)=z_0\lor\neg z_1$. Write $z_0^0=\neg z_0,\ z_0^1=z_0$. At a gate with parents $u,v$ and head $z$, the expanded internal clauses are $P_i(u)\lor P_j(v)\lor Q_z^s$ for the four parent patterns and two head signs. Set $\gamma=\neg a_0$.

Download exactly the five source clauses $Q_a^-, Q_b^-, Q_b^+, Q_c^-, Q_c^+$. These are all source downloads in the trace. In particular $A=a_0\lor a_1$ is absent.

For each $s\in\{-,+\}$ derive the guarded $x$ clause as follows.

| Clause obtained | Pivot and premises |
| --- | --- |
| $\gamma\lor P_j(b)\lor Q_x^s$, for $j=0,1$ | $a_1$, using $P_0(a)\lor P_j(b)\lor Q_x^s$ and $Q_a^-$ |
| $\gamma\lor b_0^j\lor Q_x^s$, for $j=0,1$ | $b_1$, using the preceding clause and $Q_b^-$ for $j=0$ or $Q_b^+$ for $j=1$ |
| $\gamma\lor Q_x^s$ | $b_0$, using the two wings |

For each $s\in\{-,+\}$ derive the ordinary $y$ clause as follows.

| Clause obtained | Pivot and premises |
| --- | --- |
| $b_0^i\lor P_j(c)\lor Q_y^s$, for $i,j=0,1$ | $b_1$, using $P_i(b)\lor P_j(c)\lor Q_y^s$ and the corresponding $Q_b$ |
| $b_0^i\lor c_0^j\lor Q_y^s$, for $i,j=0,1$ | $c_1$, using the preceding clause and the corresponding $Q_c$ |
| $c_0^j\lor Q_y^s$, for $j=0,1$ | $b_0$, using both values of $i$ |
| $Q_y^s$ | $c_0$, using both values of $j$ |

The 49-line prefix contains both $\gamma\lor Q_x^s$ and both $Q_y^s$ before the sink pivots. It has five source downloads, twelve internal downloads and 32 resolutions. Every line has width at most six.

For the suffix, download the two negative sink clauses $P_0(h),P_1(h)$. At each $j=0,1$, use the two internal clauses with parent pattern $B=P_1(x)\lor P_j(y)$. Resolve $B\lor Q_h^+$ with $P_1(h)$ on $h_1$ to get $B\lor h_0$. Resolve $B\lor Q_h^-$ with $P_0(h)$ on $h_1$ to get $B\lor\neg h_0$, then cancel $h_0$ to get $B$. Pivot on $x_0$ with $\gamma\lor Q_x^-$, then on $y_1$ with the $Q_y$ of sign $j$, obtaining $\gamma\lor\neg x_1\lor y_0^j$. The final pivot on $y_0$ yields $\gamma\lor\neg x_1$. The full 66-line certificate uses no weakening and has width at most six. [Lean certificates for the prefix and suffix](HeightTwoParents.lean)
