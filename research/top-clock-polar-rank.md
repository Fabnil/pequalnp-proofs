# Large clock rank forces a state-independent high row

Let \(F_t(x)\) be numerically nondecreasing and have joint degree at most two over \(\mathbb F_2\) on every clock in a full Boolean cube. Let \(Q_j\) be the homogeneous quadratic clock part of output bit \(j\), numbered from zero at the least significant end. Let \(s\) be the output bit length.

If an increasing pair \(x<y\) has its highest output difference at \(j\) for some clock, the alternating polar rank of \(Q_j\) is at most \(2(s-j)\). In particular, polar rank greater than two for the highest output bit makes that bit state-independent throughout the cube.

For this pair put \(\Delta_i(t)=F_t(x)_i+F_t(y)_i\). Each difference is affine because pure clock terms cancel. The conditions \(\Delta_j=1\) and \(\Delta_i=0\) for \(i>j\) define a nonempty affine space of codimension at most \(s-j\). Throughout that space order forces \(F_t(x)_j=0\). The polar form of its quadratic part \(Q_j\) therefore vanishes on pairs of vectors in the direction space. In an adapted basis the direction-by-direction block is zero, so the \(c\) other rows and \(c\) other columns give rank at most \(2c\), for codimension \(c\).

On a valid dyadic clock block the same argument uses the free clock coordinates of that block. For square transition words, if the highest clock row has polar rank greater than two on every block in an aligned decomposition, that row is state-independent on those blocks. The [time-varying fresh-high compiler](time-varying-fresh-high.md) evaluates their composition, using the actual input state at the start of each block. This proof leaves the case with low-clock-rank blocks open. [Related hyperplane polar decomposition in Lean](QuadraticCarryHyperplane.lean)
