# Qualitative interior does not bound the full-cube slack

For \(n=2^{5L+1}\) and \(d=\lceil\log_2 n\rceil\), there
are Boolean moment profiles in the interior of the full
cube moment zonotope for which the largest uniform slack
of a fractional witness is at most
\[
    2^{-\,129^L-(n-12L-4)} .
\]
The underlying Boolean words have no nonzero weak
separator of degree \(d\), even with real coefficients.
Some of the words require more than \(2^n/(64n)\) gates
themselves. Every profile in this family has a
quasipolynomial-size Boolean realization.
Thus the qualitative hypothesis of the
[no-weak-separator Desk branch](https://opengoat.com/c/pnp/t/94ae02b20877fbc363982e8feb9f2c16e3f29a3fc86674c9037e06c0a9fb51c7.json)
does not imply the quantitative premise of the
[full-cube parity bank](ParityBankMomentRepair.md).

Use the coefficient chain from the
[dense repair construction](DenseMomentRepairRefutation.md)
with the 129 five-subsets of a 12-bit block, using
the entire \(L\)-block reflected traversal. Use just
the chain \(q=G_0\), with its four carrier bits and
no other markers. It has degree \(d=5L+1\) on
\(r=12L+4\) base bits. Its value at one calibration
anchor is \(1\), and its maximum absolute value is
at least \(2^{129^L}\). On the zero set \(W=\{q=0\}\),
the degree-\(d\) annihilators are precisely
multiples of \(q\). The degree is exactly \(d\).
These facts follow from the low-weight interpolation
rows, the three carrier equations and the transfer
equations of the chain.

On the full \(n\)-cube, retain \(q\) as a function
of the first \(r\) bits and write \(F=n-r\) for the
free dimension. Start with the sign label of \(q\)
on \(q\ne0\) and change just one row with \(q=1\)
from one to zero. On a fiber over \(x\in W\), choose
any Boolean table whose degree-\(d\) moments on the
free bits admit a strictly interior real witness.
Full free parity is already one example.

Let \(\mu\) be the resulting Boolean profile.
A weak separator for this profile must vanish on
each zero fiber. In fact, on that fiber its
pairing with the Boolean table minus the interior
witness is zero by their moment equality. Each
nonzero term in the pairing is strictly positive
under sign compatibility. The same finite inequality
appears in [InteriorFlipCapacity.lean](InteriorFlipCapacity.lean).
Now expand the putative
separator in the free variables. Each nonconstant
free coefficient has degree less than \(d\) in the
base variables and vanishes on \(W\), so is zero.
The remaining coefficient is a multiple of \(q\).
A positive multiple fails at the changed row.
A negative multiple fails at any unchanged row
over the same base anchor, because \(F>0\).
This excludes every nonzero weak separator.
A boundary profile would have a supporting real
functional, which is exactly such a separator,
so \(\mu\) is interior. The full cube moment map
has full row rank by the low-weight subset anchors.

The support value of \(q\) on the moment zonotope
is \(\sum_x\max(q(x),0)\). Our profile achieves that
value minus exactly one. A fractional witness with
uniform slack \(\sigma\) lowers the support value
by at least \(\sigma\sum_x|q(x)|\). Consequently
\[
 \sigma\le 1/\sum_x|q(x)|
 \le 2^{-\,129^L-F}.
\]
Here \(129^L/n^{7/5}\to\infty\) since \(129>128=2^7\).

To obtain the claimed abundance and circuit size,
restrict the zero-fiber choices to those with a witness
in \([1/4,3/4]\). A uniform independent Boolean
table on a free fiber has this property with
probability \(1-o(2^{-r})\). By Hoeffding and the
union bound all its normalized degree-\(d\)
Walsh coefficients differ from the half-constant
ones by at most \(2^{-F/4}\), except with probability
at most \(2M_F\exp(-2^{F/2})\), where
\(M_F=\sum_{i\le d}\binom Fi\). Adding the corresponding
degree-\(d\) Walsh polynomial to the half-constant
table gives the stated witness, since
\(M_F2^{-F/4}<1/4\). These witnesses suffice for the
parity-bank theorem on every free fiber. The
polynomially many fiber circuits, the base label
lookup, and the one changed row make a
quasipolynomial-size realization of the exact
global profile.

For the lower bound on original words, the fraction
of base points in \(W\) tends to one, since a nonzero
chain value requires an active label in every block
and the all-zero local block has probability \(2^{-12}\).
The allowed zero-fiber choices therefore give
\(2^{(1-o(1))2^n}\) input words. For \(g\le2^n/(64n)\)
the gate-list count
\((g+1)(n+g)(16(n+g)^2)^g\)
is at most \(2^{2^n/16}\) for large \(n\).
Thus some original words exceed the cap while
their exact profiles have the asserted small circuits.
