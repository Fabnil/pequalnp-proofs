# Saturating a program prefix obstructs quartic forward and backward comparison

A program prefix can hold a target and its reversal in a padded binary register. Repeated left shifts present its bits at one fixed tap. This supplies a target-dependent program configuration, which lies outside the assumptions of the [fixed-configuration comparison obstruction](./comparator-phase-obstruction.md). A different obstruction applies to an ordinary saturated left shift of this prefix.

## The capacity of a saturated block

Use a numerical raw state consisting of an \(s\)-bit program prefix \(P\), with \(s\ge3\), and a work suffix. Let \(h\) be the highest bit of \(P\). At each setting of the external clock parameters, suppose the new program prefix is the same for all inputs with \(h=1\), including all choices of the work bits. For example the program can double in the lower half and saturate at the maximum program value in the upper half. Allow arbitrary ordered work outputs in the saturated half.

Write \(G,H,J\) for the highest three work input bits and fix any remaining work inputs. Let \(\gamma(P,t)\) be the coefficient of \(GHJ\) in the **highest** work output bit, where \(t\) collects the external clock parameters. Each quartic joint decoder gives an affine \(\gamma\) in \((P,t)\).

Fix \(t\). For any program prefix \(P\), if \(\gamma(P,t)=1\), the highest work output bit takes both values somewhere on the eight-point face. Indeed its cubic coefficient is the parity of its eight values, which is zero for either constant table. For \(h=1\), there is at most one such \(P\). If two program inputs \(P_1<P_2\) in the saturated half both have nonconstant highest work output bits, choose a work input giving one at \(P_1\) and another giving zero at \(P_2\). The two output program prefixes agree, so the first output is numerically greater than the second. This violates order on the full chain.

Fix any two program coordinates other than \(h\) and freeze the rest, including \(t\). On this square with \(h=1\), the affine coefficient \(\gamma\) can take the value one at most once. A two-bit affine function has zero, two or four ones. It follows that \(\gamma=0\) throughout the saturated half, for every clock. Write the affine polynomial as \(\gamma=c+\alpha h+\ell(P_{\ne h},t)\). Since its upper restriction is identically zero, its lower restriction is the constant \(\alpha\). This conclusion uses only the cubic coefficient and global order. [Lean](./ProgramSaturationObstruction.lean) · [Axiom audit](./program-saturation-obstruction-audit.log)

## Arbitrary ordered extensions of the doubling prefix

For \(s\ge4\), the same conclusion holds if the prefix update agrees with doubling on the lower half and has arbitrary ordered behavior on the upper half. At each clock the last lower program \(2^{s-1}-1\) has output prefix \(2^s-2\). Therefore every upper input has output program prefix either \(2^s-2\) or \(2^s-1\), even when the choice depends on the work input.

The numerical output obtained by retaining only the program prefix and the highest work bit is nondecreasing. In the upper half it has four possible values. Any input program with \(\gamma=1\) forces two distinct values within its own ordered work block. Each such block consumes at least one of the three available strict increases. On a three-dimensional cube of upper program bits, however, an affine function that takes one anywhere takes one at least four times. Consequently \(\gamma=0\) on the upper half at every clock, and \(\gamma\) again has constant lower restriction. Lean checks the general count of blocks in a finite output interval and the affine support bound.

## Application to a target-dependent program

In the [existing streamed comparator](./streamed-cubic-comparison.md#two-ordered-comparison-letters), the highest work output bit has cubic coefficient one in the forward letter and zero in the backward letter, for either supplied comparison bit. A quartic ordered decoder cannot use both letters in the lower program region with any of the prefix updates above. This holds even when the forward and backward program contents depend on the target and the clock and occupy disjoint sets of program codes. The lower restriction of \(\gamma\) is the same at every such configuration.

The same order argument permits at most one program input with nonzero highest-work cubic coefficient in each fiber of a work-independent program update. Program updates with smaller fibers and comparison letters with matching highest-work cubic coefficients are two remaining design choices.
