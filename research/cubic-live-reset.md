# A full-chain reset to a live cubic work code

The [joint-cubic compiler](cubic-polynomial-width-compiler.md) admits a prefix that sends every raw state to the same live state. The resulting work ordinal is \(u=1\), meaning logical work \(x=0\) with flag one. The computation then uses its original fixed checkpoint encoding, rebased to \(x=i\). All raw clock settings remain ordered. The prefix can have exponential duration, with only two additional binary clock bits plus enough address space for a dummy packet at the handoff.

## Parameters and decoder changes

Use the [signed test-pad arithmetic](cubic-target-signed.md) with \(D\ge2\) a power of two, \(P=8D,\ k=2D-1,\ e=6D-1,\ m=2^k,\ M=m2^e,\ K=m-2^D\). The work register \(X=2mV+mB+T\) has \(N=8mM\) values. Its \(e+2\) scratch rails are numbered starting at zero. Let \(\rho(s)\) be the bit of weight \(D\) in right slot \(s\). Keep the same four-mode work rules, with the original upper-word split at \(V=2M\).

Add two high raw clock bits \(a,b\) so each quadrant contains \(J\) packets, with \(J\ge2\) a power of two. The low packet bit is \(v\). Use the effective sign \(\sigma=a+b+v\) over \(\mathbb F_2\). The following three changes suffice.

* On \(a=0\) use the reflected left work map \(\max(2X+y_0-N,0)\) and reflected high scratch rows. In its constant lower half, these rows are zeros. In its active upper half they shift the old rails up. Keep the bottom clock-only bit unchanged.
* Set right output rail \(y_0=\sigma+1+b\).
* Move the inactive-branch tail copy from rows \(2,\ldots,2D\) to rows \(3,\ldots,2D+1\). At every clock, row \(y_2\) is its base pad \(\sigma+\rho(e-1)\). Row \(y_1\) is still the marker \(1+B\). Test pads remain at or after row \(3D+1\).

The original left rows above the bottom clock bit are spatially quadratic. Conjugating the left map by full binary reflection cancels every homogeneous quadratic term in the difference, leaving an affine state correction. Multiplying it by the product of the left phase indicator and \(1+a\) gives degree at most three. On each address the reflected map is ordered, since both input and output reflections reverse the numerical order. Changing only the bottom clock constant preserves order. The effective sign is affine in the raw clock. The right \(y_0\) adjustment is also clock-only and common to the outputs at that address. The right marker and shadow retain their order proof: row \(y_1\) separates the \(01\) and \(10\) overlap, row \(y_2\) is constant at a fixed address, and the whole raw tail precedes every test on the inactive branch. No degree-four term enters on any raw address.

## Reset and growth

The first two quadrants \(a=0\) use reflected left sweeps. Whatever the input, two right steps give \(V<2M\): each high step subtracts \(M\), and each low step halves \(V\). Hence after a full right sweep \(X<N/2\). The next reflected left letter sends that entire half to \(X=0\) and a fixed scratch value. Subsequent reflected left letters keep work zero. Thus all raw states already agree by the second left sweep.

The last packet of quadrant \(01\) has sign zero. After its left sweep \(X=0\), and during its whole right sweep \(V=B=0\). The emitted tail bits equal the mode bits \(\rho(s)\). The last \(k=2D-1\) slots emit \(D-1\) zeros and then \(D\) ones, in that order, so work at the end is
\[
X_0=m-2^{D-1}=K+2^{D-1}.
\]
This holds with any choices of the clock guard and test pads.

Quadrant \(10\) uses the normal left map and alternates negative and positive, beginning negative. If its input work is \(X<m\), a complete left phase expands it to \(2^P X+Z\) with \(0\le Z<2^P\), without saturation. The upper word is \(V=2^{e+1}X+Z'\), \(0\le Z'<2^{e+1}\), and is below \(2M\), so the entire right phase uses ordinary divisions. Its input digit \(A\) at slot \(s\) is bit \(s\) of this \(V\). In particular the \(k\) bits of \(X\) occur at slots \(e+1\) through \(P-2\), and the final slot reads zero.

* For the first negative growth block with \(X=X_0\), the work bit at slot \(7D-1\) is one. That slot uses \(\rho=0\) and hence OR carry, so it sets \(B=1\). The high \(D-1\) work bits at slots \(7D,\ldots,8D-2\) are all ones. The late AND carry retains \(B=1\) until the final slot. There \(A=0\) clears the output carry and writes a one as the highest tail bit. Work is therefore in \([m/2,m)\).
* For a positive growth block starting with any \(X\in[m/2,m)\), the penultimate input bit is one and the final bit is zero. Both use late OR carry, so \(B=1\) at the final slot and remains one after it. Its highest tail bit is zero and its inactive fill is zero. Thus the output is exactly \(X=m\), independently of all scratch. At its last right letter the marker is \(y_1=0\).
* For every later negative growth block starting at \(X=m\), the expanded word is \(2M+Z'\). The first high right step subtracts \(M\), leaving \(M+Z'\), so all following right steps divide. The ordinary high slots \(7D,\ldots,8D-2\) read only zeros. Late AND carry therefore clears \(B\). The final input word is \(V=1\), with \(A=1,B=0\). It gives output word and carry zero and tail all ones. Thus work is \(m-1\), again in \([m/2,m)\).

There are an even number of growth packets. The last is positive and hence ends at \(X=m\), with \(y_0=1\), \(y_1=0\) and \(y_2=1\). Indeed \(b=0\) complements the normalization output, and \(\rho(e-1)=1\) supplies the last displayed base value. These three rails and the final work are independent of the scratch entering growth.

## The first represented state and the rebased compiler

The first packet of quadrant \(11\) is positive. The first left letter normalizes \(X=m,y_0=1\) to \(2m+1\), the positive code for \(u=0\). During the remaining left letters its arbitrary pads are appended as usual. The penultimate pad consumed by the right sweep is written rail \(y_2\) at ordinary slot \(e-1\), with \(\rho(e-1)=1\). For sign zero a correct pad there would be \(1+0+1=0\). The actual value one is incorrect, so it resets the effective carry to one. The final pad is \(y_1=0\), which is correct in its mode and preserves that one. Whatever earlier pads did, the work digits therefore add exactly one. The signed margin holds for this update from \(u=0\) to \(u=1\). The packet's last right slot writes the usual scratch for the first actual command. The next first left slot is the ordinary negative checkpoint with \(u=1\).

For a source whose initial state is zero, the factorization can use the low band \(x=i\) and the high band \(M_0+F_t(i)\), where \(M_0\) is a power of two at least the source chain size. The rising pass is unchanged, processing smaller sources after larger ones, and the descending translation by \(M_0\) never moves below zero. In the candidate protocol, a move at \(x=0\) involving only its flag is between \(u=0\) and \(u=1\); a real down factor targets \(x\ge1\). Choose \(D\) with the same high margin as in the original compiler. For \(A\) writer packets per source layer and source horizon \(L\), choose \(J\ge LA+2\). Checkpoint \(t\) lies at physical layer \(2P(3J+tA+1)+1\). Its clock is the fixed high prefix \(11\), followed by the old layer address and a fixed low suffix. The work word is \(2m+K+4i+2\) with fixed scratch, hence one increasing embedding given by projections and constants. The new prefix changes only the startup; all previously verified checkpoint actions occur in quadrant \(11\).

For a different prescribed initial state one can use a preliminary old layer that moves the known zero to the chosen index. To retain direct clock projections, index real source layers by \(2t+1\), reserve index zero for initialization, and pad positive even indices by identities. This also lets a source rank-one trajectory reduction begin from the intended single start without restricting the raw inputs. The synchronization supplies one image point, so this prefix does not itself preserve multiple represented starts.

[Lean arithmetic](CubicLiveReset.lean) · [Axiom audit](cubic-live-reset-audit.log) · [Extremal replay](check-cubic-live-reset.py) · [Replay output](cubic-live-reset-replay.log)
