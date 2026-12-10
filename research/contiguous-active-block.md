# Contiguous active rows in ordered quadratic words

Number the \(s\) raw state bits and the \(s\) output bits from most to least significant, starting at one. Let a binary clock index a nonempty set of valid addresses. At each valid address, the transition \(\Phi_t\) is nondecreasing on the entire numerical \(s\)-bit chain. Each output bit on the valid clock and state domain is represented by one multilinear polynomial of joint degree at most two over \(\mathbb F_2\). Call row \(i\) active if some valid letter in the word depends on raw bit \(i+1\) in that row. The last row cannot be active. The ordered rectangular influence bound implies that row \(i\) cannot read any raw bit after \(i+1\). [Rectangular influence bound](ordered-rectangular-influence.md)

If there is an active row, all active rows form one contiguous nonempty interval. Every row above the interval is identity throughout the word. The subsystem ending one row below the interval is closed. Every lower row is triangular: at each valid address it can depend only on the raw bits up to and including its own index. These claims are about all raw states and valid addresses, not just states met by a chosen trajectory.

## Apply the rectangular normal form at the last active row

Let \(r\) be the maximum active index. Project each transition onto its first \(r\) output bits and discard every raw input bit after \(r+1\). The influence bound justifies that discard. The resulting map \(\Gamma_t\) is an ordered quadratic map from \(r+1\) bits to \(r\) bits. Its last output can depend on its least significant input \(a=x_{r+1}\). The derivative in \(a\) is affine in the first \(r\) raw bits, with fixed state slope and clock-affine offset. The state slope is nonzero. Otherwise at every valid address the derivative would be constant over raw states. A letter with constant derivative one would have \(2^r\) active input prefixes, but there are at most \(2^{r-1}\) higher output prefixes and each allows at most one active input prefix. Two active prefixes in a common fibre would make the projected last bit fall from one to zero in the numerical order. Constant derivative zero at all valid addresses would contradict the choice of \(r\).

Apply the established active fresh-low normal form to \(\Gamma\), treating \(a\) as its extra lowest input. Write its first \(r\) raw bits as \((u,b,v)\), where \(b\) is the least significant supported coordinate of the derivative slope, at row \(k\). The active inputs are exactly those with \(b=B_t(u)\) for an affine bit \(B_t\). On that slice the first \(r\) outputs are \((u,v,a)\). Thus each row \(i=k,\ldots,r\) is active. Its next raw bit can be varied while staying in the same active slice. [Active fresh-low structure theorem](active-fresh-low-structure.md)

In the identity quotient of that theorem, \(u\) is preserved for every input and valid address. The active interval is then exactly \([k,r]\). In the nonidentity quotient, write \(u=(\bar u,c)\), with \(c\) least significant. The higher prefix \(\bar u\) is invariant, \(c\) is preserved on the active slice, and on the inactive slice \(c\) is overwritten by \(R_t(\bar u,v)\). Row \(k-1\) cannot read any bit after \(b\), so \(R_t\) is independent of \(v\): at fixed \(\bar u,c,b,t\) within the inactive slice every value of \(v\) is allowed. Thus \(R_t=R_t(\bar u)\).

The two nonidentity cases of the normal form are \(B_t=c\), or \(B_t\) independent of \(c\) with \(R_t=1+B_t\). In the first case the complete control-row output is
\[
c'= cb+R_t(\bar u)(c+b).
\]
In the second case it is
\[
c'= cb+(1+B_t(\bar u))(c+b).
\]
Both identities are over \(\mathbb F_2\), and follow by substituting the active and inactive values of \(b\) at fixed \(c,\bar u,t\). The coefficient of \(cb\) is one in each valid letter since \(R_t(\bar u)\) and \(B_t(\bar u)\) are independent of \(c,b\). In particular row \(k-1\) really is active, so the active interval in this case is exactly \([k-1,r]\). The nonidentity case requires a nonempty \(u\), so this interval starts at or above row one.

## What remains below the interval

The first \(r+1\) output rows depend only on the first \(r+1\) raw bits. For row \(r+1\) this uses its inactivity by maximality; the previous rows already have that restriction. The last output of this closed subsystem is a feedback bit. The lemma does not imply that it is a function of the clock alone. For every row \(i>r+1\), inactivity and the influence bound imply dependence only on the first \(i\) raw bits. Such rows may still overwrite or preserve their own bit conditionally, so the lemma by itself is not a uniform trajectory compiler.

If there are no active rows, every row is triangular by the same influence bound. In that case the argument does not force an invariant higher prefix.

## A stateful retention pivot below the closed block

Suppose a row \(i>r+1\) retains its own bit on an affine hyperplane with least significant supported coordinate \(p>r+1\). Then the closed active core has at most four non-invariant bits.

Indeed rows \(p,p+1,\ldots,i-1\) are triangular. On the retaining slice choose bit \(p\) as a function of the first \(p-1\) bits. The first \(p\) output bits ignore all bits below \(p\), since \(p>r+1\). The same order and block-saturation proof as for the triangular compiler shows the first \(p\) outputs on this slice distinguish every prefix of length \(p-1\). Therefore the closed square prefix of length \(p-1\) has fibres of size at most two. Its own shorter closed prefix through row \(r+1\) inherits the same bound by counting extensions. For fixed \(u\) and its inactive \(b\), all values of \(v,a\) have the same first \(r\) image bits. The quotient overwrite is independent of \(v\), as above. The last feedback output can split these \(2^{|v|+1}\) inputs into at most two images. Hence \(2^{|v|}\le2\) and \(|v|\le1\). The non-invariant coordinates are among \(c,b,v,a\), with \(c\) present only in the quotient overwrite case. [Retaining-slice argument](triangular-synchronized-resets.md)
