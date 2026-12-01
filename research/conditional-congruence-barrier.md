# Dense modular clause failures on congruence slices

Fix a modulus \(m\ge3\). There is a Boolean cube, a nonempty slice \(C\) defined by singleton congruences modulo \(m\), and a conjunction \(T\) of \(t\) modular tests with \(\Pr[T\mid C]\ge e^{-1/3}\), for which every singleton congruence system \(E\) satisfying \(C\cap E\subseteq T\) has
\[
 \Pr[E\mid C]\le \exp(-c_m t).
\]
Another such system attains conditional mass \(\exp(-O(t))\). The density of \(T\) can even tend to one. As the failure condition of a signed modular OR clause, \(T\) thus has no equality refinement of density polynomial in its conditional density. The obstruction applies on an actual slice of a uniform Boolean cube.

## A mixed-difference estimate for additive labels

Let \(H\) be a finite abelian group. Each of \(t\) independent blocks supplies a label with distribution \(\mu_i\) on \(H\), and also has a designated alternative label \(b_i\). A system of equations accepts when the sum of the block labels equals a fixed \(b\in H\). Suppose replacing any nonempty set of the blocks by their designated labels makes the probability of acceptance zero. Write \(\widehat\mu_i(\chi)=\mathbb E_{Y\sim\mu_i}\chi(Y)\). Assume for every \(i,\chi\) that either \(\widehat\mu_i(\chi)=\chi(b_i)\), or \(|\widehat\mu_i(\chi)|\le\eta\) for a fixed \(0<\eta<1\). Then the probability \(\alpha\) of acceptance on the original product is at most \(\exp(-c_\eta t)\) for all sufficiently large \(t\), with no dependence on \(|H|\).

For any \(J\subseteq[t]\) with \(|J|=k\), convolve \(\mu_i-\delta_{b_i}\) for \(i\in J\) and \(\mu_i\) for the other blocks. Its atom at \(b\) is exactly \(\alpha\). In the convolution expansion, every other atom at \(b\) is zero by the replacement hypothesis. For each character \(\chi\), let \(S(\chi)=\{i:\widehat\mu_i(\chi)\ne\chi(b_i)\}\) and \(s(\chi)=|S(\chi)|\). Taking absolute values in Fourier inversion gives
\[
 \alpha\le 2^k\mathbb E_{\chi\in\widehat H}
     \big[1_{J\subseteq S(\chi)}\eta^{s(\chi)-k}\big].
\]
The expectation uses the uniform character. A term survives only when all difference factors are active, and each other active factor costs at most \(\eta\). Averaging over uniform \(J\) of size \(k\) gives
\[
 \alpha\le 2^k\max_{k\le s\le t}\frac{\binom{s}{k}}{\binom{t}{k}}\eta^{s-k}
 \le \left(\frac{2e^a k}{a e t}\right)^k,\qquad a=-\log\eta>0.
\]
The last bound uses \(\binom{s}{k}/\binom{t}{k}\le(s/t)^k\) and the maximum of \(s^k e^{-as}\) over \(s\ge0\). Taking \(k=\lfloor c t\rfloor\) for sufficiently small \(c=c(\eta)>0\) proves the estimate.

## A Boolean congruence slice

First take \(m\ge5\), \(t\ge2\) and \(L\ge\lceil\log_2 t\rceil\). In block \(i\) use two Boolean header bits \(u_i,v_i\) and, for \(j\in[L]\), three Boolean bits \(d_{ij},a_{ij},b_{ij}\). Define \(C\) by the \(tL\) equations
\[
 u_i+v_i+d_{ij}+a_{ij}+2b_{ij}\equiv2\pmod m.
\]
The left side lies between zero and six. Since \(m\ge5\), the only possible value congruent to two is exactly two. For header \(00\), each data bit \(d\) is free and its slack bits are \((a,b)=(d,1-d)\). For headers \(10,01\), each data bit is again free and the slack is \((1-d,0)\). For header \(11\), all data and slack bits are zero. Hence the uniform measure on \(C\) is the product of \(t\) independent blocks, each with \(3\cdot2^L\) good points and one bad point. Define
\[
 T=\bigwedge_{i=1}^t [u_i+v_i\in\{0,1\}\pmod m].
\]
Its conditional density is \((1+(3\cdot2^L)^{-1})^{-t}\ge e^{-1/3}\). As \(2^L/t\) tends to infinity this density tends to one. On \(C\), \(T\) is the failure set of the width-\(t\) OR of singleton equality tests \([u_i+v_i=2\pmod m]\).

On a single block write \(g_{00}\) for the good point with data all ones, \(g_{10}\) for the good point with data all ones, and \(g_{01}\) for the good point with data all zeros. The headers distinguish the first two points. The bad point is \(g_{10}+g_{01}-g_{00}\) as an identity of integer coordinate vectors. A linear map sending raw block bits to contributions to any list of congruences therefore maps the bad point into the affine hull of the good labels. If a character is constant on the good labels, its constant value equals its value on the bad label by the same identity.

The good distribution is an equal mixture of three headers, with independent uniform Boolean data in each. Any modular linear form takes one affine function of the data on each header. If the form is nonconstant on one header, fixing all data bits except one with a nonzero coefficient shows that no residue has probability above \(1/2\) on that header. The mixture then has no atom above \(5/6\). If the form is constant on every header and nonconstant over the mixture, its maximum atom is at most \(2/3\). For a nonconstant character of the block labels this proves a uniform gap. In detail, if \(p_j\) are the probability masses on roots of unity of order dividing \(m\), then
\[
 1-\left|\sum_{j=0}^{m-1}p_j e^{2\pi i j/m}\right|^2
 \ge (1-\cos(2\pi/m))\big(1-\textstyle\sum_j p_j^2\big)
 \ge (1-\cos(2\pi/m))/6.
\]

Let \(E\) be any conjunction of congruence equalities. Use \(H=(\mathbb Z_m)^{\#E}\), the vector of contributions to the equations as the label, and uniform good points for the \(\mu_i\). If \(C\cap E\subseteq T\), replacing any nonempty set of blocks by their bad points makes acceptance impossible. The mixed-difference estimate gives \(\Pr[E\mid C\cap T]\le e^{-c_m t}\) and hence the same bound on \(\Pr[E\mid C]\). A matching exponential lower bound on the largest possible certificate density comes from imposing \(u_i+v_i=1\) in every block, at cost \((2\cdot2^L/(3\cdot2^L+1))^t\). Moduli dividing \(m\) may also occur in \(E\), by lifting the equations to modulus \(m\). More generally the same proof works for any fixed common multiple of the moduli used, with constants for that multiple.

For \(m=3,4\), retain the header and data bits. For each data bit \(d\) add Boolean bits \(w,s_1,s_2,s_3,s_4\), and replace its original equation by the following four, all modulo \(m\).
\[
 w+s_1-u=0,\quad w+s_2-d=0,\quad u+d+s_3-w=1,\quad v+w+s_4=1.
\]
The left sides lie respectively in \([-1,2],[-1,2],[-1,3],[0,3]\), so the displayed congruences are exact integer equations already for \(m=3\). The first three enforce \(w=u\wedge d\) with unique slacks, and the last forbids \(v=w=1\), also with unique slack. The three good headers still admit all data strings, and the bad header admits only the all-zero data string. On any fixed good header the remaining coordinates are affine in the free data, with the same dispersion bound. An affine square through the bad point is obtained by putting \(d=1-u\), \(w=0\), and \((s_1,s_2,s_3,s_4)=(u,1-u,0,1-v)\) for every data bit. Its three good vertices imply the same integer affine dependence of the bad point. The proof and numerical density bounds therefore apply for every \(m\ge3\).

## Exactly uniform and jointly uniform probes

Individual uniformity can hold even in the constant-density example. Add an independent uniform \(z\in\mathbb Z_m\) to the slice. Represent it by \(m\) Boolean bits \(e_0,\ldots,e_{m-1}\) under the single equation \(\sum_a e_a=1\pmod m\), and set \(z=\sum_a a e_a\pmod m\). The equation forces exactly one bit to be one. Replace the \(i\)-th probe by \(z+u_i+v_i\), retaining acceptable residues \(\{0,1\}\). Every probe is exactly uniform under the enlarged slice. At \(z=0\), the clause failure has density at least \(e^{-1/3}\) in the product of blocks. At every other fixed \(z\), at least one of the good statuses zero and one is excluded in every block. The passing probability per block is at most \((2\cdot2^L+1)/(3\cdot2^L+1)\le3/4\). The enlarged failure has conditional density at least \(m^{-1}e^{-1/3}\), and any exact congruence certificate still has conditional mass \(e^{-\Omega_m(t)}\) by splitting over the mask. For mask zero, the additional congruences become equations on the original blocks after the mask coordinates are fixed.

For \(k=o(t)\), one can make the \(t\) probes exactly \(k\)-wise uniform. Choose \(r=O_m(k\log(e t/k))=o(t)\) and a matrix \(B\in(\mathbb Z_m)^{r\times t}\) with two properties.

- Every set of at most \(k\) columns has full column rank modulo every prime dividing \(m\).
- For every nonzero \(z\in(\mathbb Z_m)^r\), the vector \(zB\) has at least \(t/4\) nonzero entries.

An independent uniform matrix has both properties with positive probability for large \(t\). For the first, modulo a prime \(p\), each specified nonzero column relation holds with probability \(p^{-r}\). The number of relations of support at most \(k\) is at most \((2ep t/k)^k\). Take a sufficiently large constant in \(r\) and union bound over relations and primes. For the second, fix a nonzero seed \(z\). Each coordinate of \(zB\) is uniform on the nontrivial subgroup generated by the entries of \(z\), independently of the others. Its probability of being nonzero is at least one half. A Chernoff bound gives failure probability \(e^{-\Omega(t)}\), and the union bound over \(m^r\) seeds still tends to zero.

Encode each \(z_j\) by its own one-hot block and take probes \((zB)_i+u_i+v_i\). Full column rank modulo \(p\) gives an invertible minor modulo the corresponding prime power. The Chinese remainder theorem therefore makes the map to every \(k\) or fewer mask coordinates surjective. A uniform seed gives uniform joint outputs on those coordinates, and adding the independent block statuses preserves that uniformity. At any nonzero seed the entire conjunction has density at most \((3/4)^{t/4}\) by the distance property. Thus its conditional density on the enlarged slice is between \(m^{-r}e^{-1/3}\) and \(m^{-r}+e^{-\Omega(t)}\). Every exact congruence certificate there has conditional mass at most \(m^{-r}e^{-c_m t}+e^{-\Omega(t)}=e^{-\Omega_m(t)}\), by conditioning on the full seed. Imposing seed zero and every block status equal to one gives a certificate of mass \(e^{-O_m(t)}\). In particular, even exact agreement with the uniform law on every \(k=o(t)\) probes leaves an exponential separation between certificate mass and any fixed power of the failure density. The masked clause can use only singleton equality literals by testing each forbidden residue for each probe, giving \((m-2)t\) literals. The joint uniformity assertion concerns the underlying residue probes.

## Number of congruences

Every nonempty certificate also needs \(\Omega_m(t)\) equations. Fix any point in \(C\cap E\), including its mask if present. In each block choose one alternative point with an excluded status. Such a status exists at every fixed mask because the three available statuses are distinct and only two residues pass. Let \(c_i\in(\mathbb Z_m)^h\) be the change in the vector of left sides of the \(h\) equations of \(E\) when replacing block \(i\) by its alternative. The slice remains valid for every set of replacements. Any nonempty subset of the \(c_i\) with sum zero would therefore give another point in \(C\cap E\) that fails \(T\). The sequence \((c_i)_{i=1}^t\) is zero-sum-free, and the Davenport constant of \((\mathbb Z_m)^h\) is \(O_m(h)\). This yields the claimed count. The certificate specifying the mask zero and each block status one uses \(t+r\) equations, so the count is sharp up to constants. [Chattopadhyay–Goyal–Pudlák–Thérien, Corollary 9 and Theorem 10](https://www.cs.mcgill.ca/~navin/Papers/main12.pdf)

## The group-exponent distinction

For a fixed finite abelian group \(G\), consider conjunctions of tests that allow any subset of \(G\) as an accepting set. The relative certificate property asks for a subset of any positive conditional-density conjunction on any singleton slice, defined by further singleton equations and having conditional density at least a fixed power of the original density. This property holds precisely when every element of \(G\) has order at most two.

If \(G\) contains an element of order \(m\ge3\), use its cyclic subgroup for the displayed slice and tests. Extra \(G\)-valued equations still have additive labels, and their characters have order bounded by the exponent of \(G\). The affine relation of the bad point and the dispersion proof carry over with this fixed exponent, giving the same obstruction.

If \(G\cong\mathbb F_2^d\) with \(d\ge1\), singleton slices are affine binary spaces. Each forbidden value of a group test defines an affine failure cell of codimension \(r\le d\) in the current slice. When such a cell is active, write it as \(A(z)=0\) with a surjective affine map \(A\) to \(\mathbb F_2^r\). For each nonzero \(a\), the hyperplane \(a\cdot A(z)=1\) avoids the cell and contains half the current slice. Over choices of \(a\), each good point is in \(2^{r-1}\) of the \(2^r-1\) hyperplanes. Some choice therefore raises conditional density by at least \((1-2^{-d})^{-1}\). Repeat until every forbidden cell is absent. Cells once absent remain absent, and positive density persists. For starting density \(\delta\), the number of hyperplane restrictions is at most \(\log(1/\delta)/\log(1/(1-2^{-d}))\). Their intersection has relative density at least \(\delta^{\log 2/\log(1/(1-2^{-d}))}\) and is a singleton certificate. The trivial group gives only constant tests.

## Scope of the obstruction

All auxiliary bits used here are ordinary coordinates of the ambient cube, whose admissible values are defined by the displayed singleton system. Density is measured on these coordinates. Existential projection over additional witnesses is a different operation and can change the measure. The example applies to successive congruence restrictions on the actual cube. Its unmasked slice has log-density cost \(\Theta(tL)\). Adding arbitrary free spectator bits leaves that cost and the certificate conclusion unchanged, since one can condition on all spectator assignments when bounding a certificate that uses them. The ratio of the slice cost to ambient input length can therefore be made arbitrarily small.

The statement concerns exact singleton refinements of a clause failure on the current slice. It leaves open shared certificates built from a different family of events or methods that simplify the circuit with controlled error. On the original, unrestricted uniform cube, Chattopadhyay–Lovett's density-versus-decomposition lemma still gives a large singleton subcell of a dense fixed-group conjunction by recursion. Applying that lemma to the intersection with the current slice charges the already-spent density cost again. The example shows why an estimate depending only on the *conditional* failure density cannot replace that step in general. [Chattopadhyay–Lovett, Lemma 17](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf)
