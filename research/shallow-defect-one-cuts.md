# Shallow decoders and lower bounds for defect-one cuts

The [four-state unambiguous clock](shared-witness-cut-cost.md) admits a constant-depth letter selector with one NOT gate, even for a polynomial-size verifier. This gives nearly logarithmic negation lower bounds for the whole cut while retaining polynomial ordinary cut size. It also gives fixed-depth modular lower bounds with every midpoint label equal to one.

## A verifier with one NOT gate

Fix a fan-in-two verifier circuit on external inputs \(x\) and witness inputs \(z\). Give every input and gate value two witness bits, a false rail and a true rail. Form a positive CNF \(P\) by imposing the following clauses.

- For each value, require at least one rail.
- For each \(x_i\), require \(x_i\) or its false rail.
- Write the local gate-value CNF, replacing each positive literal by its true rail and each negative literal by its false rail. Require the output's true rail.

Form a positive DNF \(B\) with terms consisting of both rails of one value, or \(x_i\) and its false rail for one external input. Accept exactly when \(P\land\neg B\). The rail consistency makes the external clauses and gate clauses equivalent to checking the input and the gate equations. A genuine witness extends to exactly one accepting assignment of the rails by evaluating the verifier in topological order. The local check uses constant-width clauses and terms, with a linear number of gates and wires. [Lean verifier identity](OneNegationVerifier.lean) · [Axiom audit](one-negation-verifier-audit.log)

The letter selector outputs enable \(L\lor(P\land\neg B)\) and phase \(p\). Zero enable selects identity, and the enabled phases zero and one select up and down. At the single final transition \(L=1,p=0\). A positive mask filter in the guard gives the [parallel witness projections](parallel-witness-probes.md) with the same number of negations. The graph decoder checks a proposed transcript at the current slot, using one NOT gate in an \(\mathrm{AC}^0\) circuit.

## Almost logarithmically many negations for a small cut

For a P function \(f\) on \(n\) input bits use the positive-output verifier above without original witness bits. Its unique accepting gate transcript is \(w(x)\) on yes inputs. Use time fields \(L,x,p,j\), where \(j\) is a \(q\)-bit candidate index, \(q\ge1\). The midpoint restriction of any cut equals \(f(x)\) by fixing constant ports only.

A small full cut can use \(\lceil\log_2(n+1)\rceil+1\) NOT gates. Use Fischer's inverter on the \(n\) input bits, then compute \(f(x)\), \(w(x)\) and the complementary transcript rails by dual-rail gate evaluation. The strict comparison \(E=[j>w(x)]\) is monotone in \(j\) and the complementary transcript bits. Its recurrence for one digit is \((j_i\land\overline{w_i})\lor((j_i\lor\overline{w_i})\land E_{\rm rest})\). Within the blocks the actual trajectory is at \(2\) exactly when \(A=f(x)\land(p\mathbin{\mathrm{xor}}E)\), and at \(1\) otherwise. XOR uses one more NOT, on \(p\land E\). In the complemented state code \(b_1b_0=3-s\), take the cut
\[
 b_1\lor\bigl(b_0\land(A\lor(L\land j_{\rm low}))\bigr).
\]
The two \(L=1\) layers have low scheduling bits zero except for \(j_{\rm low}=1\) at the terminal layer. At the other tail layer \(p=j=0\) implies \(A=0\). Thus on valid layers this cut is the downset of the actual singleton path. [Fischer inverter bound](https://epubs.siam.org/doi/abs/10.1137/S0097539794275136)

Take \(f\) from Kardeş's Theorem 1.1. Every polynomial-size cut family then requires at least \(\log n-(4+\epsilon)\log\log n\) NOT gates for every fixed \(\epsilon>0\) and sufficiently large \(n\). Here \(n\) counts the exposed input bits at the probe. The full address includes a polynomial-length transcript. The upper bound uses an inverter only on \(x\) and one additional NOT. [Kardeş, preprint](https://arxiv.org/abs/2612.00464)

## Modular depth lower bounds with constant decision labels

Encode each of \(n\) digits by three bits. For a previous digit \(u\), let \(g_u(v)=v-u\bmod6\) on \(0,\ldots,5\) when \(u<6\), fixing digits \(6,7\). For \(u\ge6\) let \(g_u\) be identity. Each \(g_u\) is a digit permutation. The map \(\pi(y)_i=g_{y_{i-1}}(y_i)\) with \(y_0=0\) is a permutation of all binary inputs of length \(3n\), since inversion determines successive digits uniquely. The forward map is local on two digits. For target digits in \(\{0,1\}\) the last inverse digit is \(\sum_i x_i\bmod6\). Add a verifier transcript bit equal to one exactly when that digit is zero. Selecting this coordinate by a mask projects the cut to \(\mathrm{MOD}_6\), while all unmasked midpoint labels are one.

For every fixed prime \(p\), repeating each exposed bit twice or three times projects \(\mathrm{MOD}_3\) or parity from \(\mathrm{MOD}_6\), choosing the modulus different from \(p\). Thus every fixed-depth \(\mathrm{AC}^0[p]\) cut has size \(\exp(n^{\Omega(1)})\) by Razborov and Smolensky. There are \(O(n)\) address bits and \(O(n)\) decoder gates in this example. Inversion itself has a small ordinary circuit that iterates the constant-size digit updates, so ordinary cuts have polynomial size. [Smolensky](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf) · [Parallel witness projections](parallel-witness-probes.md)
