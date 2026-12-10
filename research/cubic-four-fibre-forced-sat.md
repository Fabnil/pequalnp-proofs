# A cubic SAT probe with at most four inputs per fibre

There is a uniform reduction from SAT to a safe forced probe on eight numerically ordered states. Every transition has joint multilinear degree at most three over \(\mathbb F_2\) and every fibre of every physical transition has at most four inputs. The initial state is 1, the unique forbidden finish is 6, and the fixed midpoint probe is state 7. A positive instance forces the probe into every coherent cut and a negative instance forces it out. The graph is generated per supplied SAT instance.

This fits the [bounded-block upper bound](bounded-fibre-block-triangular.md) with a single three-bit block. It shows that an unconditional polynomial-time bound for all such blocks would imply \(\mathsf P=\mathsf{NP}\).

## Physical letters and clock degree

Use the two ordered upper tables

\[
h_0=(0,1,1,2,3,3,3,3),\qquad
h_1=(0,0,0,0,1,2,2,3)
\]

and the letter \(F_{e,j}(x)=2h_e(x)+j\). Both tables have largest fibre four, and \(h_1(x)=3-h_0(7-x)\). With raw bits \(A,B,C\) in decreasing significance, the two \(h_e\) output bits are

\[
\begin{aligned}
U&=BC+A+ABC+e(BC+A+AC+AB),\\
V&=A+B+C+AC+AB+e(B+C).
\end{aligned}
\]

The affine sign \(e\) therefore gives joint degree at most three in these rows. The final bit \(j\) is fresh.

Enumerate all candidate assignments and proposed verifier gate traces \(a\) from the given SAT instance. Let \(P_i(a)=0\), \(1\le i\le h\), be the quadratic local gate checks together with acceptance. For a challenge string \(r\) with \(h+1\) bits, set

\[
Q(a,r)=\sum_{i=1}^h(r_i+r_0)P_i(a).
\]

The all-zero and all-one challenges have colour zero for every candidate. All challenges are zero exactly when every check succeeds, since with \(r_0=0\) each unit vector tests its check. For a fixed candidate and one of four phases, visit the whole challenge cube. Each challenge of colour \(Q\) runs four letters at local slot \(u=2u_1+u_0\). Let \(z\) be a leading pass bit, \(e=u_0+u_1+z\), and \(j=Q+z+\eta(\text{phase},u)\). The four truth tables for \(\eta\), written as bit masks with slot zero least significant, are \(14,9,5,11\). Together they contain ten ones, so the top coefficient of the four-variable polynomial is zero and its degree is at most three.

The clock fields are pass, candidate, phase, challenge, and two slot bits in numerical order. Their total length is \(1+|a|+2+(h+1)+2\), polynomial in the SAT description. The coefficients of \(Q\) list the quadratic local checks multiplied by their challenge selectors. There is no SAT answer, accepting trace or precomputed table of witnesses in the decoder or in the address of the probe.

## Correctness for arbitrary challenge lists

In pass zero the four-letter packet tables are as follows, with the rows of each table ordered by the eight raw inputs.

| Phase | Colour 0 | Colour 1 |
| --- | --- | --- |
| Preparation | \((3,3,3,3,7,7,7,7)\) | \((0,0,0,2,6,6,6,6)\) |
| Test | \((1,1,1,3,7,7,7,7)\) | \((2,2,2,2,6,6,6,6)\) |
| Latch | \((2,2,2,4,6,6,6,6)\) | \((1,1,1,1,7,7,7,7)\) |
| Exit | \((1,1,1,7,7,7,7,7)\) | \((2,2,2,2,4,4,4,4)\) |

Each phase begins and ends with a neutral packet. Preparation sends every state below 4 to 3 and every state at least 4 to 7, since either packet preserves the two halves and the final neutral packet is constant on each. In the test, 3 stays 3 until the first colour one; it then reaches 2, stays within \(\{1,2\}\), and finishes at 1. State 7 remains in the upper half and finishes at 7. In the latch, the initial neutral packet sends 3 or 7 to the upper half and 1 to \(\{1,2\}\). Both packets preserve these respective sets, and the final neutral sends them to 6 or 2. The exit sends these to 7 or 1 by the same invariant-set argument.

Consequently a candidate with all checks satisfied sends every input to 7. A rejected candidate sends inputs below 4 to 1 and the remainder to 7. If \(F\) is one complete pass then \(F(x)=7\) for \(x\ge4\). For \(x<4\) the value is 7 exactly when the SAT instance is satisfiable, and 1 otherwise. The candidate list is nonempty. These calculations hold for any finite middle challenge lists bracketed by zeros, including repeated failures.

## Safety and forcing

Writing \(I(x)=7-x\), reflection of every letter satisfies \(I F_{e,j} I=F_{1+e,1+j}\). The pass bit therefore implements the suffix \(I F I\). Starting from 1, a positive instance reaches the midpoint probe 7 and then finishes at \(I(F(0))=0\). A negative instance reaches 1 at the midpoint and then finishes at \(I(F(6))=0\). In that case the hypothetical midpoint state 7 reaches \(I(F(0))=6\), the forbidden state. Thus the actual word is always safe. Forward closure forces the probe label in both cases, since a safe start visits it in the positive case and its own suffix reaches the taboo state in the negative case.

The same two-pass product has exact rank one in the positive case and rank two in the negative case. In the first case every midpoint input is 7 and finishes at 0. In the second case the two midpoint rails 1 and 7 both occur and finish at 0 and 6 respectively. Thus distinguishing product rank one from rank two is NP-hard under the same four-input fibre promise.

## Uniform and nonuniform cut consequences

On eight states, order and the four-input fibre bound themselves can be verified in deterministic polynomial time from the ANFs. An adjacent descent is a Boolean predicate in six output bits. After testing order, a fibre larger than four exists exactly when some \(F_t(i)=F_t(i+4)\) for \(0\le i<4\). Each predicate has bounded degree after substitution, so one checks it on each aligned clock cube by a coefficient test. On safe graphs of width eight in this class, a uniform polynomial-time algorithm computing one coherent cut, either by point queries or by producing a circuit, exists iff \(\mathsf P=\mathsf{NP}\). The forward implication uses the forced SAT probe. The reverse implication uses fixed-width ordered-word evaluation in the polynomial hierarchy and its collapse to polynomial time under \(\mathsf P=\mathsf{NP}\).

For a single graph per input length, let the verifier read \(n\) unchanged leading raw state bits \(X\) as its external input. Its deterministic trace equations remain quadratic in \(X,a\), so the challenge colour remains jointly cubic. The graph has physical width \(8\cdot 2^n\), polynomial-size decoder description, all starts \((X,1)\), and all final forbidden points \((X,6)\). Within each lane the same proof forces the label of \((X,7)\) at the common midpoint. Across lanes the preserved high prefix maintains order, and the four-input fibre bound holds on the whole chain. This version uses multiple starts and exponential physical width.

Consequently a polynomial size bound on cut circuits for all safe cubic words with blocks of at most three bits and four inputs per fibre implies \(\mathsf{NP}\subseteq\mathsf{P/poly}\). Substitute the raw input into the state coordinates of the common probe. Conversely, under \(\mathsf{NP}\subseteq\mathsf{P/poly}\) every fixed level of \(\mathsf{PH}\) has polynomial-size circuits. This follows inductively by hardwiring the inner polynomial-size circuit into a circuit-SAT or circuit-UNSAT instance. The [bounded-block upper bound](bounded-fibre-block-triangular.md) then gives polynomial-size canonical cut circuits for this class.

The Lean replay checks the bit formulas, joint-degree-bearing offset formula, order, fibre cap and reflection, followed by the full candidate and probe behaviour for arbitrary finite challenge lists. The binary clock assembly and reduction from SAT are textual. [Lean](CubicFourFibrePackets.lean) · [Axiom audit](cubic-four-fibre-packets-audit.log)
