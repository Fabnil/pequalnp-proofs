# An ordinary separator is an ordinary cut on three ordered states

Let \(U,V\subseteq\{0,1\}^n\) be disjoint. Suppose \(R_+(x,u)\) and \(R_-(x,v)\) verify membership in them with certificate lengths \(a,b\) respectively. A separator returns one on \(U\) and zero on \(V\). Use the same graph for all \(x\) of length \(n\).

**Theorem.** A succinct safe graph on the chain \(0<1<2\) has a fixed literal-wired probe for each \(x\). Every coherent cut supplies a separator at those probes. Every separator supplies a coherent cut, with constant gate overhead in both directions. The full transition product has rank two. The graph decoder reads the two certificate predicates and performs fixed phase tests, without computing a separator, selecting a certificate, or storing an expanded word.

## The two scans

Start at 0 and forbid 2 at the finish. Concatenate one block per \(x\). For a positive certificate slot apply \(112\) on success and identity otherwise, where a table lists the outputs on \(0,1,2\). Probe state 1 after the positive scan. For a negative certificate slot apply \(022\) on success and identity otherwise. The last edge of every block applies \(002\). Each table is nondecreasing.

The actual start orbit is 0 at every block boundary. A successful positive scan raises it to 1, and disjointness then excludes all successful negative slots. The reset sends it back to 0. Without a successful positive slot the negative updates leave it at 0. The same block fixes state 2 throughout. Moreover its image is contained in \(\{0,2\}\) by the last update, so the full product has rank exactly two.

On \(U\), the positive scan puts the start orbit at state 1 at the probe. On \(V\), a suffix from state 1 at the probe reaches 2, and state 2 persists to the forbidden finish. These are ordinary reachability implications and hold for all coherent cuts regardless of gate basis or behavior at other addresses.

Given a separator \(f(x)\), include state 0 and also state 1 when \(f(x)=1\), on each layer of block \(x\) before its last edge. Reject state 2. A positive guarded update is coherent because it can raise state 0 only in a positive block, and a negative guarded update is coherent because its block rejects state 1. The last edge sends both low states to 0, so it lets the next block choose a different label at state 1. Use the same formula at the terminal layer with its data bits pinned to zero. This terminal label rejects state 2.

## Addressing and gate budgets

Take \(p=\max(a,b)\) and test unused certificate bits for zero. Give each block four parts of \(2^p\) edges each, in an ordinary binary address. The first part is the positive scan, the second is idle, the third is the negative scan, and the fourth is idle except for the reset at its final edge. The layer code is a leading terminal bit, the \(n\) data bits, two part bits and the \(p\) candidate bits. The probe sets the leading bit to zero, the part to the third part, the candidate to zero and the state to 1. The full horizon is \(2^{n+p+2}\) edges.

A circuit describing the deterministic update uses one copy of each certificate checker, \(O(p+1)\) gates for the padding and phase tests, and constant size state logic. If the input format includes two layer addresses, verifying succession takes \(O(n+p+1)\) additional gates. The ordinary cut forward and reverse maps cost at most a constant number of extra gates, since the separator is used once and only the original data ports are exposed at the probe. The maps work for partial Boolean separators of any disjoint pair, including pairs that do not partition the data cube.

If the representation requires all four binary state codes, place a dummy state above state 2 and send it to 2 at every step. The padded maps preserve order, and the padding leaves the probes and full product rank intact.

For a syntactically positive version, encode a state \(q\) by the two bits of \(2-q\) on the three valid state codes. The cut label from a positive separator \(f\) is \(b_{\rm hi}\lor(b_{\rm lo}\land f(x))\), with two extra gates. The phase and terminal ports are unused by the label. For bipartite perfect matching this imports the monotone lower bound of Rao while permitting polynomial-size ordinary cuts. For a total \(f\in\mathrm{NP}\cap\mathrm{coNP}\), apply the theorem to its yes and no sets to get ordinary cut size equal to ordinary Boolean circuit size up to a constant. The construction does not assert a lower bound for those ordinary circuits. [Matching lower bound](https://eccc.weizmann.ac.il/report/2026/129/revision/5/download/)

The three nonidentity tables can alternatively be written using \(A=002\) and \(B=122\). The positive action is \(A\) followed by \(B\), and the negative action is \(B\) followed by \(A\). Allow idle slots as before and give each test two subslots. At an active positive macro's intermediate layer accept only state 0. At an active negative macro's intermediate layer accept 0 and 1, since its branch has \(f(x)=0\). Use the ordinary label during an idle macro. This variant has two nonidentity generators. The cut uses one copy of each verifier to distinguish the intermediate macro labels.

## The ordinary two-state bound

On two ordered states every nondecreasing update is identity or constant. In a safe common word from start 0 with forbidden state 1, the final constant, if any, has value 0. Accept both states at all layers strictly before the endpoint of that reset. At every later layer accept only state 0. If there is no reset, accept only state 0 throughout. This is coherent, and it depends on a single fixed numerical cutoff. Comparing a binary layer address to a hardwired constant uses a linear number of gates in the address length and one NOT, with a complemented state bit. The cutoff can be hardwired once for the common word.

Thus polynomial address length already guarantees a small ordinary cut on two states. The [two-state interpolation construction](binary-monotone-clock.md) obtains its separator by imposing data monotonicity across blocks. The three-state construction here implements the forcing in the graph itself and needs no monotonicity of cut labels as a function of the data.

Moreover, under a fixed-state literal-wired probe, the two-state cutoff label is constant or a linear threshold of the data. Every address bit is a constant, a data bit, or its complement, so for two bits the numerical address has the same sum on the two odd inputs as on the two even inputs. A single threshold cannot accept both odd inputs and reject both even inputs. In particular the three-state construction with \(U\) the odd inputs and \(V\) the even inputs uses the minimum width for an ordinary forced XOR probe of this form. [Lean cutoff and XOR obstruction](BinaryOrderedCut.lean)

The general equivalence between disjoint verifier pairs and short graph cuts was already available for wide two-edge graphs. This construction gives the separator transfer with constant physical width, ordered deterministic transitions, a rank-two product, and literal address projection. [Prior layered-graph transfer](https://github.com/Fabnil/pequalnp-proofs/blob/8b79bf405214356db3f2bbdc2a7da7ef2b450763/research/layered-cut-equivalence.md)

[ThreeStateSeparator.lean](ThreeStateSeparator.lean) verifies the rank-two product, both forced probe directions for arbitrary cuts, and the equivalence with the explicitly compiled separator cut. The succinct binary addressing, gate bounds and embedding into the four-code representation are given in the text. [BinaryOrderedCut.lean](BinaryOrderedCut.lean) verifies the two-state cutoff and its failure to read XOR under the affine sum identity of literal-wired addresses.

## Reading a unique witness in parallel

Suppose the original verifier \(W(x,w)\) has at most one accepting \(p\)-bit witness per data input. Use \(U\) on the expanded data field \((x,i)\) to mean that an accepting witness has bit \(i=1\), and \(V\) to mean that it has bit \(i=0\). In each case the certificate is the witness, checked together with one indexed bit condition. The two sides are disjoint by uniqueness. Invalid indices belong to neither side.

A \(g\)-gate cut of the resulting common graph gives a correct witness on every populated row. Use one copy at the fixed wired probe for each \(i\). All \(p\) reads are parallel, with at most \(pg+2\) gates including the two shared constants, and depth of one copy with fixed inputs. Empty rows leave all witness bits free. The [earlier witness extraction](OrderedWitnessCut.lean) uses the same gate bound with successive dependent addresses.
