# Sharp rank loss for low-degree ordered maps on a binary chain

Let \(K\) be any field and \(s\ge1\). Order the \(2^s\) binary strings as integers. Let \(f\) be a nondecreasing endomap whose output bits are represented exactly on the Boolean cube by \(K\)-polynomials of total degree at most \(d\). If \(d\ge1\) and \(f\) is nonidentity, then
\[
  (2^s-|\operatorname{im}f|)\,2^d\ge 2^s.
\]
This is sharp for every \(1\le d\le s\). For \(d=0\), the map is constant with defect \(2^s-1\).

## Rank loss at the highest moving bit

Let \(k\) be the largest bit index where an output differs from its input, indexing from the least significant bit. Higher bits stay fixed, so \(f\) preserves each aligned block of \(2^{k+1}\) states. Index the blocks by their high input bits \(h\). Within block \(h\) the \(k\)-th output bit is a threshold on the local index \(j\), equal to \(1[j\ge t_h]\), with \(0\le t_h\le2^{k+1}\). The identity cutoff is \(2^k\). Outputs in the lower half of the block number at most \(\min(t_h,2^k)\), by counting their possible inputs and outputs. The upper half contributes at most \(\min(2^{k+1}-t_h,2^k)\). Thus this block loses at least \(|t_h-2^k|\) image values. The block losses add.

Let \(v\le k\) be maximal with all \(t_h\) multiples of \(2^v\), and put \(r=k+1-v\). The cutoff ignores the lowest \(v\) bits. Fix them to zero, subtract the identity bit, and multilinearize the polynomial in the high bits and the \(r\) remaining local bits. The degree stays at most \(d\). Let \(c(h)\) be the coefficient of the product of all \(r\) local bits. If nonzero, it has degree at most \(d-r\) in the high bits.

For \(r\ge2\) the identity term has zero coefficient there. The full coefficient of a threshold with cutoff \(t_h/2^v\) is the alternating sum of its values on the local cube. Pair inputs differing in their last bit. Their signs cancel when values agree. The only possible noncanceling pair is split by an odd cutoff, giving coefficient \(1\) or \(-1\) over any field. Some scaled cutoff is odd by maximality of \(v\). Every such block loses at least \(2^v\) outputs since \(2^k/2^v\) is even.

For \(r=1\), scaled cutoff \(1\) gives the identity bit and coefficient zero. Scaled cutoffs \(0,2\) give constant bits, so the difference from the identity has coefficient \(-1\). At least one such block exists, and each loses at least \(2^v\) outputs.

A nonzero multilinear polynomial of degree at most \(e\) in \(u\) Boolean bits is nonzero on at least \(2^{u-e}\) inputs. Choose a maximal monomial with nonzero coefficient under support inclusion. Fixing variables outside its support preserves that coefficient, and some assignment inside the support then gives a nonzero value by unique multilinear interpolation. Apply this to \(c\) with \(u=s-k-1\) and \(e=d-r\). There are at least \(2^{s-d-v}\) blocks in its support. Each loses at least \(2^v\) outputs, proving the bound. The support estimate is the Boolean-cube case of Alon–Füredi. [Finite-grid formulation](https://arxiv.org/abs/1508.06020)

The proof also gives \(r\le d\). Thus all cutoffs at the highest moving bit are multiples of \(2^{\max(0,k+1-d)}\). If the defect is at most \(H>0\), then \(k+1\le d+\lfloor\log_2 H\rfloor\), because at least one block loses \(2^v\) or more.

## Equality, products and the full chain

For \(1\le d\le s\), select \(d-1\) high bits and set the least significant bit to zero exactly when the selected bits are all one. Keep the high bits unchanged. Each pair with fixed high bits is unchanged or merged to its even member, preserving order. The low output bit is \(x_0(1-\prod_{i=1}^{d-1}x_i)\) and every other output bit is an input bit. Exactly \(2^{s-d}\) pairs are merged. The product is empty when \(d=1\).

Every letter in a word has rank at least that of the full product. Hence a word of defect \(H<2^{s-d}\) and bit degree at most \(d\ge1\) consists of identity maps. A degree bound on the joint binary clock/state decoder implies the state-degree bound at every fixed address. Even over \(\mathbb F_2\), on an exponential-width full binary chain with polynomial defect, a decoder with any nonidentity letter needs state degree at least \(s-\log_2 H\).

The full binary chain matters. On \(0,\ldots,2^s\) with \(s+1\) encoding bits, clip the last state to \(2^s-1\) and leave all others fixed. The highest output bit is zero and each low output bit is \(x_i\lor x_s\). This has an exact degree-two representation over every field and a degree-one representation on the valid codes over \(\mathbb F_2\), where \(x_i+x_s=x_i\lor x_s\) on that domain. Its defect is one. Thus a degree guarantee solely on the valid states of an arbitrary truncated chain need not force large loss.

The theorem concerns exact degree of every output bit. A degree bound on just the low bits can still give useful, nontrivial compilers. [Low-bit arithmetization](arithmetized-ordered-cuts.md)


## Joint time and state arithmetization

Suppose a family of ordered letters \(f_t\) has \(q\) free binary clock bits and \(s\) state bits. Assume the exact degree bound \(d\ge1\) holds jointly in the time and state variables. If any letter moves a state, then
\[
  2^d\sum_{t\in\{0,1\}^q}(2^s-|\operatorname{im}f_t|)\ge 2^{q+s}.
\]
Take the highest moving state bit and the common cutoff divisor across all pairs of a clock address and a block. The same extracted coefficient now depends on \(q+s-k-1\) high state and clock bits and has degree at most \(d-r\). Every point of its support pays at least \(2^v\) units of rank loss in its own letter and block. The same argument applies after restricting any clock coordinates.

In a word with full-product defect at most \(H>0\), each individual letter loses at most \(H\). Consequently on any clock subcube containing a nonidentity letter, the proportion of nonidentity letters is at least \(2^{s-d}/H\). This constrains the density of nontrivial letters as well as their degree.


## Cuts with defect near the minimum

Assume \(1\le d\le s\) and let \(D=2^{s-d}\) be the necessary defect of a nonidentity letter. The word's full-product defect is at most \(H\). Suppose \(H\) is polynomial in the binary description length, and \(H-D\) is bounded by a fixed nonnegative integer. A safe graph with polynomial-time transitions and start membership then has a canonical cut in a fixed level of the polynomial hierarchy, and a uniform polynomial-time compiler under \(\mathsf P=\mathsf{NP}\).

Before the first nonidentity step, reachability is start membership. Find that step and the most recent nonidentity step before any queried layer using interval search with the NP predicate that some time and state in the interval witnesses a changed state. After the first step, maintain the following coordinate system at layer \(t\). Take the image of the last nonidentity letter and pad it to exactly \(2^s-D\) states by leaving exactly \(D\) image holes excluded. For definiteness, exclude its first \(D\) holes. A fixed output's image membership can be decided by binary search on the source chain. Testing whether an interval contains a hole is therefore an NP query, and repeating interval search \(D\) times lists all excluded states in polynomial time with that oracle. The remaining states have mutually inverse order coordinates obtained by skipping the excluded list.

An identity letter keeps the coordinate system and acts as identity. A nonidentity letter maps everything into its own image, included in the next layer's coordinates. Thus the word after the first nonidentity step becomes an ordered word on \(2^s-D\) states with transitions in \(\mathsf P^{\mathsf{NP}}\). Its full product contains all terminal states reached from the full first-letter image, of cardinality at least \(2^s-H\). Its defect is at most \(H-D\). The starting mask in the new word is the first-letter image of the original allowed start set. Membership is in NP by guessing an allowed preimage. Returning from the new coordinates needs only the excluded-state lists. The existing fixed-defect trajectory and canonical-cut algorithm applies with this transition oracle. [Fixed-defect cut bound](relativized-succinct-parity-cuts.md#fixed-defect-under-the-same-relative-collapse)

Lean checks the full coefficient of an integer threshold and the one-bit coefficient after subtracting identity. The sharp defect bound and the joint clock-state statement are proved above. [Coefficient lemmas](BinaryThresholdCoefficient.lean) · [Axiom audit](binary-threshold-coefficient-audit.log)
