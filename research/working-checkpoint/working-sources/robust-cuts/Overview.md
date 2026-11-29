# Exchanging affine terms in approximate binary assignment circuits

The checked lemmas concern a circuit with nonnegative affine weights, real
biases and binary maxima. A fixed choice of maximum branches gives an affine
form. Cutting at a gate h separates this form into a context and a local term
multiplied by a nonnegative scale. The context accepts another choice of
branches below h and the resulting form stays below the circuit.

Let P and Q be permutations and select branches that attain the circuit at
their binary masks. Suppose the context scale at h for P is at most the one
for Q. Keep the edges of P with context coefficient at least theta, and the
edges of Q with scaled local coefficient at least theta. The union has a
matching of size at least n - 4 epsilon - 2 theta n. To see this, insert the
local form for P into the context for Q, and evaluate at the all-one matrix.
The value is at most n + epsilon. The context for Q and the local form for P
are monotone, so on their respective permutation masks this bounds their
combined value by n + epsilon as well. Since Q attains at least n - epsilon,
replacing the local form for P by that for Q at the smaller scale costs at
most 2 epsilon. Trimming the two support sets costs at most 2 theta n. The
upper approximation inequality on the union adds the last epsilon.

## Application to circuits with disjoint variable sets at affine sums

The following counting argument is analytical. For n >= 4, let the allowed
error be at most n/4096. At each affine gate require the predecessor circuits
with positive coefficients to have pairwise disjoint sets of input
variables. A predecessor's variable set counts both sides of a maximum and
only positive-coefficient inputs at affine gates. First assume that every
affine gate has at most two positive coefficients.

For each permutation P, fix an attaining policy and expand its computation
as a tree of the chosen maximum branches and the positive affine summands.
Each variable occurs at most once in this tree. Indeed, a divergence into
two occurrences of the same variable must happen at an affine gate, where
the two predecessor variable sets are disjoint. Mark an edge of P when its
coefficient at the output is at least theta = 1/4096. The row deficit lemma
bounds the number of unmarked rows by 2 epsilon / (1 - theta), so there are
more than n/3 marked edges. Descend to a subtree with more than n/3 marked
edges until neither child has that many. The stopping subtree has between
n/3 and 2n/3 marked edges, with a strict lower inequality. Its root h occurs
once in the tree, since it contains a marked variable. The context scale is
the product on its output path. The scaled local form has precisely those
marked edges of P in the subtree, and the context omits all of them.

Group the permutations by their selected gate h. In a nonempty group
choose P of smallest context scale. Let W be the rows omitted by the
thresholded context for P, so |W| > n/3. For any Q in the group, use the
exchange theorem. The theorem common_cut_boundary supplies a set J of rows
where the matching uses Q-edges. It satisfies |J| <= 2n/3, |W \ J| <= t and
|sigma(J) \ J| <= t, where sigma = P^{-1}Q and
t = floor(4 epsilon + 2 theta n) <= n/512.

Write B = sum_{i=0}^t binom(n,i). Among uniform k-subsets J, the fraction
with |W \ J| <= t is at most B (2/3)^{|W|-t}. Choose up to t exceptions in W
and require the remaining specified rows to lie in J. A uniform k-subset
contains any fixed u-set with probability at most (k/n)^u. For a fixed J
with size k and a uniform permutation Q, sigma(J) is a uniform k-subset.
At most sum_{i=0}^t binom(k,i) binom(n-k,i) <= B^2 of those k-subsets have at
most t exits from J. Summing over J cancels the denominator binom(n,k).
Summing over k shows the group occupies at most
(n+1) B^3 (2/3)^{|W|-t} of all n! permutations.

The binomial theorem at x = 1/128 gives B <= (1+x)^n x^{-t} <= 2^{n/64+7t}.
The last inequality follows from (1+1/128)^64 <= sum_{j>=0} (1/2)^j = 2.
Since 2/3 <= 2^{-1/2}, the group fraction is at most
(n+1) 2^{3n/64+(43/2)t-n/6} <= (n+1) 2^{-n/16}. Thus at least
2^{n/16}/(n+1) gates are needed.

For general affine fan-in, flatten affine regions at the two inputs of
each maximum and at the output. The leaves of such a region are raw
coordinates or earlier maximum outputs. Two distinct nonconstant leaves
have disjoint variable sets by separating them at their first affine
divergence. Constant leaves contribute to the real bias. Replace each
flattened sum by a binary tree of weighted sums to preserve disjointness.
With a maxima there are at most 2a+1 sums of at most n^2+a leaves, so the
binary circuit has at most n^2+a+(2a+1)(n^2+a+1) gates. It follows that
a = 2^{Omega(n)} is required. The result applies to the usual subset
dynamic program for assignment, whose sums combine one row with a
subproblem on preceding rows, and to other circuits satisfying the same
disjointness condition.

Hertrich and Stargalla obtain an exact real-input lower bound for scalar
tropical circuits by decomposing the Birkhoff polytope into rectangles.
Here the cut exchange and its error bound use only binary matrices and
allow signed biases. The paper is at https://arxiv.org/abs/2607.11540.
