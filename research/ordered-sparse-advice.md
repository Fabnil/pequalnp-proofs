# Sparse independent blocks and shared cut advice

There are $k$ independent input blocks. Each block has $M$ rows and $B$ columns. Every row contains one mark, with the option of one empty row per block. The desired bit for a block reports whether it contains an empty row. All other bits accessible to the raw oracle may be fixed arbitrarily. Query algorithms can access the raw bits and an ordinary $\mathsf{NP}$ oracle relative to those bits. They receive the same $a$-bit advice for all $k$ inputs. The advice may depend arbitrarily on the entire table.

One fixed safe ordered word with identity and the two tables $0012,1233$ gives all these bits by forced probes. The same is true for $0013,1233$. All other two-generator alphabets admit a simulation by the preceding advice model, regardless of cut-query adaptivity, when the underlying graphs are shared across inputs. The advice lower bound below therefore separates the exceptional alphabets from the other pairs on this sparse promise.

## A finite direct-product bound

For each fixed advice, execute the $k$ decoders in succession on their respective input indices. They need not share work. Let $r\ge1$ bound the number of raw reads by the verifier on each fixed witness for any relative NP query. Let $b$ bound the bit length of a padded joint transcript, including all direct query bits, the least accepting witness for each affirmative NP answer, and the raw replies on that witness's path. Let $B>r$, $C=b+2k$, and set
$$
\lambda=\frac{r}{M\log_2(B/r)}.
$$
If $\lambda(C+1)\le 1/2$, the following probability bound holds for each fixed advice:
$$
\Pr[\text{all }k\text{ output bits are correct}]
\ \le\ 2^{2-k/3}+2^{-3k}+\left(\frac{3}{2^{5/3}}\right)^k .
$$
The distribution uses independent fair bits $\sigma_i$ for the empty-row flags. Independently in each block, choose each marker uniformly among its $B$ positions. If $\sigma_i=1$, also choose a uniform row and erase its mark. In particular the value of the block predicate is $\sigma_i$.

### The transcript domains

For a fixed advice, a joint transcript determines a CNF $D$ of width at most $r$ over the raw bits, with at most $2^b$ distinct transcript domains. A direct raw reply or a recorded path of the verifier imposes unit clauses. A rejecting NP answer excludes every accepting witness and path, and a positive answer excludes every accepting witness lexicographically before its recorded least witness. Each exclusion is a clause on at most $r$ raw bits. Positive replies also include the accepting path for the recorded witness. All queries in the transcript are fixed by the earlier replies. Choosing the least accepting witness and its actual path makes the domains disjoint, even when an NP query has many witnesses. The proof uses width only and imposes no bound on the number of clauses.

### Deleting a random row

For a width-$r$ CNF $D$ let $p_\sigma=\Pr[D\mid \sigma]$. Call a currently marked row critical at a satisfying assignment if erasing that row's mark violates $D$. Whenever $p_\sigma>0$,
$$
\mathbb{E}[\#\text{critical rows}\mid D,\sigma]
\ \le\ \frac{r\log_2(1/p_\sigma)}{\log_2(B/r)}.
\tag{1}
$$
To prove this, first reveal the choices of the already erased rows and then reveal the live marker locations in a uniformly random row order. Before conditioning on $D$, the choices of erased rows and their remaining marker positions are uniform. The deficiency in their joint entropy after conditioning is $\log_2(1/p_\sigma)$. The erased-row choices have nonnegative entropy deficiency. By the entropy chain rule, the sum of expected live-marker deficiencies is at most $\log_2(1/p_\sigma)$, each deficiency measured from $\log_2 B$.

At a critical row, select a clause falsified by erasure. It has no negative literal in that row, because after erasure all such literals would be true. Once the other rows of this clause have been revealed, every other literal is false. All satisfying completions of the revealed prefix must place the current mark in at most $r$ listed columns. This condition on the support is already determined by the revealed prefix. With probability at least $1/r$ all the other live rows of the selected clause precede the critical row in the random order. In that event the marker entropy is at most $\log_2 r$. Charging the resulting expected deficiency to the critical rows proves (1).

Now fix $\sigma_0$ and let $z$ be its number of zero coordinates. Write $q_s$ for the average of $p_\sigma$ over flags obtained from $\sigma_0$ by adding $s$ ones. A uniform flag in layer $s+1$ is obtained by choosing a uniform flag in layer $s$, choosing one of its $z-s$ remaining eligible blocks, then erasing one uniform row in that block. The only way to leave $D$ under this operation is to choose a critical row. By (1),
$$
q_{s+1}\ \ge\ q_s-\frac{\lambda}{z-s}
      \mathbb{E}_{\sigma}\big[p_\sigma\log_2(1/p_\sigma)\big]
\ \ge\ q_s\left(1-\frac{\lambda\log_2(1/q_s)}{z-s}\right).
\tag{2}
$$
The convention $0\log(1/0)=0$ covers empty domains. The last step is concavity of $u\log_2(1/u)$.

### Bounding simultaneous agreement

A transcript with output vector $\sigma_0$ succeeds only on that flag vector. Its successful probability is $2^{-k}p_{\sigma_0}$. If $p_{\sigma_0}<2^{-C}$, summing this bound over all transcripts costs at most $2^{-3k}$.

Suppose $p_{\sigma_0}\ge2^{-C}$ and $z\ge k/3$. From (2), $q_s\ge p_{\sigma_0}/2$ for $0\le s\le\lfloor z/2\rfloor$. In fact, as long as the preceding $q_s$ remain at least $p_{\sigma_0}/2$, their logarithmic factors are at most $C+1$. The product of the lower factors in (2) is at least $1-\lambda(C+1)\sum_{s<\lfloor z/2\rfloor}(z-s)^{-1}\ge1/2$. The induction follows. These layers contain at least $2^{z-1}$ flag vectors. Thus the total probability of the transcript domain is at least $2^{z-2}$ times its successful probability. Disjointness of the transcript domains gives the term $2^{2-k/3}$.

The probability of fewer than $k/3$ zeros in the independent flags is at most $(3/2^{5/3})^k$, by applying Markov's inequality to $2^{\sum_i\sigma_i}$. This proves the bound. A union bound over all $2^a$ advice strings is valid even for advice chosen by an unrestricted function of the whole raw table. For example, $k\ge100(a+1)$ and the above condition on $\lambda(C+1)$ suffice to produce one table on which no advice works. If the resource bounds per block and the advice length are polynomial in $n$ and $M,B$ are exponential in $n$, these conditions hold by taking polynomially many independent blocks from a sufficiently large family. This does not obstruct a packed vector for a family of only as many blocks as there are advice bits.

## Simulating cut labels with short advice

Use shared graphs with fixed start $0$, forbidden finish $3$, and a safe actual start trajectory. For a graph, let $h$ be the first layer from which the trajectory starting in $3$ reaches the forbidden finish $3$. This exists because the final layer has an empty suffix. By monotonicity the property then holds at all later layers. In the backward cut every label before $h$ is one. At or after $h$ the suffix starting with $0$ is safe and the suffix starting with $3$ is forbidden, so their trajectories remain distinct through that suffix. One binary index $h$ per shared graph is sufficient advice.

If either of the two nonidentity generators has rank at most two, the exact backward label after $h$ is in $\mathsf{P}^{\mathsf{NP}}$ relative to the raw oracle. A rank-one letter cannot occur in that suffix. Before the first rank-two generator of this type, only powers of the other letter occur after ignoring idles. Find the first reset and count those preceding powers truncated at three, using existential index queries. Evaluate the queried state through the first rank-two factor. The two extreme trajectories occupy the two image points in order. The point reached by the queried state determines its terminal side immediately. Without that factor, the truncated powers evaluate the entire suffix. The identical argument uses the first rank-losing mixed pair when both generators have rank three and a mixed pair loses rank. The initial word before such a pair has the form $\beta^*\alpha^*$ after removing idles, if the chosen pair is $\alpha\beta$.

For the remaining rank-three pairs with a common ordinal threshold $b\in\{0,1\}$, use the fixed ordinal cut on the whole word. Its accepted set stays below the top ordinal of the latest image. The forbidden state $3$ is either outside that image or is its top point. Thus this case needs no high-terminal promise on the original start-$3$ trajectory. The only pairs left are $0012,1233$ and $0013,1233$. [Alphabet classification](ordered-two-generator-barrier.md) · [Exact evaluation after the threshold](ordered-complementary-probes.md)

For any polynomial number of shared graphs of the simulated types, the list of $h$'s is a polynomial-bit advice string shared by all inputs. Fix the resulting cut on each whole graph, so all repeated reads are consistent. Any reduction correct for every choice of cuts has to work with these cuts. Substituting the ordinary relative NP algorithms yields the decoder contradicted by the direct-product bound, even if the cut reads were fully adaptive. The same argument applies to shared four-state words with no identity letters, using free compression to three states and the rank-two trajectory upper bound for the suffix after $h$. [No-identity compression](ordered-dense-rank.md)

## Opposite shifts realize the sparse promise

Let $+$ be $1233$ and $-$ be $0012$. In each row of a block, emit $+$ once, then emit $-$ at the marked column, if one exists. All other slots are identity. Start the signed sum $S$ at zero. The forward half stays in $[0,2]$ and finishes with $S=1$ if the block contains an empty row and $S=0$ otherwise. This uses at most one empty row in the block. In the reverse half replay the forward half in reverse order with signs exchanged. The signed sum retraces its earlier values and returns to zero. Concatenate these paired halves for all data blocks, then append two $+$ letters. The whole signed sum stays in $[0,2]$ and ends at $2$.

The actual start at $0$ follows $S$ exactly, without saturation, and ends at $2$. At each midpoint query state $1$. For a positive block this state lies on the start trajectory. For a negative block its signed level is zero, and the trajectory of the queried state through the remaining word is exactly $1+S$, in $[1,3]$, ending at $3$. These two paths force the desired label in every cut. The construction uses the same graph for all blocks. The other exceptional pair has a sparse construction under the weaker promise of at most one mark in each row, also giving all the probes when the blocks are concatenated. [Top-absorbing construction](ordered-two-generator-barrier.md)

For binary addressing take $M=2^p$ and $B=2^q$, and pad each row to $2B$ edges. Its first phase emits $+$ at slot zero and uses identities elsewhere. Its second phase tests each column and emits $-$ at a mark. The forward and reverse halves each have length $H=2^{p+q+1}$. Decode the reverse half by complementing its lower $p+q+1$ index bits and swapping the signs. For $K=2^n$ blocks the horizon is $2KH+2$, and the midpoint of block $x$ is $(2\operatorname{val}(x)+1)H$. Each guard reads at most one challenge bit. The description and each address are polynomial in the field lengths. All results in this note are mathematical arguments. The separate finite Lean files certify the cited cut and compression identities.
