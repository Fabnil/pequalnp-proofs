# Ordered one-pass automata require exponential width to reject equal neighbors

Let the alphabet have \(k\ge3\) symbols. At each position an automaton has a finite linearly ordered state set. The transition for each input symbol is nondecreasing from that position's state set to the next. The order and the transition may change with the position. There is one start and an arbitrary accepting set at the final layer. The width is the largest state-set size.

- To decide whether a length-\(N\) stream has no equal consecutive symbols, for \(N\ge2\), the width is at least
  \[
    k\left(2-\frac{2}{k}\right)^{N-2}.
  \]
- To decide whether each of \(p\) disjoint consecutive pairs contains two different symbols, the width is at least
  \[
    \left(2-\frac{2}{k}\right)^p .
  \]

Both results are exact-acceptance lower bounds for arbitrary streams. In particular they rule out a finite ordered automaton recognizing either condition for every length (for the second condition, every even length), even if its states split the minimal DFA's rejecting class into many separate states. There is no algebraic-degree restriction in the lower bound.

## Live components and their colors

Call a reachable state live if some completion of the required remaining length accepts it, and dead otherwise. A dead reachable state remains dead under any next symbol. Consider the maximal live components in the ordered list of reachable states, with successive components separated by at least one reachable dead state. Here a component can consist of many states and can contain many different last-symbol colors.

For the consecutive test, at every nonterminal layer after at least one symbol, live histories ending in different colors must reach different states. To distinguish two such histories, append a symbol equal to one last color and different from the other, followed by a valid alternating completion of the requisite length. At the midpoint of a disjoint pair, live histories with different first symbols in the current pair are distinguished by the analogous choice of second symbol. We use the terms color and palette at these layers. The palette of a live component is the set of its colors. Define the mass of a colored layer as the sum of its palette sizes. It is at most the number of states in the layer.

## Growth under an inequality check

Suppose the current layer is colored, and reading color \(b\) rejects precisely the live states of old color \(b\). For this \(b\), live outputs coming from two distinct input components are separated by the image of a dead state between the two components. The transition's nondecreasing property preserves the order of these three images. The dead image differs from both live images, so they are in distinct output components.

Take one input component with \(s\) colors. It contributes at least one output component for each symbol \(b\) for which it contains some color other than \(b\). There are \(k-1\) such symbols when \(s=1\) and \(k\) when \(s\ge2\). For \(s\ge3\), choose \(s\) live states in this component with distinct colors, and list them in increasing order. For each color \(b\) at an internal position, reading \(b\) sends the three states consisting of that position and the first and last positions to live, dead, live. That symbol gets at least one additional output component, and there are \(s-2\) distinct internal colors. The total number of contributions of this input component, summed over all symbols, is at least \(s+k-2\), including \(s=1\).

If the current layer has mass \(M\) and \(C\) live components, the sum of the output-component counts over symbols is therefore at least
\[
 M+(k-2)C \ \ge\ (2-2/k)M.
\]
There is no double counting for a fixed symbol because of the dead separators between input components. When the output layer is colored by the symbol just read, counts from different symbols are separate contributions to its mass. When the output layer has no color attribution, the sum is at most \(k\) times its uncolored component count.

## Consecutive and disjoint-pair consequences

For the consecutive test the first layer has mass \(k\). For each following step through layer \(N-1\), the inequality check gives multiplicative growth by at least \(2-2/k\) in the mass. The final layer does not need to distinguish last colors. The width lower bound follows already at layer \(N-1\).

For disjoint pairs, let \(C\) count the uncolored live components just before a pair. The first symbol of a pair takes every live state to a live state. For each symbol its images from distinct components are separated by dead images. Thus the midpoint mass is at least \(kC\). The second symbol performs the inequality check. The following uncolored layer therefore has at least \((2-2/k)C\) live components. At the initial layer there is one, giving the stated bound after all pairs.

The binary case has a different outcome. Nondecreasing maps on sixteen states can recognize alternating binary streams with a single joint-quadratic output offset. The growth factor in the argument here is exactly one for \(k=2\). [Binary processor](joint2-alternating-processor.md)

The result applies to online ordered monitors that must work on arbitrary input streams. In a reduction with a fixed polynomial decoder producing correlated colors, fewer streams may be possible and additional time information is available. The width lower bound does not quantify over such correlation-aware algorithms. In particular it does not by itself classify SAT reductions through Gray-clock inputs. Lean checks strict separation of live outputs across a dead image, the palette contribution identity, its summation and the integer form of the exponential recurrence. The component argument and its applications to finite-horizon automata are written proofs. [Lean](OrderedColorCounting.lean) · [Axiom audit](ordered-color-counting-audit.log)
