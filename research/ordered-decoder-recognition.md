# Recognizing the order promise for quadratic and cubic decoders

The input is a binary horizon and explicit polynomials over \(\mathbb F_2\) for the coordinates of \(F(t,x)\), with \(t\) a binary layer address and \(x\) a \(d\)-bit numerical state. The decision problem asks whether \(F(t,\cdot)\) is nondecreasing on the full state chain at every legal layer. Joint degree two has a deterministic polynomial-time recognition algorithm, even when \(d\) is part of the input. At joint degree three the recognition problem is coNP-complete. Hardness holds even if every letter depends on one state bit and has at most two output states.

## Quadratic recognition and a witness of failure

It suffices to detect a decreasing adjacent pair \(x,x+1\) at some layer \(t\). Choose the carry coordinate of the increment. The lower state bits are all ones before the increment, the carry bit is zero, and every higher bit is free. On this affine slice, the second state is \(x+b\) over \(\mathbb F_2\), for a fixed mask \(b\) supported on the carry and all lower bits.

For each output coordinate \(j\), the difference
\[
\Delta_b F_j(t,x)=F_j(t,x+b)+F_j(t,x)
\]
is affine in the remaining state and time bits. Every quadratic term in the two copies cancels its quadratic part under a fixed translation. Choose the most significant differing output coordinate \(i\). The desired decreasing comparison is exactly
\[
\Delta_b F_j(t,x)=0\text{ for }j>i,\qquad
\Delta_b F_i(t,x)=1,\qquad F_i(t,x)=1.
\]
Split the legal binary time interval into aligned dyadic cubes. Every case gives affine equations and a single quadratic equality. Solve the affine equations and substitute an affine parametrization into \(F_i\). The reduced quadratic takes value one if and only if its multilinear polynomial is nonzero. Evaluate the origin, unit vectors and two-coordinate vectors to obtain a witness if it exists. There are only polynomially many choices of carry, output coordinate and time cube.

This makes order independently checkable before using the [quadratic trajectory algorithm](fixed-width-quadratic-trajectories.md). The failure witness includes the time, the adjacent raw states, and their outputs.

## Cubic coNP-completeness

Take a system of quadratic equations \(q_1(t)=\cdots=q_m(t)=0\) over \(\mathbb F_2\). Feasibility is NP-complete. For a Boolean circuit with AND and NOT, introduce a bit for each gate output. Equations \(g=ab\) for AND and \(g=1+a\) for NOT enforce correct evaluation, and the output is set to one. Use a full time cube for all assignments to the system variables.

Use \(d=m+1\) raw state bits. Let \(b\) be the highest state bit, and set
\[
F(t,x)=(bq_1(t),\ldots,bq_m(t),1+b)
\]
in numerical order from most to least significant output. This has joint degree at most three. The lower half of the chain maps constantly to state one. The upper half maps constantly to the even integer whose upper bits are \(q_1(t),\ldots,q_m(t)\). The map decreases across the middle adjacent pair exactly when all the equations vanish at \(t\). The construction is polynomial. A violating adjacent pair and time are a polynomial-size witness, which establishes membership in coNP.

The proof concerns recognition of the order promise. The project also has a separate degree-three construction that forces SAT queries using decoders already known to satisfy order. [Ordered cubic SAT cuts](cubic-ordered-sat.md)
