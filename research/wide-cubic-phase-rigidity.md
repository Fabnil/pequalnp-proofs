# Rigidity of the two upper phases at joint degree three

Let \(K\) have odd characteristic. Consider a jointly cubic Boolean decoder on a numerical binary chain with phase bit \(\phi\) and any number of other raw clock bits \(t\). Every letter is nondecreasing on the full chain. Write the raw state bits in decreasing significance as \(x_0=H,x_1=J,x_2,\ldots\). The upper register consists of bits \(0,\ldots,d-1\), where \(d\ge3\). At least one raw bit follows it, the incoming bit \(B=x_d\). Suppose that at one assignment of \(t\), the \(\phi=0,1\) letters have the upper rows of the [ordinary wide compiler](wide-cubic-ordered-compiler.md).

| Upper row | \(L\) | \(R\) |
| --- | --- | --- |
| \(0\) | \(H\lor J\) | \(HJ\) |
| \(1\) | \(H\lor x_2\) | \(H(1-J)\) |
| \(i\), \(2\le i<d\) | \(H\lor x_{i+1}\) | \((1-H)x_{i-1}+Hx_i\) |

Then for every assignment of \(t\), the pair of upper maps is exactly either the displayed pair or the following pair.

| Upper row | \(L_*\) | \(R_*\) |
| --- | --- | --- |
| \(0\) | \(H\lor J\) | \(HJ\) |
| \(1\) | \(H\lor(1-J)\) | \(Hx_2\) |
| \(i\), \(2\le i<d\) | \((1-H)x_i+Hx_{i-1}\) | \(Hx_{i+1}\) |

The second pair is \((IRI,ILI)\), with \(I\) the full raw state complement and the formulas projected to the upper register. The choice of pair on the raw \(t\) cube is constant or is a raw clock bit or its complement. The result permits arbitrary changes of lower rows and arbitrary additional clock bits.

## Constraints on a pair of phase rows

After multilinearization, the coefficient of every pure-state cubic monomial is independent of the clock. Its value is zero at the known ordinary pair. Thus each upper bit at each raw address has spatial degree at most two. A quadratic homogeneous coefficient can depend affinely on \((\phi,t)\), so its right-minus-left difference is independent of \(t\). For rows \(0,1,i\ge2\), respectively, the required right-minus-left homogeneous differences are
\[
2HJ,\qquad Hx_2-HJ,\qquad Hx_i+Hx_{i+1}-Hx_{i-1}.
\]
These relations hold after any restriction of unused state coordinates to Boolean constants because the restricted rows are spatially quadratic.

In characteristic at least five, a Boolean quadratic over \(K\) is an integer Boolean quadratic. Each third mixed difference on three Boolean coordinates is an integer in \([-4,4]\) that vanishes modulo the characteristic, so it is zero over the integers. All third mixed differences vanishing at every fixing of the other coordinates implies integer multilinear degree at most two. A difference between the quadratic coefficients of two Boolean rows lies in \([-4,4]\). The required differences above have coefficients in \([-2,2]\), so modulo \(p\ge7\) the comparison is equivalent to exact integer equality. In characteristic five the pair comparison allows congruences. In characteristic three both the row and pair tests use arithmetic in the prime subfield. The Boolean row values determine all its coefficients by inversion on subcubes, so passing to a finite extension adds no rows.

## The four-bit tables

The following tables use truth masks. The bit of weight \(2^a\) is the row value at input ordinal \(a\) on the four-bit chain.

Fix every state bit except \(H,J,x_2,x_3\). The first three phase row pairs must have the homogeneous differences above. Both sequences of output prefixes must be nondecreasing on all sixteen inputs. The only three-row prefixes are as follows.

| Mode | Left masks in order | Right masks in order |
| --- | --- | --- |
| Ordinary | \(\mathtt{fff0,ffcc,ffaa}\) | \(\mathtt{f000,0f00,ccf0}\) |
| Reflected | \(\mathtt{fff0,ff0f,f0cc}\) | \(\mathtt{f000,cc00,aa00}\) |

In particular the coefficient of \(HJ\) in left row one is zero or one, respectively. This coefficient cannot change when setting the other state bits since the row is quadratic. The same choice of leading mode therefore applies to every frozen setting, proving the first three rows on the full cube.

For the induction suppose the preceding upper rows agree with the chosen mode and consider row \(i\ge3\). Set \(s=x_{i-1},u=x_i,v=x_{i+1}\) and fix all other bits. Both modes require the new left bit to be nondecreasing on \(H=1\) and the new right bit to be nondecreasing on \(H=0\), because the preceding rows in those halves are respectively constant in ordinary mode on the left and reflected mode on the right. The other two comparisons arise from their known prefix ties.

| Mode | Left ties on \(H=0\) | Right ties on \(H=1\) |
| --- | --- | --- |
| Ordinary | Vary \(v\) for fixed \((s,u)\) | Vary \((u,v)\) for fixed \(s\) |
| Reflected | Vary \((u,v)\) for fixed \(s\) | Vary \(v\) for fixed \((s,u)\) |

In reflected mode on \(H=1\) the fixed earlier left prefix ends with \(x_{i-2}\), so it is constant over the free subcube. In ordinary mode on \(H=0\) the fixed earlier right prefix also ends with \(x_{i-2}\), giving the same constancy on that subcube. The candidate masks with required homogeneous difference \(H(u+v-s)\) are as follows. The seam surviving each list is proved below.

| Mode | Candidate pairs of masks \((L,R)\) | Survives the seam |
| --- | --- | --- |
| Ordinary | \((\mathtt{00aa,ccf0}),(\mathtt{ffaa,ccf0}),(\mathtt{f0aa,cc00}),(\mathtt{f0aa,ccff})\) | \((\mathtt{ffaa,ccf0})\) |
| Reflected | \((\mathtt{00cc,aaf0}),(\mathtt{ffcc,aaf0}),(\mathtt{f0cc,aa00}),(\mathtt{f0cc,aaff})\) | \((\mathtt{f0cc,aa00})\) |

The tables are identical in characteristic three, characteristic five, and for exact integer coefficient differences. To verify them, enumerate the \(2^{11}\) assignments of Boolean row values at inputs of Hamming weight at most two. The value at zero gives the constant, the four values at weight one give the linear coefficients, and the six values at weight two determine the quadratic coefficients. Keep the row if all sixteen computed values are Boolean. This enumerates exactly 334 rows in characteristic three and 222 in the other two checks. Match pairs with the listed coefficient differences, with zero difference on every other quadratic monomial, then apply the order tests. The [four-bit checker](local_rigidity.py) verifies the tables, including the seam and coefficient comparisons. [Replay output](local-rigidity-replay.log)

[Lean](WideCubicPhaseRows.lean) proves that the local degree, difference and order tests imply the listed prefix and interior alternatives. The bit-vector certificates use the native checker axioms recorded in the [audit](wide-cubic-phase-rows-audit.log). The finite-field reduction, the seam argument, the induction through the full upper word, the clock selector, and the trajectory calculations are proved in this note.

In ordinary mode first fix all bits above \(s\), apart from \(H\), at one. The left row at \((H,s,u,v)=(0,1,1,1)\) must be no larger than the row at \((1,0,0,0)\). All preceding left outputs are ones at both inputs, so this excludes all but \(\mathtt{ffaa,ccf0}\). In reflected mode instead fix those higher bits at zero. The corresponding right outputs above row \(i\) are zeros at both inputs, and the same comparison excludes all but \(\mathtt{f0cc,aa00}\).

The homogeneous coefficients in the four free variables cannot change under any other fixing of bits. In ordinary mode the first listed candidate shares the full pair of homogeneous coefficients of the survivor, and the other two do not. Consequently on the entire cube the left row on \(H=0\) is \(v\), and the right row is the ordinary formula. The left row on \(H=1\) must be one. Its value at the least high-half raw input is at least the value at the greatest low-half raw input, because both earlier left prefixes consist of ones. That value is \(v=1\). The earlier left prefix is constant over the entire high half, so monotonicity propagates this one. In reflected mode only the last listed candidate shares both sets of quadratic coefficients of the survivor. Consequently the left row is the reflected formula throughout and the right row on \(H=1\) is \(v\). The right row on \(H=0\) must be zero. The least high-half raw input has \(v=0\) and the whole preceding right prefix zero, tying the greatest low-half input. The preceding right prefix is zero throughout the lower half, so monotonicity propagates the zero. This proves the induction through row \(d-1\), including its use of the incoming bit \(x_d\).

Finally, the coefficient of \(HJ\) in left row one is affine in \(t\), and takes precisely the choice of mode as a value in \(\{0,1\}\). Such an affine function depends on at most one variable. If two coefficients were nonzero, restricting to those variables shows both coefficients must equal \(1\) when the constant is \(0\), or both equal \(-1\) when it is \(1\). The double-one input then leaves \(\{0,1\}\) in odd characteristic. A Boolean affine function with at most one nonzero coefficient has the stated form.

## Consequence for a prefix followed by the original wide packets

Put \(Q=2M\) and \(2^P=4M=2Q\) with \(M\ge4\), so the upper register has \(d=P+1\) bits and spans \([0,4Q)\). The ordinary upper left transition is \(V\mapsto\min(2V+B,4Q-1)\). The ordinary upper right transition subtracts \(Q\) if \(V\ge2Q\) and otherwise halves with floor. Its \(P\)-fold iterate maps \(4Q-1\) and \(4Q-4\) to \(3\). The first two slots subtract \(Q\) and the others divide by \(M\) with floor. The reflected right sweep \((IRI)^P\) from upper zero therefore reaches \(4Q-4\). A full ordinary right sweep from \(V<2Q\) returns zero.

The reflected upper left transition returns zero when \(V<2Q\). Otherwise it maps \(V\) to \(2(V-2Q)+B\). If \(V\le4Q-4\), a full reflected left sweep returns zero regardless of the raw carries. In fact the deficit \(D=4Q-1-V\) is at least three at entry. While the right-hand formula applies, the deficit becomes \(2D+1-B\ge2D\). If the constant branch has not yet applied after \(P-1\) slots, the deficit is at least \(3\cdot2^{P-1}=3Q\), so the last slot necessarily uses the constant branch. From upper maximum a full reflected left sweep has deficit at most \(2^P-1=2Q-1\), since the same recurrence bounds it by \(2D+1\) and keeps \(V\ge2Q\) throughout. A following reflected right sweep returns upper maximum, since it applies the ordinary right sweep to a deficit below \(2Q\).

If the mode selector is above the raw phase bit, each maximal constant-mode period consists of full packets. Track the least raw start, initially zero. The following arguments allow arbitrary values of the incoming bit \(B\) in every slot.

* For ordinary ordering \(L^P R^P\), a reflected packet is \((IRI)^P(ILI)^P\), so it keeps upper zero at packet boundaries. An ordinary left sweep from upper zero has output at most \(2^P-1<2Q\). An ordinary packet therefore keeps upper zero at packet boundaries as well.
* For ordinary ordering \(R^P L^P\), a reflected packet is \((ILI)^P(IRI)^P\). Its boundary output is \(4Q-4\) from any \(V<2Q\) or from \(V=4Q-4\), and is \(4Q-1\) from \(V=4Q-1\). At the start of any ordinary packet after a reflected one, the next ordinary right sweep consequently ends at \(V=3\). Its full ordinary left sweep then saturates the upper register, since \(2^P\cdot3>4Q\). Ordinary packets preserve this upper maximum at their boundaries. If the word begins with ordinary packets, their first right sweep from upper zero ends at zero, the following left sweep ends below \(2Q\), and this case repeats until the first reflected packet.

In either ordering the least raw start has upper word zero or three at every ordinary right exit. In particular it cannot be in the existing live band \(X=2m+u\), whose upper word is one. Full synchronization with that live code would have to include the least raw trajectory. The proof uses the upper recurrence directly and assumes no rules for lower work and scratch rows.

The same exclusion of \(V=1\) at complete right-block exits holds if the selector is below the phase bit and \(P\ge8\). Within a raw right block the upper letters are \(R\) and \(ILI\), in alternating runs of a common power-of-two length \(b\) dividing \(P/2\). Both weakly decrease \(V\). Any two consecutive ordinary rights give \(V<2Q\), and a subsequent reflected left then gives zero. If \(b\ge2\), this handles every arrangement except a single run \( (ILI)^{P/2}R^{P/2}\). If \(b=1\), the first ordinary right gives at most \(3Q-1\), the next reflected left gives at most \(2Q-1\), and a subsequent reflected left gives zero. A block of \(P\ge8\) contains these letters in order for either starting choice.

In the exceptional arrangement, each preceding left block is \((IRI)^{P/2}L^{P/2}\). Two applications of \(IRI\) take every upper input to at least \(2Q\), so the ordinary left part saturates \(V\) to \(4Q-1\) regardless of the raw start. Write \(b=P/2\). The reflected-left part of the next right block keeps the deficit below \(2^b\). Since \(Q=2^{P-1}\), the ordinary right part then subtracts \(Q\) twice and halves in the remaining \(b-2\) slots. Its output is at least \((2^P-2^b)/2^{b-2}=2^{b+2}-4>1\). If the first block is itself a right block, upper zero stays zero in it, so the least start still cannot exit that block at \(1\).

Thus moving the single preparation bit to a lower address position also fails to hit the original live band at the full right exits. The theorem concerns extensions retaining the ordinary upper row pair at one setting. It leaves open other checkpoint placements and changes to the ordinary geometry.
