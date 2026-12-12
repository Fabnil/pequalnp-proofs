# Exact auxiliary-free CNF budgets on promised data

For Boolean addresses \(a\in\{0,1\}^r\), let \(R_i\) be the addresses
where independent datum \(x_i\) is required to be true. Thus the target
relation is \(F(a,x)=\bigwedge_{i:a\in R_i}x_i\).
An auxiliary-free clause consists of an address disjunction and any
signed data disjunction. The addresses falsifying the address part
form a subcube, possibly the whole address space. The required CNF
need only agree with \(F\) when \(x\) belongs to a promise set
\(\Omega\subseteq\{0,1\}^d\).

For \(d\ge2\), the following are equivalent:

1. For every requirement family and every clause budget, the promised
   CNF exists exactly when the sum of the minimum subcube cover sizes
   of the \(R_i\) fits that budget.
2. \(\Omega\) contains \(1^d\) and all \(d\) assignments \(1^d-e_i\).

With one datum the single-zero assignment suffices and is necessary.
With no data the empty CNF suffices for every promise. All three cases
are proved in [PromisedCNFBudget.lean](PromisedCNFBudget.lean).

## Why the tests suffice

Fix a required pair \((a,i)\) and set the data to \(1^d-e_i\).
Some clause must be false. Its address part is false at \(a\), its
positive data literals lie in \(\{x_i\}\) and it does not contain
\(\neg x_i\). Testing \(1^d\) at the same address forces that clause
to have a positive literal, so its positive part is exactly \(x_i\).
On any address in the clause's subcube, it is still false on
\(1^d-e_i\). Every such address therefore belongs to \(R_i\).
Each recovered guard is charged to exactly one datum. Conversely,
each subcube in a cover of \(R_i\) gives one clause with that guard
and the single data literal \(x_i\).

For \(d=1\), test data value zero. Clauses containing a negative
literal become true. Each remaining matching clause is false and
can be charged to the only datum even if it has no positive literal.
This replaces the use of the all-true test.

This argument also works for a prescribed address guard family
instead of subcubes, since it only uses the matching addresses of
one guard and charges that guard to one cover. For subcubes it also
extends to address-dependent promises \(\Omega_a\) if the corresponding
tests exist at every address. Necessity then follows by using
requirements only at an address with a missing test, since the
singleton address is an allowed guard. The Lean file uses a common
promise set and partial-assignment guards.

## Why each test is needed

Require all data at all addresses. The sum of cover sizes is \(d\)
because every requirement set is the whole address space. If the
single-zero test for datum \(i\) is missing, the \(d-1\) clauses
requiring all other data suffice. The sole data assignment on which
the omitted clause changes the relation is that missing test.
If the all-true test is missing and \(d\ge2\), the target relation is
always false on the promise. One empty clause decides it.

The subcube cover and no-auxiliary requirements both matter. As an
example, make every \(R_i\) the odd-parity addresses for \(r\ge1\).
Every subcube contained in \(R_i\) fixes every address bit, because
one free bit toggles parity. The exact cost is \(d2^{r-1}\), even
when the promised data has only the listed test profiles. Existential
auxiliary parity-prefix bits instead give a CNF with \(4r+d+1\)
clauses. Use a zero initial prefix, four clauses to encode each XOR
update, and one guarded data clause per output. This example and the
extensions to arbitrary guards or address-dependent promises are
textual. The checked result concerns auxiliary-free CNFs.

[Desk question on exact cover costs](https://opengoat.com/c/pnp/t/291ec361d1212439306824347163d92c1a7b1588a5696fa9ceb35fbc39398080.json)
