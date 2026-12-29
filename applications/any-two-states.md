# When any two states define a qubit

*The proof for the page [What does q count, and when is it 2?](urgleichung.md)*

In 2017 [Appleby, Fuchs, Stacey and Zhu](https://doi.org/10.1140/epjd/e2017-80024-y) considered a qplex with *d* mutually maximally distant pure states. They asked what follows if any *d* − 1 of them define a smaller qplex, and so on down to two, which define a Bloch ball. They saw no way to meet this condition other than quantum theory (Section VII).

- If the condition is asked of every set of *d* such states, there is none, and the balls are all that is needed ([Theorem 1](#any-two-states)).
- If it is asked of a single set, there are others ([Remark 1](#remarks)).
- What the balls give is that every state is a mixture of *d* mutually maximally distant states. A qplex with this property is always quantum state space ([Theorem 2](#mixtures)).

Sections, lemmas and pages of their paper are those of the [arXiv version](https://arxiv.org/abs/1612.03234).

## The setting

A *qplex* is a set *Q* of probability vectors with *d*² components that lies in a certain ball, the out-ball, and is equal to its polar (Definition 1). On the space *V* of all real vectors with *d*² components we use the inner product

> ⟨*p*, *s*⟩ = *d*(*d* + 1) Σ *p*<sub>*i*</sub> *s*<sub>*i*</sub> − (Σ *p*<sub>*i*</sub>) (Σ *s*<sub>*i*</sub>).

It is positive definite, because (Σ *p*<sub>*i*</sub>)² ≤ *d*² Σ *p*<sub>*i*</sub>². For two quantum states *ρ* and *σ* it is tr *ρσ*. The length of *p* is ‖*p*‖, with ‖*p*‖² = ⟨*p*, *p*⟩. Let **1** be the vector with all components 1/*d*. Then ⟨**1**, *p*⟩ = Σ *p*<sub>*i*</sub> and ‖**1**‖² = *d*.

In these terms the out-ball consists of the *p* with Σ *p*<sub>*i*</sub> = 1 and ‖*p*‖ ≤ 1, and *Q* is the set of all *p* with Σ *p*<sub>*i*</sub> = 1 and ⟨*p*, *s*⟩ ≥ 0 for all *s* in *Q*. It contains a ball around the point with all components 1/*d*² (Lemma 6).

Two states are *maximally distant* if ⟨*p*, *s*⟩ = 0. The members of a set of mutually maximally distant states have length 1 by definition (page 10). For *d* of them, *x*<sub>1</sub>, …, *x*<sub>*d*</sub>, this follows:

> 0 ≤ ‖**1** − Σ *x*<sub>*i*</sub>‖² = *d* − 2*d* + Σ ‖*x*<sub>*i*</sub>‖² ≤ 0, so ‖*x*<sub>*i*</sub>‖ = 1 and Σ *x*<sub>*i*</sub> = **1**.

Both proofs end with a theorem on cones, Corollary 11 of [Paper 0](../README.md#six-papers). It does not assume a Hilbert space. The proof checker Lean has checked it, as the result `cones` in the folder [`lean`](../lean/Geometry/README.md).

> **Theorem A.** Let *V* be a Euclidean space of finite dimension, let *V*<sub>+</sub> be a closed convex cone in *V* with ⟨*v*, *w*⟩ ≥ 0 for all *v* and *w* in *V*<sub>+</sub>, and let **1** be a vector in *V*. Suppose that every *v* in *V* has the form *v* = Σ *λ*<sub>*i*</sub> *x*<sub>*i*</sub> with orthonormal vectors *x*<sub>1</sub>, …, *x*<sub>*d*</sub> in *V*<sub>+</sub> whose sum is **1**. Then *V* is a Euclidean Jordan algebra with the unit **1**, and *V*<sub>+</sub> is the cone of its squares.

## Any two states

Neither the probability vectors nor the polar is needed here.

> **Theorem 1.** Let *V* be a Euclidean space of dimension at most *d*², *d* ≥ 3, let **1** be a vector in *V* with ‖**1**‖² = *d*, and let *K* be a compact convex set in *V* with ⟨**1**, *y*⟩ = 1 and ⟨*y*, *z*⟩ ≥ 0 for all *y* and *z* in *K*. Suppose that *K* contains *d* orthonormal vectors, and that for all such *x*<sub>1</sub>, …, *x*<sub>*d*</sub> and *i* ≠ *j* it contains a ball of dimension three with the antipodes *x*<sub>*i*</sub> and *x*<sub>*j*</sub>. Then *K* is isometric to the set of density matrices of the complex space of *d* dimensions.

The proof has three steps.

**The balls fill the space.** Let *x*<sub>1</sub>, …, *x*<sub>*d*</sub> in *K* be orthonormal. As above, their sum is **1**. Let *B* be the ball for *x*<sub>*i*</sub> and *x*<sub>*j*</sub>, and *c* = (*x*<sub>*i*</sub> + *x*<sub>*j*</sub>)/2 its center. Its radius is 1/√2. Let *U*<sub>*ij*</sub> be the plane of those of its directions that are orthogonal to *x*<sub>*i*</sub> − *x*<sub>*j*</sub>. For *k* ≠ *i*, *j* the function ⟨*x*<sub>*k*</sub>, ·⟩ is ≥ 0 on *B* and 0 at the center, so it is 0 on all of *B*. And ⟨**1**, ·⟩ is 1 on *B*. So the plane *U*<sub>*ij*</sub> is orthogonal to all of the *x*<sub>*k*</sub>.

For *a* in *V* let *a*<sub>*i*</sub> = ⟨*a*, *x*<sub>*i*</sub>⟩, and let *a*<sub>*ij*</sub> be the projection of *a* on *U*<sub>*ij*</sub>. For *y* in *K* the least value of ⟨*y*, ·⟩ on *B* is

> (*y*<sub>*i*</sub> + *y*<sub>*j*</sub>)/2 − √( (*y*<sub>*i*</sub> − *y*<sub>*j*</sub>)²/4 + ‖*y*<sub>*ij*</sub>‖²/2 ) ≥ 0,<br>
> so ‖*y*<sub>*ij*</sub>‖² ≤ 2 *y*<sub>*i*</sub> *y*<sub>*j*</sub>.

If *y* is in the ball of another pair, then *y*<sub>*i*</sub> = 0 or *y*<sub>*j*</sub> = 0, and so *y*<sub>*ij*</sub> = 0. Hence the planes are orthogonal to one another. The *d* lines through the *x*<sub>*i*</sub> and the *d*(*d* − 1)/2 planes together have the dimension *d* + *d*(*d* − 1) = *d*², and they fill *V*.

**Every vector is a combination of *d* orthonormal states.** Let *a* be in *V*. Choose the *x*<sub>*i*</sub> so that Σ ⟨*a*, *x*<sub>*i*</sub>⟩² is as great as possible. Suppose that some *a*<sub>*ij*</sub> is not 0. Let *h* = (*a*<sub>*i*</sub> − *a*<sub>*j*</sub>)(*x*<sub>*i*</sub> − *x*<sub>*j*</sub>)/2 + *a*<sub>*ij*</sub> be the projection of *a* on the directions of *B*. The two points *c* ± *h*/(√2 ‖*h*‖) of *B* are orthonormal, and orthogonal to the other *x*<sub>*k*</sub>. If we take them for *x*<sub>*i*</sub> and *x*<sub>*j*</sub>, the sum grows by

> (*a*<sub>*i*</sub> + *a*<sub>*j*</sub>)²/2 + ‖*h*‖² − *a*<sub>*i*</sub>² − *a*<sub>*j*</sub>² = ‖*a*<sub>*ij*</sub>‖².

This contradicts the choice. So *a* = Σ *a*<sub>*i*</sub> *x*<sub>*i*</sub>.

**Quantum theory.** By Theorem A, *V* is a Euclidean Jordan algebra of rank *d*, and the cone over *K* is that of its squares. It is simple, because *x*<sub>*i*</sub> and *x*<sub>*j*</sub> belong to the same summand as the points on the surface of their ball. As the dimension is *d*², it is the algebra of the complex Hermitian matrices with *d* rows ([Faraut and Korányi 1994](https://doi.org/10.1093/oso/9780198534778.001.0001), Chapter V). ∎

## Mixtures

In a qplex the balls can be replaced by what they give.

> **Theorem 2.** A qplex is quantum state space if and only if each of its states is a mixture of *d* mutually maximally distant states.

Quantum states have this property by the spectral theorem. For the converse let *V*<sub>+</sub> be the cone over *Q*. For *v* in *V* and a large number *c* the vector *v* + *c***1** is in *V*<sub>+</sub>, because the ball around the point with all components 1/*d*² makes **1** an interior point of *V*<sub>+</sub>. So it is a combination of *d* mutually maximally distant states *x*<sub>*i*</sub>. As their sum is **1**, the same holds for *v*. By Theorem A, *V* is a Euclidean Jordan algebra of rank *d*.

The qplex contains the *d*² states *e*<sub>*k*</sub> whose component number *k* is 1/*d* and whose other components are 1/(*d*(*d* + 1)). This is so because it lies in the simplex of the probability vectors, and so it contains the polar of the simplex (Lemma 4). The *e*<sub>*k*</sub> span *V*. They have length 1, so they are pure, and ⟨*e*<sub>*k*</sub>, *e*<sub>*l*</sub>⟩ = 1/(*d* + 1) for *k* ≠ *l*. In a direct sum of algebras every pure state belongs to one summand, and pure states of different summands are orthogonal. Hence *V* is simple, and as above it is the algebra of the complex Hermitian matrices with *d* rows. The *e*<sub>*k*</sub> become the projections Π<sub>*k*</sub> of a SIC. Since ⟨*p*, *e*<sub>*k*</sub>⟩ = *d* *p*<sub>*k*</sub>, a state *ρ* has the components *p*<sub>*k*</sub> = tr(*ρ* Π<sub>*k*</sub>)/*d*. ∎

## Remarks

1. **One set of *d* states is not enough.** Take *d* = 3. Let *b*<sub>1</sub>, *b*<sub>2</sub>, *b*<sub>3</sub> be the projections on the coordinate axes, and *t* the projection on (1, 1, 1). Put *g* = (11/20)(1 − *t*) − (1/10) *t*. Then tr *g* = 1, tr *g*² = 123/200 and tr *gt* = −1/10, but tr *gy* ≥ 7/60 for the states *y* of the three qubits that belong to two of the axes. Let *K*<sub>1</sub> be the set of the density matrices *y* with tr *gy* ≥ 0. It contains the Bloch balls of these qubits, and in them the nine states of the SIC of the vectors (0, 1, −*ζ*), (−*ζ*, 0, 1) and (1, −*ζ*, 0) with *ζ*³ = 1. A maximal set that contains *K*<sub>1</sub> and *g*, and in which 0 ≤ ⟨*x*, *y*⟩ ≤ 1 for all *x* and *y*, is a qplex (Section III). In this qplex any two of *b*<sub>1</sub>, *b*<sub>2</sub>, *b*<sub>3</sub> define a Bloch ball. But it is not quantum state space. Otherwise its states that are maximally distant from the projection on (1, −1, 0) would form a ball. They include the states of the qubit of (1, 1, 0) and (0, 0, 1) except for a cap around *t*, so they would include *t*. But tr *gt* is negative.
2. **The dimension *d*² is needed.** Let *K* be the set of all pairs (*ρ*, *s*) of a density matrix *ρ* with *d* rows and a real number *s* with *s*² ≤ *d* (det *ρ*)<sup>2/*d*</sup>, with the inner product tr *ρρ*′ + *ss*′. It satisfies all other assumptions of Theorem 1, and it spans a space of dimension *d*² + 1. See Section 10 of [Paper 0](../README.md#six-papers).
3. **Other numbers *q*.** In [the family of rules](urgleichung.md#the-rule) with the number *q* the balls have dimension *q* + 1, and *V* has dimension *d* + *qd*(*d* − 1)/2. For *q* ≥ 1 the same proof gives the Hermitian matrices over the real numbers, the complex numbers and the quaternions for *q* = 1, 2 and 4, and for *d* = 3 also those over the octonions for *q* = 8. There are no others.
4. **Theorem 2 and an earlier guess.** [Appleby, Ericsson and Fuchs 2011](https://doi.org/10.1007/s10701-010-9458-7) noted that quantum states have the property of Theorem 2, so that each of them is a mixture of no more than *d* pure states. They wished to know whether such a bound can be proved for the sets that they studied ([arXiv version](https://arxiv.org/abs/0910.2750), pages 15 and 16). These are the qplexes in which every state of length 1 belongs to a set of *d* mutually maximally distant states. They guessed that this condition might be crucial for getting quantum state space back, and they knew no other example (pages 7, 8 and 15). There are others if *d* ≥ 3 and there is a SIC in dimension *d*. Let *G* be a finite union of sets of *d* mutually maximally distant pure quantum states that contains the *e*<sub>*k*</sub>. By Theorem 17 of the paper of 2017 there is a qplex whose states of length 1 are the members of *G*. Each of them belongs to such a set, but there are only finitely many. So the qplex is not quantum state space, and by Theorem 2 not all of its states are mixtures of *d* mutually maximally distant states. The three authors also hoped that quantum state space can be characterized by a small extension of their conditions (page 16). Theorem 2 is such a characterization.
5. **Balls in earlier work.** In a theorem of [Alfsen and Shultz 1978](https://doi.org/10.1007/BF02392307) any two pure states lie on the surface of a ball that is a face, and there are further assumptions. Here the balls are only asked for pairs that are maximally distant, and that they are faces comes out.
6. **The property of Theorem 2 as a condition.** [Stacey 2019](https://arxiv.org/abs/1907.02432) proposes it for all rules of the family (arXiv version, page 15). From there the essay gets to the algebras by a further assumption: what can be done to the simplex of *d* mutually maximally distant states can be done to the whole. For a qplex the property alone is enough.

[What does q count, and when is it 2?](urgleichung.md) · [Back to the main page](../README.md)
