# Settled questions and hidden states

*The proof for the page [Is something hidden behind the state?](hidden-states.md)*

A question is *settled* in a state if it can have only one answer there. Suppose that there are hidden states, so that every pure state comes with a probability law on them. If settled questions leave these laws as they are, the laws of any two different pure states are disjoint, from dimension three on ([Theorem 1](#the-theorem)). If the two states are not too close to each other, it is enough to assume this for one of them ([Theorem 2](#one-state-alone)), and otherwise it is not ([Theorem 3](#models-with-overlap)). Without the assumption the laws can overlap. [Titov 2026](https://github.com/OpenRSI-Foundation/physics-commons/issues/435) has shown this in every finite dimension, for all measurements in a row, with one law for each pure state. In infinite dimension this cannot be done for all pure states ([Theorem 4](#infinite-dimension)), but in a separable space it can be done for those of a dense subspace ([Theorem 5](#infinite-dimension)). In finite dimension countably many hidden states are enough without the assumption. With it they are enough only in dimension two ([Theorem 6](#how-many-hidden-states)).

## The setting

Let *H* be a Hilbert space over the real numbers, the complex numbers or the quaternions. A pure state is a unit vector up to a phase, and *T*(*x*, *y*) is the square of the absolute value of ⟨*x*, *y*⟩. A *question* is a projection Π with the answers yes, for Π, and no, for Π′ = 1 − Π. In the state *ψ* the answer is yes with probability ‖Π*ψ*‖², and the state is then Π*ψ*, divided by its norm. As the answers can be exchanged, we say that Π is *settled* in *x* if Π*x* = *x*.

A *model* consists of a measurable space Λ, the set of the hidden states, and of a kernel *K* for every question Π: *K*(*λ*, *A*) is the probability that in the hidden state *λ* the answer is yes and the hidden state is then in *A* ⊂ Λ. One of the two answers is given, so the kernels *K* for Π and *K*′ for Π′ satisfy *K*(*λ*, Λ) + *K*′(*λ*, Λ) = 1. If a question can be put in several ways, we choose one of them. For a measure *μ* on Λ let *μK* be the measure with (*μK*)(*A*) = ∫ *μ*(d*λ*) *K*(*λ*, *A*).

A probability law *μ* on Λ is a *law of the pure state* *ψ* if

> (*μK*<sub>1</sub> ⋯ *K*<sub>*n*</sub>)(Λ) = ‖Π<sub>*n*</sub> ⋯ Π<sub>1</sub>*ψ*‖²

for all finite sequences of questions Π<sub>1</sub>, …, Π<sub>*n*</sub> and their kernels *K*<sub>1</sub>, …, *K*<sub>*n*</sub>. So it gives the right probability for every sequence of answers. Every pure state has at least one law. It may have several, depending on how it was prepared. If *μ* is a law of *ψ* and Π*ψ* ≠ 0, then *μK*, divided by ‖Π*ψ*‖², is a law of the state after the yes.

Let *D*(*μ*, *ν*) be the supremum of the differences between *μ*(*A*) and *ν*(*A*) over all *A*, and *μ* ∧ *ν* the greatest measure below *μ* and *ν*. The *overlap* of two laws is *ω*(*μ*, *ν*) = (*μ* ∧ *ν*)(Λ) = 1 − *D*(*μ*, *ν*). If it is zero, the laws are *disjoint*. The laws of two orthogonal states are, because a question tells the states apart.

If Π is settled in *x* and *μ* is a law of *x*, then *μK* is a law of *x* as well. The *disturbance* of *μ* by Π is *D*(*μK*, *μ*). If it is zero, Π leaves *no trace* on *μ*.

## The theorem

> **Theorem 1.** Let *H* have dimension three or more, and let *μ*<sub>*x*</sub> and *μ*<sub>*y*</sub> be laws of two different pure states *x* and *y* in a model.<br>
> (a) If no question settled in *x* leaves a trace on *μ*<sub>*x*</sub>, and none settled in *y* leaves a trace on *μ*<sub>*y*</sub>, the two laws are disjoint.<br>
> (b) In general there are finitely many questions, each settled in *x* or in *y*, such that *ω*(*μ*<sub>*x*</sub>, *μ*<sub>*y*</sub>) is at most the sum of the disturbances of *μ*<sub>*x*</sub> by the former and of *μ*<sub>*y*</sub> by the latter. A question that is put several times counts each time. Their number depends only on *T*(*x*, *y*). If *T*(*x*, *y*) ≤ 1/9, two questions settled in *x* are enough.

> **Corollary.** If every pure state has only one law in the model, however it was prepared, the laws of different pure states are disjoint, from dimension three on.

For if Π is settled in *x*, then *μ*<sub>*x*</sub>*K* is a law of *x*, and so it is *μ*<sub>*x*</sub>. In the usual terms: from dimension three on, a model with overlap has to be contextual for the preparation of pure states.

**What can occur in a state.** Take finitely many questions. Begin with *x* and *μ*<sub>*x*</sub>, or with *y* and *μ*<sub>*y*</sub>, put some of these questions, or none, one after another, and get a yes each time. The states that arise in this way are *reached*. Let *L*(*ψ*) be the set of the laws that arise together with the state *ψ*. All these laws are countably many, so there is a probability law *ρ* on Λ with respect to which each of them has a density. Let *A*(*ψ*) be the set of the hidden states at which some law in *L*(*ψ*) has a positive density. Every law in *L*(*ψ*) vanishes outside *A*(*ψ*). What holds almost everywhere for every law in *L*(*ψ*) holds almost everywhere on *A*(*ψ*) with respect to *ρ*. If *ψ* and *φ* are orthogonal, *A*(*ψ*) ∩ *A*(*φ*) has the measure zero: if *K* belongs to the projection on *ψ*, then *K*(*λ*, Λ) is 1 almost everywhere on *A*(*ψ*) and 0 almost everywhere on *A*(*φ*).

> **Lemma 1.** Let Π be one of the questions, settled in *x*, and *δ* the disturbance of *μ*<sub>*x*</sub> by Π. Let *ψ* be reached, Π*ψ* ≠ 0, and let *ψ*′ be the state after the yes. Then *μ*<sub>*x*</sub>(*A*(*ψ*) ∖ *A*(*ψ*′)) ≤ *δ*.

*Proof.* For *ν* in *L*(*ψ*) the measure *νK* is a multiple of a law in *L*(*ψ*′) and vanishes outside *A*(*ψ*′). So *K*(*λ*, Λ ∖ *A*(*ψ*′)) = 0 for almost all *λ* in *A*(*ψ*). The same holds for almost all *λ* in *A*(*ψ*′), because Π is settled in *ψ*′ and takes the laws in *L*(*ψ*′) to laws in *L*(*ψ*′). And *K*(*λ*, Λ) = 1 for almost all *λ* with respect to *μ*<sub>*x*</sub>, because the yes is certain in *x*. Hence *K*(*λ*, *A*(*ψ*′)) = 1 almost everywhere on *A*(*ψ*) ∪ *A*(*ψ*′) with respect to *μ*<sub>*x*</sub>, and

> *μ*<sub>*x*</sub>(*A*(*ψ*) ∪ *A*(*ψ*′)) ≤ ∫ *μ*<sub>*x*</sub>(d*λ*) *K*(*λ*, *A*(*ψ*′)) = (*μ*<sub>*x*</sub>*K*)(*A*(*ψ*′)) ≤ *μ*<sub>*x*</sub>(*A*(*ψ*′)) + *δ*. ∎

For *δ* = 0 this is a well-known fact about Markov chains: a stationary law gives no weight to transient states.

> **Lemma 2.** Let *V* be a real space of three dimensions that consists of vectors of *H* with real inner products, and let *x*, *ψ* and *ψ*<sub>0</sub> be states in *V* with 0 < *T*(*x*, *ψ*) < *T*(*x*, *ψ*<sub>0</sub>). Then finitely many questions settled in *x* lead from *ψ* to *ψ*<sub>0</sub>.

*Proof.* Up to factors the two states are *x* + *ζ* and *x* + *ζ*<sub>0</sub> with vectors *ζ* and *ζ*<sub>0</sub> in the plane of *V* that is orthogonal to *x*, and *ζ*<sub>0</sub> is the shorter one. For a unit vector *e* in this plane, the projection on the span of *x* and *e* is a question settled in *x*. It takes *x* + *ζ* to *x* + ⟨*e*, *ζ*⟩*e*. So we have to lead *ζ* to *ζ*<sub>0</sub> by projections on lines through the origin. Let *φ* be the angle between them, or any angle if *ζ*<sub>0</sub> = 0. Projections on *n* lines, each turned by *φ*/*n* against the one before, turn *ζ* into the direction of *ζ*<sub>0</sub> and multiply its length by cos<sup>*n*</sup>(*φ*/*n*). This tends to 1, so for large *n* the vector is still longer than *ζ*<sub>0</sub>. Two more projections, on the line turned by an angle *η* and back, multiply the length by cos² *η*. For a suitable *η* we are at *ζ*<sub>0</sub>. ∎

<p align="center"><img src="../pictures/settled-questions.svg" width="360" alt="A plane with x in the centre and y at its side. The projections of y on the lines through x lie on a circle over the segment from x to y. Two lines, question 1 and question 2, lead to z1 and z2 on this circle."></p>

The picture shows this plane for the two states of the [other page](hidden-states.md#two-questions-that-make-no-difference). Two states *x* + *ζ* and *x* + *ζ*′ are orthogonal if ⟨*ζ*, *ζ*′⟩ = −1, as it is for *z*<sub>1</sub> and *z*<sub>2</sub>.

**Two orthogonal states can be reached.** Say that a state *can be reached* if finitely many questions settled in *x* or in *y* lead to it from one of the two. We can assume that *x* and *y* are not orthogonal, and choose the phases such that ⟨*x*, *y*⟩ > 0. Let *e* be a unit vector orthogonal to both, and *V* the real span of *x*, *y* and *e*. The angle between two states of *V* is that between the lines on which they lie, at most 90°. Let *θ* be the angle between *x* and *y*. By Lemma 2, questions settled in *x* lead from *y* to all states whose angle with *x* is less than *θ*. Suppose that all states can be reached whose angle with *x* is less than some *α* ≤ 90°. Among them there are states whose angle with *y* is as close to *α* + *θ* as we like, or to 90° if this is smaller: they lie in the plane of *x* and *y* on the other side of *x*. From these, questions settled in *y* lead to all states whose angle with *y* is less than *α* + *θ*, or than 90°. Now exchange *x* and *y*, and go on. After finitely many rounds all states of *V* can be reached that are not orthogonal to *x*. Among them are (*x* + *f*)/√2 and (*x* − *f*)/√2 with a unit vector *f* orthogonal to *x*, and these two are orthogonal. Up to an isometry, *V* with *x* and *y* depends only on *T*(*x*, *y*), and so does the number of questions.

**The overlap.** Let *ψ* and *φ* be the two orthogonal states, take the finitely many questions that lead to them, and let *m* = *μ*<sub>*x*</sub> ∧ *μ*<sub>*y*</sub>. The measure *m* vanishes outside *A*(*x*) and outside *A*(*y*). By Lemma 1, a question that leads from one state to the next makes *m*(Λ ∖ *A*(·)) larger by no more than its disturbance. So *m*(Λ ∖ *A*(*ψ*)) is at most the sum of the disturbances by the questions that lead to *ψ*, and the same holds for *φ*. As *A*(*ψ*) ∩ *A*(*φ*) has the measure zero,

> *ω*(*μ*<sub>*x*</sub>, *μ*<sub>*y*</sub>) = *m*(Λ) ≤ *m*(Λ ∖ *A*(*ψ*)) + *m*(Λ ∖ *A*(*φ*)),

and this is at most the sum of all these disturbances. In (a) it is zero.

**Two questions.** Let 0 < *T*(*x*, *y*) = cos² *θ* ≤ 1/9, and *y* = cos *θ* · *x* + sin *θ* · *u* with a unit vector *u* orthogonal to *x*. Let *v* and *v*′ be the unit vectors in the plane of *u* and *e* at the angles *β* and −*β* from *u*. The projections on the span of *x* and *v*, and on that of *x* and *v*′, lead from *y* to two vectors with the inner product cos² *θ* + sin² *θ* cos² *β* cos 2*β*. For *β* = 45° it is positive, and for *β* = 60° it is cos² *θ* − (sin² *θ*)/8 ≤ 0. So it is zero for some *β* in between. ∎

## One state alone

> **Theorem 2.** Let *H* have the dimension *d* ≥ 3, and let *μ*<sub>*x*</sub> be a law of *x* on which no question settled in *x* leaves a trace. Then *μ*<sub>*x*</sub> is disjoint from every law of every pure state *y* with *T*(*x*, *y*) ≤ 1 − 1/*d*. If *H* has infinite dimension, this holds for all *y* ≠ *x*.

The bound and the measurement in the proof are those of Hardy’s theorem in the form of [Leifer 2014](https://doi.org/10.12743/quanta.v3i1.22), Theorem 9.2. There unitary maps take the place of the questions, and they leave almost every hidden state as it is, not only the law.

*Proof.* We can assume that *x* and *y* are not orthogonal. Let *n* = *d*, or, if the dimension is infinite, let *n* ≥ 3 be so large that *T*(*x*, *y*) ≤ 1 − 1/*n*. Let *W* be the real span of *n* orthonormal vectors that contains *x* and, with a suitable phase, *y*. For a positive number *c* < 1/*n* let *e*<sub>1</sub>, …, *e*<sub>*n*</sub> be an orthonormal basis of *W* with ⟨*e*<sub>*i*</sub>, *x*⟩ = √*c* for *i* ≥ 2 and ⟨*e*<sub>1</sub>, *x*⟩ > 0. For *i* ≥ 2 let *ψ*<sub>*i*</sub> be the vector *x* − √*c* *e*<sub>*i*</sub>, divided by its norm, so that *T*(*x*, *ψ*<sub>*i*</sub>) = 1 − *c*. And let *ψ* be a state in the plane of *x* and *e*<sub>1</sub>, on the other side of *x*, with 1 − 1/*n* < *T*(*x*, *ψ*) < 1 − *c*. By Lemma 2, questions settled in *x* lead from *y* to *ψ*, and from *ψ* to every *ψ*<sub>*i*</sub>.

Let *m* = *μ*<sub>*x*</sub> ∧ *μ*<sub>*y*</sub>. The questions that lead from *y* to *ψ* take *m* to a measure *m*′. They leave no trace on *μ*<sub>*x*</sub>, so *m*′ ≤ *μ*<sub>*x*</sub>, and *m*′(Λ) = *m*(Λ), because in *x* every answer is yes. They take *μ*<sub>*y*</sub> to a law *ν* of *ψ*, multiplied by a number that is at most 1, so *m*′ ≤ *ν*. As in the proof of Theorem 1, now for *x* and *ψ*, almost all *λ* with respect to *m*′ are in all the sets *A*(*ψ*<sub>*i*</sub>) with *i* ≥ 2.

In such a hidden state ask for *e*<sub>1</sub>, …, *e*<sub>*n*</sub> in turn, until an answer is yes. For *i* ≥ 2, that the yes comes at *e*<sub>*i*</sub> has the probability zero in the state *ψ*<sub>*i*</sub>, which is orthogonal to *e*<sub>*i*</sub>, and so it has the probability zero for almost all *λ* in *A*(*ψ*<sub>*i*</sub>). That it never comes has the probability zero in all states of *W*. But for every hidden state the probabilities of these *n* + 1 cases add up to 1. So for almost all *λ* with respect to *m*′ the yes comes at *e*<sub>1</sub>, with probability 1. As *m*′ ≤ *ν*, and as this answer has the probability *T*(*e*<sub>1</sub>, *ψ*) in the state *ψ*, we get *m*(Λ) = *m*′(Λ) ≤ *T*(*e*<sub>1</sub>, *ψ*).

Now let *c* tend to 1/*n*, and *T*(*x*, *ψ*) to 1 − 1/*n*. The angle between *e*<sub>1</sub> and *x* then tends to the angle whose cosine is 1/√*n*, and the angle between *x* and *ψ* to the one whose sine is 1/√*n*. Together they tend to 90°. So *T*(*e*<sub>1</sub>, *ψ*) tends to 0, and *m* = 0. ∎

The bound cannot be raised ([Theorem 3](#models-with-overlap)).

## Models with overlap

Theorem 1 needs its assumption. [Titov 2026](https://github.com/OpenRSI-Foundation/physics-commons/issues/435) has models for all finite sequences of measurements, where each may depend on the results before it. In one of them two given pure states *x* and *y* have laws with the overlap 1 − √(1 − *T*(*x*, *y*)), and no model has more. In another one, for any finite dimension, every pure state has one law, the laws of two states overlap unless the states are orthogonal, and a unitary map that takes *x* to *y* takes the law of *x* to that of *y*. So in finite dimension Theorem 1 would be false for unitary maps in the place of questions.

For what follows we need a similar rule. Allow all measurements with finitely many results *i* that take a positive operator *a* with finite trace, a multiple of a state, to *a*<sub>*i*</sub>. The maps from *a* to *a*<sub>*i*</sub> are linear and positive, and the traces tr *a*<sub>*i*</sub> add up to tr *a*. For a question they are Π*a*Π and Π′*a*Π′. Write *x* also for the projection on the state *x*, and *r*<sup>+</sup> for the greater of the numbers *r* and 0.

**The common part.** Let *l* be a Hermitian operator with finite trace, and let 0 ≤ *w* ≤ (tr *l*)<sup>+</sup>. If a measurement takes *l* to the operators *l*<sub>*i*</sub>, let

> *w*<sub>*i*</sub> = *w* (tr *l*<sub>*i*</sub>)<sup>+</sup> / Σ<sub>*j*</sub> (tr *l*<sub>*j*</sub>)<sup>+</sup>,

or 0 if *w* = 0. The traces of the *l*<sub>*i*</sub> add up to tr *l*, so the denominator is at least *w*. Hence *w*<sub>*i*</sub> ≤ (tr *l*<sub>*i*</sub>)<sup>+</sup>, and the *w*<sub>*i*</sub> add up to *w*. If *l* ≤ *a* for a positive *a*, then *l*<sub>*i*</sub> ≤ *a*<sub>*i*</sub>, and so *w*<sub>*i*</sub> ≤ tr *a*<sub>*i*</sub>.

Now use two kinds of hidden states: *common* ones (*l*, *w*), and *private* ones (*a*, *l*, *w*) with *l* ≤ *a*. A measurement has the result *i* with these probabilities, and leads to the hidden state in the third column:

| Hidden state | Probability of *i* | New hidden state |
|:-:|:-:|:-:|
| (*l*, *w*) | *w*<sub>*i*</sub> / *w* | (*l*<sub>*i*</sub>, *w*<sub>*i*</sub>) |
| (*a*, *l*, *w*) | (tr *a*<sub>*i*</sub> − *w*<sub>*i*</sub>) / (tr *a* − *w*) | (*a*<sub>*i*</sub>, *l*<sub>*i*</sub>, *w*<sub>*i*</sub>) |

If a denominator is zero, any measurable rule will do, because such cases have the probability zero. Let *a* be a state, and let the hidden state be (*l*, *w*) with probability *w* and (*a*, *l*, *w*) with probability 1 − *w*. A sequence of results leads to some (*l*′, *w*′) with probability *w*′, and to (*a*′, *l*′, *w*′) with probability tr *a*′ − *w*′. Together this is tr *a*′, the right probability of the sequence. So *a* can have a law of this kind for every *l* ≤ *a* and *w* ≤ (tr *l*)<sup>+</sup>. If *l* is below two states, both can have such a law, with the same common part. A question settled in *x* leaves *x* as it is, but takes *l* to Π*l*Π. So the hidden state keeps a record of the question.

> **Theorem 3.** Let *H* have the finite dimension *d* ≥ 3, and let 1 − 1/*d* < *T* < 1 for *T* = *T*(*x*, *y*). There is a model with a law of *x* on which no question settled in *x* leaves a trace, and with a law of *y* that overlaps with it. The overlap is (√*T* − √((*d* − 1)(1 − *T*)))².

*Proof.* With a suitable phase *y* = √*T* (*x* + *ζ*<sub>0</sub>), where *ζ*<sub>0</sub> is orthogonal to *x* and its length *t* satisfies *t*² = (1 − *T*)/*T*. Let *s* = *t* √(*d* − 1), so that *s* < 1, and

> *l* = (1 − *s*)(*x* − (*t*²/*s*)(1 − *x*)), *w* = tr *l* = (1 − *s*)².

For *ζ* orthogonal to *x*, of length *r* ≤ *t*, let *a*(*ζ*) be the operator that takes *v* to (*x* + *ζ*)⟨*x* + *ζ*, *v*⟩. Then *l* ≤ *a*(*ζ*): on the plane of *x* and *ζ* the matrix of *a*(*ζ*) − *l* has the rows (*s*, *r*) and (*r*, *r*² + (1 − *s*)*t*²/*s*) and the determinant (1 − *s*)(*t*² − *r*²) ≥ 0, and on the vectors orthogonal to this plane it is a positive number.

As long as only questions settled in *x* are put, and the answers are those that are certain in *x*, the hidden states are *S*, *X* and *Y*(*ζ*). In *S* and *X* the answer to such a question is yes, and the hidden state stays what it is. In *Y*(*ζ*) it is yes with probability (1 + ‖Π*ζ*‖² − *w*)/(1 + ‖*ζ*‖² − *w*), and the hidden state is then *Y*(Π*ζ*). After a no it is the quantum state Π′*ζ*, divided by its norm. For every other measurement *S*, *X* and *Y*(*ζ*) behave as (*l*, *w*), (*x*, *l*, *w*) and (*a*(*ζ*), *l*, *w*).

In the law of *x* the hidden state is *S* with probability *w*, and otherwise *X*. Questions settled in *x* leave this law as it is. In the law of *y* it is *S* with probability *Tw*, and otherwise *Y*(*ζ*<sub>0</sub>). If questions settled in *x* have led from *y* to the vector √*T* (*x* + *ζ*), the hidden state is *S* with probability *Tw* and *Y*(*ζ*) with probability *T*(1 + ‖*ζ*‖² − *w*). Together this is the squared length of the vector, as it should be, and by the above the probabilities of all further results are right, too. For all other preparations the hidden state is the quantum state itself. The overlap is *Tw* = *T*(1 − *s*)². ∎

## Infinite dimension

In infinite dimension the laws of states that are not orthogonal cannot always overlap: whatever the model is, a given law of a state is disjoint from all laws of some other states, and there are such states as close to every state as you like. Nothing needs to be assumed about settled questions for this. But in a separable space there is a model in which the laws of any two states from a dense subspace overlap, unless the states are orthogonal.

The distance of two pure states *x* and *y* is √(1 − *T*(*x*, *y*)) here. With it the pure states form a complete metric space. A set of pure states is *meagre* if it is the union of countably many sets whose closures have no inner points. By Baire's theorem a meagre set contains no ball.

> **Theorem 4.** Let *μ* be a probability law on Λ in a model, for example a law of a pure state.<br>
> (a) For every *ε* > 0 the pure states that have a law whose overlap with *μ* is at least *ε* form a set with compact closure.<br>
> (b) If *H* has infinite dimension, the pure states that have a law which is not disjoint from *μ* form a meagre set. So as close as you like to every pure state there is one all of whose laws are disjoint from *μ*.

> **Lemma 3.** Let *k* ≥ 2 be an integer and 0 ≤ *c* < 1 − 1/*k*. There is a number *κ* > 0 with the following property. If the inner products of any two of the unit vectors *y*<sub>0</sub>, …, *y*<sub>*k*</sub> differ from *c* by at most *κ*, there is a measurement with the results 0, …, *k* on their span that never gives the result *i* in the state *y*<sub>*i*</sub>.

*Proof.* Let *G* be the matrix of the inner products, and let *J*<sub>*i*</sub> be the matrix that has 0 in row *i* and in column *i* and 1 elsewhere. The sum of all *J*<sub>*i*</sub> has *k* on the diagonal and *k* − 1 elsewhere. So with *t* = *ck*/(*k* − 1) < 1 the matrix *G* is the sum of all (*t*/*k*)*J*<sub>*i*</sub> and of a matrix *R* that has 1 − *t* on the diagonal and numbers *r*<sub>*ab*</sub> of absolute value at most *κ* elsewhere. For *κ* < (1 − *t*)/*k* this *R* is a sum of positive matrices of two kinds. One is diagonal with positive numbers. The others belong to the pairs *a* < *b*. They have the absolute value of *r*<sub>*ab*</sub> at the places (*a*, *a*) and (*b*, *b*), *r*<sub>*ab*</sub> at the place (*a*, *b*), its conjugate at the place (*b*, *a*), and 0 elsewhere. There are at least three rows. So each of these pieces, if we also take the diagonal one apart, has only zeros in row *i* and in column *i* for some *i*. Add it to (*t*/*k*)*J*<sub>*i*</sub>. Then *G* is a sum of positive matrices *G*<sub>0</sub>, …, *G*<sub>*k*</sub>, and row *i* and column *i* of *G*<sub>*i*</sub> are zero.

As *R* is positive definite, so is *G*, and the *y*<sub>*i*</sub> are linearly independent. Let *z*<sub>0</sub>, …, *z*<sub>*k*</sub> be the dual basis of their span: ⟨*z*<sub>*a*</sub>, *y*<sub>*b*</sub>⟩ is 1 for *a* = *b* and 0 otherwise. Let *M*<sub>*i*</sub> be the operator that takes *v* to the sum of all *z*<sub>*a*</sub>(*G*<sub>*i*</sub>)<sub>*ab*</sub>⟨*z*<sub>*b*</sub>, *v*⟩. It is positive, and ⟨*y*<sub>*a*</sub>, *M*<sub>*i*</sub>*y*<sub>*b*</sub>⟩ = (*G*<sub>*i*</sub>)<sub>*ab*</sub>. So the sum of the *M*<sub>*i*</sub> is the identity on the span, and ⟨*y*<sub>*i*</sub>, *M*<sub>*i*</sub>*y*<sub>*i*</sub>⟩ = 0. ∎

*Proof of Theorem 4.* (a) In finite dimension the pure states form a compact set, and there is nothing to prove. Let *H* have infinite dimension, let *Y* be the set in question, and suppose that its closure is not compact. Then there are *δ* > 0 and states *y*<sub>1</sub>, *y*<sub>2</sub>, … in *Y* whose distances from each other are at least *δ*. Take unit vectors for them. We may assume that they converge weakly to a vector *v*. Let *c* = ‖*v*‖². For fixed *i* the numbers ⟨*y*<sub>*i*</sub>, *y*<sub>*j*</sub>⟩ tend to ⟨*y*<sub>*i*</sub>, *v*⟩ as *j* grows, and these tend to *c* as *i* grows. So *c* ≤ √(1 − *δ*²) < 1, and for every *κ* > 0 there is a subsequence in which the inner products of any two vectors differ from *c* by at most *κ*. Choose *k* ≥ 2 with *c* < 1 − 1/*k*, the number *κ* of Lemma 3, and such a subsequence. We call it *y*<sub>1</sub>, *y*<sub>2</sub>, … again.

Now take *k* + 1 of these states and their measurement. By Naimark's theorem its results belong to projections Π<sub>0</sub>, …, Π<sub>*k*</sub> that are orthogonal to each other, on a larger space of finite dimension. There is room for it in *H*, and the vectors stay where they are. So we can put these *k* + 1 questions, one after another. In each of the *k* + 1 states exactly one answer is yes, and in the state that belongs to the result *i* this is never the answer to Π<sub>*i*</sub>. For a hidden state *λ* let *ξ*<sub>*i*</sub>(*λ*) be the probability that the earliest yes is the answer to Π<sub>*i*</sub>. For every law of the state that belongs to *i*, almost all *λ* satisfy *ξ*<sub>*i*</sub>(*λ*) = 0 and *ξ*<sub>0</sub>(*λ*) + ⋯ + *ξ*<sub>*k*</sub>(*λ*) = 1. So if the *k* + 1 states have one law each, only the measure 0 is below all these laws.

For every *j* let *ν*<sub>*j*</sub> be a law of *y*<sub>*j*</sub> with *ω*(*μ*, *ν*<sub>*j*</sub>) ≥ *ε*. All these laws and *μ* have densities with respect to a common measure. As we have seen, almost everywhere at most *k* of the densities of the *ν*<sub>*j*</sub> are positive. So the sum of all overlaps *ω*(*μ*, *ν*<sub>*j*</sub>) is at most *k*. But there are infinitely many, and each is at least *ε*, a contradiction.

(b) In infinite dimension every ball contains infinitely many pure states that have the same positive distance from each other. So a compact set has no inner points. The set in (b) is the union of the sets in (a) for *ε* = 1, 1/2, 1/3, …, so it is meagre. ∎

> **Corollary.** If *H* has infinite dimension, there is no σ-finite measure on Λ such that every pure state has a law with a density with respect to it. The pure states that have one form a meagre set.

For such a measure has the same null sets as some probability law *μ*, and a law with a density with respect to *μ* is not disjoint from *μ*.

The questions in the proof of Theorem 4 form a single measurement. So the theorem also holds for models that are only about single measurements, with any finite number of results. For every finite dimension [Aaronson, Bouland, Chua and Lowther 2013](https://doi.org/10.1103/PhysRevA.88.032111) have such a model, in which one law can be chosen for each state such that any two of them overlap unless the states are orthogonal, and they asked what can be said about infinite dimension. By (b) there is no such model there.

Lemma 3 is a variant of Theorem 11(i) of [Saha, Ray, Manna and Leifer 2026](https://arxiv.org/abs/2612.34376), and the step from there to the sum of the overlaps is that of their Theorem 2. The sets of states for which there is such a measurement were characterized by [Johnston, Russo and Sikora 2025](https://doi.org/10.22331/q-2025-02-04-1622), who also treat equal inner products (Theorem 3.2 and Example 3.3). That in infinite dimension no hidden state fits all states of a ball follows from Theorem 1 of [Patra, Pironio and Massar 2013](https://doi.org/10.1103/PhysRevLett.111.090402).

The set in (b) can still contain all states of a dense subspace that are not orthogonal to the given one:

> **Theorem 5.** Let *H* be separable and of infinite dimension. In the model with the hidden states above every pure state can be given one law such that the laws of any two pure states from a certain dense subspace *E* overlap, unless the states are orthogonal.

*Proof.* Let *D* be a positive operator with finite trace that does not have the eigenvalue 0, and let *E* be the range of its square root. It is dense, because 0 is not an eigenvalue. For *u* ∈ *H* give the vector *D*<sup>1/2</sup>*u* in *E* the norm ‖*D*<sup>1/2</sup>*u*‖<sub>*E*</sub> = ‖*u*‖. With this norm *E* is separable, too. So there is a countable set *Q* of unit vectors in *E* such that every unit vector in *E* is a limit of vectors in *Q*, in the norm of *E*. For *q* and *r* in *Q* let *p* be the positive part of *q* − *r*. Its trace is √(1 − *T*(*q*, *r*)). The operator *l*(*q*, *r*) = *q* − *p* is also *r* minus the positive part of *r* − *q*, so it is below *q* and below *r*. Take all operators *l*(*q*, *r*) − *D*/*n* with *n* = 1, 2, … that have a positive trace. There are countably many. Give each of them a positive probability, such that the sum is 1, and draw *l* accordingly. If *l* ≤ *x*, let the hidden state be (*l*, tr *l*) with probability tr *l* and (*x*, *l*, tr *l*) with probability 1 − tr *l*. Otherwise let it be the quantum state itself, (*x*, *x*, 0). For every *l* this is a law of *x*, and so it is on average.

Let *y* and *z* be unit vectors in *E* that are not orthogonal. It is enough to find one of these operators that is below both. For *v* ∈ *H* the absolute value of ⟨*y*, *v*⟩ is at most ‖*y*‖<sub>*E*</sub>‖*D*<sup>1/2</sup>*v*‖. So if *q* = *y* + *e* and *η* = ‖*e*‖<sub>*E*</sub>, the projections satisfy *q* − *y* ≤ (2*η*‖*y*‖<sub>*E*</sub> + *η*²)*D*. Choose *n* with tr *D*/*n* < 1 − √(1 − *T*(*y*, *z*)), and then *q* and *r* in *Q* so close to *y* and *z* in the norm of *E* that *q* − *y* ≤ *D*/*n*, *r* − *z* ≤ *D*/*n* and tr *D*/*n* < 1 − √(1 − *T*(*q*, *r*)) = tr *l*(*q*, *r*). Then *l*(*q*, *r*) − *D*/*n* has a positive trace, and it is at most *q* − *D*/*n* ≤ *y* and at most *r* − *D*/*n* ≤ *z*. ∎

For an oscillator in one dimension with the number operator *N* take *D* = (1 + *N*)<sup>−2</sup>. Then *E* consists of the vectors for which the energy has a finite mean square. So for these states, too, hidden states that fit several of them cannot be excluded without a further assumption, such as that of Theorem 1.

## How many hidden states

Finitely many hidden states are never enough, as [Hardy 2004](https://doi.org/10.1016/j.shpsb.2003.12.001) has shown. Are countably many enough? [Montina 2010](https://casinoqmc.net/tti_talks/deBB_10/montina_tti2010.pdf) asked this in a talk (slide 11). The answer depends on the dimension, and on whether settled questions may leave a trace:

| Dimension | Settled questions may leave a trace | No settled question leaves a trace |
|:-:|:-:|:-:|
| 2 | yes | yes |
| 3, 4, … | yes | no |
| infinite | no | no |

In infinite dimension there is not even a σ-finite measure with respect to which all laws have densities, by the corollary to Theorem 4. In finite dimension we have:

> **Theorem 6.** Let *H* have finite dimension. There is a model with countably many hidden states.

*Proof.* A *history* is a finite sequence of questions with their answers, and ∅ is the empty one. For a history *h* and a question let *h*1 and *h*0 be *h* followed by the yes and by the no. We consider functions *F* of the histories with *F*(*h*) = *F*(*h*1) + *F*(*h*0) for every question. For a Hermitian operator *a* let *F*<sub>*a*</sub>(*h*) be the trace of the operator to which the answers in *h* take *a*. This is such a function. As for the common part above, let *R*(*F*)(∅) = *F*(∅)<sup>+</sup> and

> *R*(*F*)(*hi*) = *R*(*F*)(*h*) *F*(*hi*)<sup>+</sup> / (*F*(*h*1)<sup>+</sup> + *F*(*h*0)<sup>+</sup>)

for *i* = 1 and *i* = 0, or 0 if *R*(*F*)(*h*) = 0. If *R*(*F*)(*h*) > 0, then *F*(*h*) > 0, and the denominator is positive. So *R*(*F*) is again such a function. It is never negative, and *R*(*F*) = *F* if *F* ≥ 0.

(1) *If F ≤ G, then R(F) ≤ R(G).* For *R*(*F*)(*h*) is the product of *F*(*h*)<sup>+</sup> and of one factor for every question in *h*. If *s* and *t* are the values of *F* after its two answers, the factor is (*s* + *t*)<sup>+</sup>/(*s*<sup>+</sup> + *t*<sup>+</sup>), or 0 if neither is positive. It does not become smaller if *s* or *t* grows, because for *s* + *t* > 0 it is 1 minus the sum of the negative parts divided by the sum of the positive parts.

(2) A *form* is a function that one gets from functions *F*<sub>*a*</sub> by finitely many sums, differences and applications of *R*. It is *rational* if the matrices of these *a* in a fixed orthonormal basis have rational components. There are countably many rational forms. *For every form F and every ε > 0 there are rational forms G ≤ F ≤ G′ with G′(∅) − G(∅) ≤ ε.* For *F*<sub>*a*</sub> this is so because the dimension is finite: there are such matrices with *b* ≤ *a* ≤ *b*′ and tr *b*′ − tr *b* ≤ *ε*. It carries over to sums and differences, and by (1) also from *F* to *R*(*F*), with *R*(*G*) and *R*(*G*′).

(3) *Every form F ≥ 0 is a sum of countably many rational forms G ≥ 0.* Let *F*(∅) > 0, since otherwise *F* = 0. By (2) there is a rational form *G* ≤ *F* with *G*(∅) ≥ *F*(∅)/2. Then 0 ≤ *R*(*G*) ≤ *R*(*F*) = *F*. The form *F* − *R*(*G*) is never negative, and its value at ∅ is at most half that of *F*. Go on with it. What is left after *n* steps is at most 2<sup>−*n*</sup>*F*(∅) for every history.

(4) *If F is a form and i an answer to a question, then F<sub>i</sub>(h) = F(ih) is a form, too.* Here *ih* is the history that begins with *i* and goes on with *h*. For *F*<sub>*a*</sub> this function belongs to the operator to which *i* takes *a*. For *R*(*F*) it is *cR*(*F*<sub>*i*</sub>), where *c* is *F*(∅)<sup>+</sup> divided by *F*(1)<sup>+</sup> + *F*(0)<sup>+</sup>, or 0. And a form times a number *c* ≥ 0 is a form, because *cF*<sub>*a*</sub> = *F*<sub>*ca*</sub> and *cR*(*F*) = *R*(*cF*).

Now let the hidden states be the rational forms *F* ≥ 0 with *F*(∅) > 0. By (4) and (3) *F*<sub>*i*</sub> is a sum of rational forms *G*<sub>1</sub>, *G*<sub>2</sub>, … ≥ 0 for each answer *i*. In the hidden state *F* let the answer be *i* and the next hidden state *G*<sub>*n*</sub> with probability *G*<sub>*n*</sub>(∅)/*F*(∅). By induction on the length, a history *h* then has the probability *F*(*h*)/*F*(∅). For a pure state *x* write *F*<sub>*x*</sub> as such a sum, too, and let the hidden state be *G*<sub>*n*</sub> with probability *G*<sub>*n*</sub>(∅). Then *h* has the probability Σ<sub>*n*</sub> *G*<sub>*n*</sub>(*h*) = *F*<sub>*x*</sub>(*h*), as it should be. ∎

**If no settled question leaves a trace.** From dimension three on the laws of different pure states are then disjoint (Theorem 1). So in a model with countably many hidden states at most countably many pure states have a law on which no settled question leaves a trace: each of these laws has a hidden state of positive probability that none of the others has. In dimension two it is different. If a question can have both answers, each of them asks for a single state, and after the answer this is the state. So choose one law for every pure state in the model of Theorem 6, and after each such answer draw the hidden state anew from the law of this state. Then all probabilities remain right, and no settled question leaves a trace.

**Other changes.** The proof of Theorem 6 also works for all other measurements with finitely many results that are allowed above, and so for single changes that can be undone, such as a rotation: they count as measurements with one result. It does not give a model for changes that go on continuously. For these [Montina 2011](https://doi.org/10.1103/PhysRevA.83.032107) has shown that the hidden states need at least as many dimensions as the pure states, under three conditions: the hidden state is all that is remembered, its probabilities are regular in a certain sense, and its changes are invertible, so that it can be reached again from every hidden state that can follow it.

## Remarks

1. **Dimension two.** Let *H* be complex. Here only two questions are settled in *x*, the trivial one and the one that asks for *x*. In the model of [Kochen and Specker 1967](https://doi.org/10.1512/iumj.1968.17.17004) the hidden states are the points *λ* of the unit sphere, the law of the state with the Bloch vector *a* has the density max(*a* · *λ*, 0)/π, and the answer to the question for the state with the Bloch vector *b* is yes if *b* · *λ* > 0. Let the trivial question leave the hidden state alone, and let the hidden state be drawn anew after every other answer from the law of the state that the answer leaves, as in formula (16) of [Ruebeck, Lillystone and Emerson 2020](https://doi.org/10.22331/q-2020-03-16-242). Then all sequences have the right probabilities. Settled questions leave no trace, and the laws of two states overlap unless they are orthogonal.
2. **Fewer questions.** For systems of odd prime dimension, also for several of them, the stabilizer states and their measurements, which can have more than two results, have a model in which the laws are the discrete Wigner functions ([Ruebeck, Lillystone and Emerson 2020](https://doi.org/10.22331/q-2020-03-16-242), Section 4.3). There the law is a linear function of the density operator. So *μ*<sub>*x*</sub>*K* is the law of Π*x* = *x*, and settled questions leave no trace, although they can change the hidden state. The laws of two states overlap unless the states are orthogonal.
3. **One law for every state.** By Theorem 6 of [Saha, Ray, Manna and Leifer 2026](https://arxiv.org/abs/2612.34376) different pure states have disjoint laws if each of them has a single law, whatever channel has led to it. It is not enough to assume this for the unitary maps of *H*, as the model of Titov shows.
4. **Unitary maps.** Let a model also have a kernel for every unitary map, and let its laws give the right probabilities for sequences with such maps, too. Suppose that unitary maps that leave *x* as it is leave no trace on *μ*<sub>*x*</sub>. In finite dimension this is not enough, as the model of Titov shows. What makes the difference is that a question is settled in the state to which it leads, while a unitary map moves on. But the overlap is small: for 0 < *T* < 1/4 it is at most *T*(1 + 2√*T*)/(*d* − 2) in dimension *d* > 3 ([Allen 2016](https://doi.org/10.1007/s40509-015-0066-2), Theorem 2). In infinite dimension a single unitary map *U* is enough. Let *U* leave *x* as it is, and let ⟨*e*, *U*<sup>*n*</sup>*f*⟩ tend to 0 as *n* grows for all *e* and *f* orthogonal to *x*, as for a shift. If *U* leaves no trace on *μ*<sub>*x*</sub>, then *μ*<sub>*x*</sub> is disjoint from every law *ν* of every pure state *y* ≠ *x*. For every state *U*<sup>*n*</sup>*y* has a law that overlaps *μ*<sub>*x*</sub> at least as much as *ν* does, and the inner product of *U*<sup>*m*</sup>*y* and *U*<sup>*n*</sup>*y* tends to *T*(*x*, *y*) as *n* − *m* grows. So by Lemma 3 and the proof of Theorem 4 infinitely many of these overlaps have a finite sum. This is about the law that *U* leaves as it is. Other laws of *x* can overlap with laws of *y*. So a weaker symmetry excludes nothing: [Leifer 2014](https://doi.org/10.12743/quanta.v3i1.22), Definition 11.4, asks for every pure state and every unitary map that leaves it as it is only that some law of the state remains as it is, and this law may depend on the map. The model with the hidden states above has this property in every dimension, because the quantum state itself is such a law.

[Is something hidden behind the state?](hidden-states.md) · [Back to the main page](../README.md)
