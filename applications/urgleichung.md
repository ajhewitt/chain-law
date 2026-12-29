# What does q count, and when is it 2?

*An application: the chain law and the Born rule in QBism*

In QBism, the Born rule compares two experiments. In one you put a question to a system at once. In the other you make a certain measurement beforehand. The rule, called the *Urgleichung*, says how your expectations for the two should fit together. In 2010 Christopher Fuchs placed it in [a family of rules](https://arxiv.org/abs/1003.5209) with a whole number *q*. Ordinary probability has *q* = 0, and quantum theory has *q* = 2. What does *q* count, and when is it 2?

**In short.** It counts the independent directions in which two ways can interfere. With three or more exclusive states, the [chain law](../README.md#when-asking-makes-no-difference) and a question for every state leave only 1, 2, 4 and 8. And *q* is 2 exactly when the order of two questions in a round trip can matter, but the order of two round trips cannot. A system that obeys the Urgleichung is quantum if its exclusive states, taken two at a time, define qubits.

## When any two states define a qubit

A *qplex* is a set of states that fits the Urgleichung and cannot be made larger. The states of quantum theory form one of many. In 2017 [Appleby, Fuchs, Stacey and Zhu](https://doi.org/10.1140/epjd/e2017-80024-y) took a set of *d* exclusive states and asked what follows if any *d* − 1 of them define a smaller qplex, and so on down to two, which define a qubit. They saw no way to meet this condition other than quantum theory. For a single set there [are others](any-two-states.md#remarks), and also for any finite number of sets. But if the condition holds for every such set, there is none, and the qubits are enough: if any two states of every set of *d* exclusive states define a qubit, and there is such a set, the whole is quantum theory.

1. **Every state is a mixture of *d* exclusive ones.** Given a state, take *d* exclusive states for which the squares of its probabilities have the greatest sum. Could the given state have a part that lies between two of the *d*? Then these two could be turned in the ball of their qubit, towards this part, and the sum would grow. So there is no such part.
2. **Filters leave pure states pure.** What a no to *x* leaves of a state is its projection on the states that exclude *x*. That a pure state stays pure in this way used to be an assumption. [Paper 0](../README.md#six-papers) shows that it follows from the point above. With it comes the chain law.
3. **Quantum theory.** So the states belong to one of a few algebras of matrices. In *d*² dimensions, and with a qubit for any two exclusive states, only the matrices with complex numbers are left.

The *d*² dimensions are needed. With one more there is a set of states that meets the condition and is not quantum. [The proof](any-two-states.md) is a page of its own and uses a theorem of Paper 0.

## The rule

Let *P* be the probability that you find a system in the state *y* if it is in the state *x* and you ask at once. Let *P*′ be the same probability if the measurement is made beforehand. With *d* exclusive states, the rules of the family read

> *P* = (1 + *qd*/2) *P*′ − *q*/2.

For *q* = 0 this is *P* = *P*′, the law of total probability: the measurement makes no difference. For *q* = 2 it is the Urgleichung, *P* = (*d* + 1) *P*′ − 1. The numbers 1 and 4 belong to variants of quantum theory with real numbers and with quaternions.

If the measurement is a suitable one, the rule holds for all *x* and *y*. QBism favours a SIC: *d*² states, any two of which are found in one another with the same probability.

## Three ways

A photon can take three ways, *a*, *b* and *c*. Call a state *halfway* between two of them if you find the photon in either with probability 1/2. Such states differ in the phase between the two ways. For every two ways take three of them, with phases a third of a turn apart. This makes nine.

<p align="center"><img src="../pictures/nine-states.svg" width="420" alt="A triangle with the corners a, b and c. On each side there is a circle of halfway states, with three states marked on it. Two states on the same side have the probability 1/4, and two on different sides 1/2 times 1/2."></p>

Any two of the nine are found in one another with probability 1/4.

- **On the same side** this is so by the choice of the phases.
- **On different sides** it is so by the chain law. Let *t* be halfway between *a* and *b*, and *s* halfway between *b* and *c*. If you find *s*, the answer to “in *a*?” could only have been no, so it makes no difference to ask this beforehand. In the state *t* you get a no with probability 1/2, and it leaves *b*. From there you find *s* with probability 1/2. Together this is 1/2 × 1/2 = 1/4.

So the nine states are a SIC. In the measurement each of them has a third of the probability that it has when you ask for it alone. The state *a*, for example, leads to the six states on the two sides at *a*, to each with probability 1/6, and from each of them back to *a* with probability 1/2. That makes *P*′ = 1/2. In the same way:

| State | You ask for | *P*, at once | *P*′, after the measurement |
|---|---|:-:|:-:|
| *a* | *a* | 1 | 1/2 |
| *a* | *b* | 0 | 1/4 |
| *a* | halfway between *a* and *b* | 1/2 | 3/8 |
| one of the nine | another of the nine | 1/4 | 5/16 |

In every row *P* = 4*P*′ − 1. This is the rule for *d* = 3 and *q* = 2.

## What q counts

On each side of the triangle the halfway states form a circle, one state for each phase. A circle lies in a plane, and a plane has two independent directions. This is the 2. With other numbers in the place of the complex ones, the halfway states form another figure:

| Numbers | Halfway states between two ways | *q* | The rule for three ways |
|---|---|:-:|---|
| real | two points | 1 | *P* = (5/2) *P*′ − 1/2 |
| complex | a circle in two dimensions | 2 | *P* = 4 *P*′ − 1 |
| quaternions | a sphere in four dimensions | 4 | *P* = 7 *P*′ − 2 |
| octonions | a sphere in eight dimensions | 8 | *P* = 13 *P*′ − 4 |

## What the chain law adds

In the family, *q* can be any whole number. The chain law is stricter. Suppose that every state, at the start and after each answer, has a question of its own, so that none of them is a mixture. If there are three or more exclusive ones among them, only the four rows of the table are left, the fourth one for exactly three exclusive states. Even *q* = 0 drops out: as long as you may find a ball in any of three boxes, its state is a mixture.

What singles out the 2 is order. A [round trip](../examples/round-trip.md) is a sequence of questions that leads a state back to itself. What remains of it is a shift of phase against another way.

- For *q* = 1 the order of two questions in a round trip never matters.
- For *q* = 2 it can matter, but the order of two round trips cannot.
- For *q* = 4 and *q* = 8 even the order of two round trips can matter.

The converse holds too. The chain law, a question for every state, three or more exclusive states and the Urgleichung together give the kinematics of quantum theory: a complex Hilbert space of *d* dimensions, the Born rule for all questions, and the change of a state by an answer.

## The argument in brief

The numbers in brackets refer to [Paper 5](../README.md#six-papers).

1. Let *p*(*x*, *y*) be the probability *P* above. The functions *f*<sub>*x*</sub> = *p*(*x*, ·) span a space with the inner product ⟨*f*<sub>*x*</sub>, *f*<sub>*y*</sub>⟩ = *p*(*x*, *y*). By the chain law it is made up of *d* lines, one for each of *d* exclusive states, and of spaces that all have the same dimension *q*, one for every two of these states (Lemmas 8 and 11, formula 4.6). They hold what a question changes. So the whole space has *d* + *qd*(*d* − 1)/2 dimensions. In [Fuchs 2010](https://arxiv.org/abs/1003.5209) this is the number of outcomes of the measurement.
2. Let the measurement have the outcomes *s*<sub>*i*</sub>, with the probabilities *w*<sub>*i*</sub> *p*(*x*, *s*<sub>*i*</sub>) in the state *x*. These add up to 1, and it follows that the *w*<sub>*i*</sub> add up to *d*. The Urgleichung says that *p*(*x*, *y*) = (*d* + 1) Σ *w*<sub>*i*</sub> *p*(*x*, *s*<sub>*i*</sub>) *p*(*s*<sub>*i*</sub>, *y*) − 1. Both sides are bilinear forms on the space, so they have the same trace. On the left it is the number of dimensions. On the right the sum contributes the *w*<sub>*i*</sub>, and the 1 stands for the constant function 1, whose squared length is *d*. This makes (*d* + 1)*d* − *d* = *d*². So *d* + *qd*(*d* − 1)/2 = *d*², and *q* = 2.
3. So what a question changes between two ways lies in a plane. On this plane a round trip of two questions is a turn, up to a factor, and the other order turns it the other way (5.2, 5.3). Turns of a plane can be exchanged, and not all of them are trivial (5.4). This is the second assumption of Paper 5, and its Theorem 1 gives the complex Hilbert space. The quarter turn is the imaginary unit.

With free constants in the rule, the same count gives those of the family. That only 1, 2, 4 and 8 are possible, and what order says about each, is Theorem 2. A suitable measurement always exists, with or without a SIC: the average over all states satisfies the rule, and finitely many states with the right weights have the same average.

## What stays open

- **Why the order of two round trips makes no difference.** This page turns a question about a number into a question about order. Experiments [have found no effect of this order](../examples/round-trip.md#why-nothing-beyond-the-complex-numbers), though it is disputed whether they could have. Why there should be none is another matter.
- **Whether *q* must be the same for all systems.** Fuchs and Schack assume it. Here it is shown only within one system: the states that exclude a given one form a smaller system with the same *q*.
- **Two ways alone.** With only two exclusive states the chain law says next to nothing.

## Where the rule comes from

The Urgleichung is the subject of [Fuchs and Schack 2013](https://doi.org/10.1103/RevModPhys.85.1693), and the family is formula (12) of [Fuchs 2010](https://arxiv.org/abs/1003.5209). Fuchs and Schack get *q* = 2 from an assumption about any two exclusive states of any system: written as vectors, their probabilities form an angle of 60 degrees. In later work it follows from other assumptions about the states ([Stacey 2019](https://arxiv.org/abs/1907.02432)) or from the number of outcomes ([DeBrota, Fuchs, Pienaar and Stacey 2021](https://doi.org/10.1103/PhysRevA.104.022207)).

Stacey also says what *q* would count if the states were self-adjoint matrices: it is one more than the number of imaginary units in the entries, and only for 1, 2, 4 and 8 can such entries be divided by one another (Section VI). Here no matrix is assumed. That only these values are left follows from the chain law.

[Appleby, Fuchs, Stacey and Zhu 2017](https://doi.org/10.1140/epjd/e2017-80024-y) get from the Urgleichung to quantum theory with a symmetry group, and ask for a more basic way. The condition on the smaller parts is theirs as well. The chain law and a question for every state give it back, so the two say the same. In [Weiss 2026](https://arxiv.org/abs/2609.03333) quantum theory comes out of conditions on the probabilities of a single measurement, which is then a 3-design (Chapter 7).

The nine states are [Example 5 of Słomczyński and Szymusiak 2020](https://doi.org/10.22331/q-2020-09-30-338). What becomes of the rule over the real numbers is studied by [Fuchs, Olshanii and Weiss 2022](https://arxiv.org/abs/2206.15343).

[Back to the main page](../README.md)
