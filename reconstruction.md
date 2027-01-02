# The reconstruction

Put questions to a system, one after another, that are answered yes or no. Nobody tells you a probability, a state or a space. All you know is which of two sequences of answers is the more plausible.

> **Theorem.** If this ranking has the nine properties (a) to (i) below, then the answers are projections of a complex Hilbert space of dimension at least three, and of two sequences the more plausible one has the greater probability by the Born rule. The states are dense among the rays of the space, and each of them has an answer of its own. With this, the converse holds as well. And none of the nine properties can be left out.

This theorem ties the [six papers](README.md#six-papers) together and is in none of them. A computer has checked every step of its proof.

The usual axioms of mathematics, known as [ZFC](https://en.wikipedia.org/wiki/Zermelo%E2%80%93Fraenkel_set_theory), say nothing about *nature*, so every theory has to assume something. This one assumes the nine properties of the ranking, and they are all listed below. The theorem works in both directions, so no more comes out than goes in.

## What goes in

Answers and a comparison are given. Nine properties of this comparison are assumed: seven in general, (a) to (g), and one for each of the two assumptions, (h) and (i). Nothing else is assumed. The names in brackets are those in [Lean](lean/Reconstruction/Premises.lean).

**What is given.** Every answer *Q* has its no, *Q*′, and the no of *Q*′ is *Q* again. A *sequence* is a finite row of answers in the order in which they came. The empty sequence is ∅, and *wv* is *w* followed by *v*. We write *w* ≽ *v* if *w* is at least as plausible as *v*. If also *v* ≽ *w*, we write *w* ∼ *v*, and if not, then *w* is *more plausible* than *v*.

**A ranking.**

- **(a)** (`SameEnd`) Two sequences that end with the same answer can be compared: *wQ* ≽ *vQ* or *vQ* ≽ *wQ*.
- **(b)** (`Transitive`) If *w* ≽ *v* and *v* ≽ *u*, then *w* ≽ *u*.
- **(c)** (`Start`) To have asked nothing, ∅, is not the least plausible of all.
- **(d)** (`Again`) A question put again at once gets the same answer: a sequence that ends with *QQ*′ is the least plausible of all.
- **(e)** (`Reverse`) Noes are ranked the other way round: from *wQ* ≽ *wS* follows *wS*′ ≽ *wQ*′.
- **(f)** (`AddsUp`) An advantage adds up.
- **(g)** (`Asks`) Every state has a question of its own.

For (f) and (g) we need to say what a state is. A sequence is *possible* if it is not the least plausible of all. What a possible sequence *w* leaves is a **state**, the ranking of all that can follow: in this state *v* ≽ *u* means that *wv* ≽ *wu*. A sequence that is possible in the state *x* leads to a state, and if this is *x* again, the sequence is a *round trip* from *x*. Now let *u* and *v* be round trips from *x*, with *u* the more plausible. Then (f) says that *u*ⁿ⁺¹ ≽ *v*ⁿ in the state *x* for some number *n*. Repeated often enough, the advantage pays for one more *u*.

An answer is *certain* in a state if it is at least as plausible there as ∅. Then (g) says that for every state *x* there is an answer that is certain in *x* and in no other state. It is the yes to the question for *x*, and we write *x* for it, too.

**(1) A state cannot remember being asked what it now knows.**

- **(h)** (`Premise1`) The [chain law](README.md#when-asking-makes-no-difference): if *Q* is certain in *x*, then *wQx* ~ *wx* for every *w*. Asking *Q* beforehand makes no difference to finding *x*.

**(2) A round trip can remember which way it went.** A state *excludes* the state *y* if the yes to *y* is not possible in it. It is *between* *a* and *b* if it is neither of them and excludes every state that excludes both.

- **(i)** (`Premise2`) For some states *a*, *b* and *c* that exclude one another, *y* and *z* between *a* and *b*, and *s* and *t* between *b* and *c*, the sequence *y*′*z*′*b*′*s*′*t*′*x* is more plausible than *z*′*y*′*b*′*s*′*t*′*x* in every state *x* between *a* and *c*.

Think of *x* as made of two parts, *a* and *c*. Each makes a round trip: *y*′*z*′*b*′ leads *a* back to *a*, and *s*′*t*′*b*′ leads *c* back to *c*. (The no to *b* at the end is left out, because by (h) it makes no difference.) In one order of *y* and *z* the two parts go round the same way, and in the other they go opposite ways. By (i) all states *x* agree on which is which.

In an interferometer, *a* and *b* are vertical and horizontal light in one arm, *c* is light in the other arm, and *x* is light in both. A [worked example](examples/round-trip.md#all-states-agree) has the numbers.

Paper 5 gives probabilities to the sequences and has (g) and (h), too. In the place of (i) it assumes that a round trip can remember which way it went, but not when: the order of two noes in some round trip matters, and the order of two round trips does not. Here this comes out (`all_round_trips`), and no number is given to anything.

## What comes out

There are a complex Hilbert space of dimension at least three, a unit vector *e* in it, and for every answer *Q* a projection *Q̂*, with 1 − *Q̂* for its no, such that *w* ≽ *v* exactly if *P*(*w*) ≥ *P*(*v*), where

> *P*(*Q*₁*Q*₂ … *Q*ₙ) = ‖*Q̂*ₙ ⋯ *Q̂*₂ *Q̂*₁ *e*‖².

The multiples of the vectors *Q̂*ₙ ⋯ *Q̂*₁ *e* are dense in the space, and the projection on the ray of each of them belongs to an answer.

- **The Born rule.** No other probabilities fit the ranking. Let numbers *p*(*w*) ≥ 0 order the sequences in the same way, with *p*(∅) = 1 and *p*(*wQ*) + *p*(*wQ*′) = *p*(*w*). Then *p* = *P*.
- **States.** The states are rays, and the answer *Q* leads from the ray of *ψ* to the ray of *Q̂ψ*. This is the rule of Lüders.
- **Only one space.** It is unique up to a unitary or an antiunitary map.
- **Every space.** Every complex Hilbert space of dimension at least three, finite or infinite, comes out in this way, with all its projections as answers.

## Nothing can be left out

For each of the nine properties there is a ranking that has the other eight, with three states that exclude one another, but does not come from a complex Hilbert space. In each case one takes the Born ranking for all projections in three dimensions and changes one thing:

| Property | What is changed |
|---|---|
| **(a)** Two sequences that end with the same answer can be compared | Sequences tie only if they lead to the same state |
| **(b)** The comparison is transitive | Possible sequences tie if their lengths differ by two or more |
| **(c)** To have asked nothing is possible | The empty sequence comes after all others |
| **(d)** A question put again at once gets the same answer | A coin can be tossed at any time |
| **(e)** Noes are ranked the other way round | Among ties, the sequences that lead to one chosen state come before the others |
| **(f)** An advantage adds up | The answers depend on a number *n*, and one sequence comes before another if it does so for almost all *n* |
| **(g)** Every state has a question of its own | The answer that asks for the state at the start is taken away |
| **(h)** The chain law | There is a question that is always answered yes and after which all starts anew |
| **(i)** A round trip can remember which way it went | Real instead of complex numbers |

Quaternions do not have (i) either, but for another reason (`other_numbers`). With real numbers the two sequences always tie, and no state can tell which way a trip went. With quaternions some states can. But whenever one of them favors the one order, another favors the other. For (i) it would be enough that some state can tell and that none disagrees (`none_disagrees`).

## How the proof goes

Here it is in outline. The folder [`Proofs`](lean/Reconstruction/Proofs/README.md) has it in full.

**1. States.** In the state *x* the yes to *x* is certain. By (h), with *Q* = *x*, it stays certain after itself, so by (g) it leads back to *x*, and it ties with ∅. Its no is not possible, by (d). So *Q*′ ≽ *x*′ for every answer *Q*, and (e) gives *x* ≽ *Q*: no answer is more plausible than ∅. In the same way one sees that *Q* is certain exactly if *Q*′ is not possible, and by (h) it then leads back to *x*. And if *Q* leads from *x* to *y*, then *Q* ∼ *Qy* ∼ *y* in the state *x*, by (h). So a sequence of answers can be read as a sequence of states.

**2. What is not possible stays so.** (d) does not say this. Suppose that *x* excludes *y*. Then *y*′ is certain in *x*, so *x* ∼ *y*′*x* in the state *y*, by (h), and *y*′ is not possible there. So either *y* excludes *x* as well, or a sequence is possible although its beginning is not. To rule this out takes the states of (2). Call a state *firm* if it excludes every state that excludes it. If a state *x* does not exclude another state *t*, then what the no to *t* leaves of *x* is firm exactly if *t* is. Since *y* is between *a* and *b*, both are firm, and *a* is what the no to *b* leaves of some state that does not exclude *b*. By *s*, which is between *b* and *c*, the same holds for *c*. Now *a* excludes *c*. So every state that *b* does not exclude is firm, and by (e) every state that it excludes also excludes it. This carries over from *b* to the states that it does not exclude, from these to others, and so on. In the set of all these states exclusion is mutual, and they and the states outside exclude one another. A sequence whose beginning is not possible does not lead into this set, nor out of it. So the state at the start is in it, and what is not possible stays so. Then a further answer never makes a sequence more plausible, and exclusion is mutual.

**3. Any two sequences can be compared.** (a) says this only of sequences with the same end. But for any two states there is one that both exclude, because there are three states that exclude one another. The no to it is certain after both sequences, so it changes nothing, and with it they have the same end.

**4. What follows makes no difference.** What comes before two round trips from *x* makes no difference to their comparison. For what comes after them we need (f). Let *u* be less plausible than ∅, but more plausible than *v*. By (f) *u*ⁿ⁺¹ ≽ *v*ⁿ for some *n*, and (f) can be used again for the powers. So the advantage pays for as many more *u* as you like. Suppose now that *F* = *uz* were more plausible than *zu* for some round trip *z*. Then *F*ⁿ⁺² ≽ (*zu*)ⁿ for some *n*. With *Fu* before both sides, *FuF*ⁿ⁺² ≽ *F*ⁿ⁺¹*u* ≽ *F*ⁿ⁺², and so no power of *Fu* is less plausible than *F*ⁿ⁺². But *F* is more plausible than *Fu*, so some power is. Hence *zu* ≽ *uz*. With *uz* and *u* in the place of *u* and *z* this says *uuz* ≽ *uzu*, and so *uz* ≽ *zu*. Round trips can be exchanged, up to ties. (Where neither what comes before nor what comes after makes a difference, this is a theorem of [Alimov 1950](https://www.mathnet.ru/eng/im3291) on ordered semigroups.) And *z* is more plausible than *zu*, so *z*ⁿ⁺¹ ≽ (*zu*)ⁿ ∼ *z*ⁿ*u*ⁿ for some *n*, that is *z* ≽ *u*ⁿ. Now an advantage makes up for any loss, if it is repeated often enough, and an advantage at one end of a way is an advantage at the other.

**5. Numbers.** By Hölder’s theorem the round trips from a state have numbers, which are multiplied if one trip follows the other. As in Paper 4, they come from numbers *p*(*x*, *y*) for the single steps, and (h) becomes the chain law for *p*. Nothing is known yet about sums. The theorem of Paper 3 leaves three cases. Either of the two numbers for a yes and its no the larger one is always 1. Then some answers would cost nothing without being certain, against step 1. Or both can be as small as you like. This contradicts (e): of the tests on one line, those with a less plausible yes than a given one have a more plausible no. Or, once the scale is changed, the two numbers add up to 1. This is the case that is left.

**6. One imaginary unit.** What questions change between *a* and *c* can be added, and these changes form a real space with an inner product. On them the round trip *y*′*z*′*b*′ is a number and a turn *J*, and *z*′*y*′*b*′ is the same number and −*J*. Put *b*′ before *x* in (i), which by (h) makes no difference. Then *s*′*t*′*b*′ is a round trip, too, and has a turn *H*. Both turns are skew, and the square of each is a number. The two sequences in (i) lead *x* back to *x*, so by (f) the more plausible one has the greater number. Up to a positive factor the two numbers differ by −⟨*Jω*, *Hω*⟩, where *ω* is a change that belongs to *x*. So by (i) *J* and *H* are not zero, and nowhere do they have the same direction. Now there is a change *ε* at which *H* can be exchanged with *J*, and with the turn of every other round trip that has the no to *y*. It comes from a state between *a* and *b* and one between *b* and *c*. From this it follows that *Jε* and *Hε* have opposite directions. And if the turn of another of these round trips had a part at a right angle to *J*, then *J* and *H* would have the same direction at some other change. So the turns of all these round trips are multiples of *J*, and then so are all the others. Up to a factor, *J* is the imaginary unit, and any two round trips can be exchanged.

**7. The space.** The products of the numbers along the sequences are probabilities, and they satisfy the assumptions of Paper 5. The theorem of that paper gives the complex Hilbert space, the projections, the rays and the rule of Lüders. And of two sequences with different probabilities the more probable one is the more plausible.

**8. Equal probabilities tie.** Suppose that among sequences with the same probability those that lead to *y* came before those that lead to *s*. By step 4 this does not depend on the sequences. Take a state *x* in which *y* and *s* are equally probable. By (e), what the no to *s* leaves of *x* then comes before what the no to *y* leaves of *x*. The space has room for two triples of states that exclude one another, *y*, *b*, *c* and *s*, *a*, *d*, and for three such states *x*, by which “*y* before *s*” turns into “*a* before *b*”, then into “*c* before *d*”, and then into “*s* before *y*”.

**9. No other probabilities.** From three dimensions on, a sequence can be followed by an answer whose probability is as near as you like to any given number between 0 and 1. So every sequence can be cut into nearly equal parts, and counting these parts compares any two sequences. Numbers with the same order and the same sums have to agree with *P*.

The converse is a calculation. The powers of a number below 1 tend to 0, which gives (f). For (i) let *x* be a superposition of *a*, with probability *p*, and of *c*. Let *λ* and *μ* be the numbers by which *y*′*z*′*b*′ multiplies *a* and *s*′*t*′*b*′ multiplies *c*. Then the amplitude to find *x* again is *pλ* + (1 − *p*)*μ*. With *z*′*y*′*b*′ it has the conjugate of *λ* in the place of *λ*. So the former of the two probabilities is greater by 4*p*(1 − *p*) Im *λ* Im *μ*. If neither number is real, this is positive in one of the two orders of *s* and *t*, and then it is so for every *x*.

## What is outside

- **Time.** Nothing here says how a state changes while no question is put.
- **What the questions are about.** There is no position, energy or spin here, and no constant of nature. How many dimensions the space has is not said either, only that there are at least three.
- **Nature.** The theorem says what follows from the nine properties. Whether nature has them is for experiments to say.

## What stays open

- **Weaker forms.** None of the nine properties can be left out. How far they can be weakened is not known.
- **Everything else** that [the papers leave open](README.md#what-stays-open): time, why a question gets the answer that it gets, and where the assumption about round trips comes from.

## Earlier work

Orders on the events of a given Hilbert space have been represented by states, by [Ochs 1985](https://doi.org/10.1007/BFb0074487), [Mutangadura 1990](https://doi.org/10.1007/BF02156538) and [Lehrer and Shmaya 2006](https://doi.org/10.1098/rspa.2006.1672). On finite test spaces they give a probability and no space, as [Fritz and Leifer 2015](https://arxiv.org/abs/1505.01151) show. Here sequences are ranked and not events, and the space comes out. The papers say more: [Paper 4](https://doi.org/10.5281/zenodo.25575390) about orders in the place of probabilities, and [Paper 5](https://doi.org/10.5281/zenodo.25580797) about other ways to quantum theory.

## Every step, in Lean

[The proof in Lean](lean/README.md) has the same theorem in a language that a computer can check, and its proof with every step. That page also says how to check it yourself.
