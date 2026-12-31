# Reconstruction

Put questions to a system, one after another, that are answered yes or no. Nobody tells you a probability, a state or a space. All you know is which of two sequences of answers is the more plausible.

> **Theorem.** If this ranking has the ten properties (a) to (j) below, then the answers are projections of a complex Hilbert space of dimension at least three, and of two sequences the more plausible one has the greater probability by the Born rule. The states are dense among the rays of the space, and each of them has an answer of its own. With this, the converse holds as well. And none of the ten properties can be left out.

This is the [boundary of the project](../README.md). It ties the [six papers](../../README.md#six-papers) together and is in none of them.

| File | What it holds |
|---|---|
| [`Premises`](Premises.lean) | **What goes in** |
| [`Results`](Results.lean) | **What comes out** |
| [`Limits`](Limits.lean) | Why nothing of what goes in can be left out |
| [`Further`](Further.lean) | What need not be said, because it follows |
| [`Proofs`](Proofs.lean) | A proof for every result; `foo_proved` proves `foo` |

The folder [`Proofs`](Proofs) holds the work. The proof also uses the systems [Answers](../Answers) and [Rankings](../Rankings), and what they [share](../Shared) with Geometry.

## The theorem in words

The names in brackets are those of the clauses in [`Premises.lean`](Premises.lean).

**Answers.** Every answer *Q* has its no, *Q*′, and the no of *Q*′ is *Q* again. A *sequence* is a finite row of answers in the order in which they came. The empty sequence is ∅, and *wv* is *w* followed by *v*. We write *w* ≽ *v* if *w* is at least as plausible as *v*, and *w* ∼ *v* if also *v* ≽ *w*.

**A ranking.**

- **(a)** (`Total`) Any two sequences can be compared: *w* ≽ *v* or *v* ≽ *w*.
- **(b)** (`Transitive`) If *w* ≽ *v* and *v* ≽ *u*, then *w* ≽ *u*.
- **(c)** (`Start`) To have asked nothing, ∅, is not the least plausible of all.
- **(d)** (`Again`) A question put again at once gets the same answer: a sequence that ends with *QQ*′ is the least plausible of all.
- **(e)** (`Reverse`) If one answer is the more plausible, its no is the less plausible: from *wQ* ≽ *wS* follows *wS*′ ≽ *wQ*′.
- **(f)** (`AddsUp`) An advantage adds up.

For (f) we need to say what a state is. A sequence is *possible* if it is not the least plausible of all. What a possible sequence *w* leaves is a **state**, the ranking of all that can follow: in this state *v* ≽ *u* means that *wv* ≽ *wu*. A sequence that is possible in the state *x* leads to a state, and if this is *x* again, the sequence is a *round trip* from *x*. Now let *u* and *v* be round trips from *x*, with *u* the more plausible, and let *t* be possible in *x*. Then (f) says that *u*ⁿ*t* ≽ *v*ⁿ in the state *x* for some number *n*. Repeated often enough, the advantage makes up for any loss.

**(1) A state cannot remember being asked what it knows.** An answer is *certain* in a state if it is at least as plausible there as ∅.

- **(g)** (`Asks`) Every state *x* has a question of its own, and the yes to it is certain in *x* and in no other state. We write *x* for this yes, too.
- **(h)** (`Chain`) The [chain law](../../README.md#when-asking-makes-no-difference): if *Q* is certain in *x*, then *wQx* ∼ *wx* for every *w*. Asking *Q* beforehand makes no difference to finding *x*.

**(2) A round trip can remember which way it went, but not when.** The order of two noes in some round trip matters. The order of this round trip and any other does not. A state *excludes* the state *y* if the yes to *y* is not possible in it. It is *between* *a* and *b* if it excludes every state that excludes both *a* and *b*. For some states *a*, *b* and *x*, and two states *y* and *z* between *a* and *b*:

- **(i)** (`OrderMatters`) *y*′*z*′*b*′ and *z*′*y*′*b*′ are round trips from *a*, but they lead *x* to two different states.
- **(j)** (`Exchanges`) If *u*′*v*′*b*′ is a round trip from *a*, too, with *u* and *v* between *a* and *b*, then *y*′*z*′*b*′*u*′*v*′*b*′ and *u*′*v*′*b*′*y*′*z*′*b*′ lead *x* to the same state.

In an interferometer, *a* and *b* are vertical and horizontal light in one arm, and *x* is light in both arms. A [worked example](../../examples/round-trip.md) has the numbers. Paper 5 makes these two assumptions about probabilities. It makes the second one for any two round trips, of any length, and it takes three states that exclude one another. Here all this comes out, and no number is given to anything.

**What comes out.** There are a complex Hilbert space of dimension at least three, a unit vector *e* in it, and for every answer *Q* a projection *Q̂*, with 1 − *Q̂* for its no, such that *w* ≽ *v* exactly if *P*(*w*) ≥ *P*(*v*), where

> *P*(*Q*₁*Q*₂ … *Q*ₙ) = ‖*Q̂*ₙ ⋯ *Q̂*₂ *Q̂*₁ *e*‖².

The multiples of the vectors *Q̂*ₙ ⋯ *Q̂*₁ *e* are dense in the space, and the projection on the ray of each of them belongs to an answer.

- **The Born rule.** No other probabilities fit the ranking. Let numbers *p*(*w*) ≥ 0 order the sequences in the same way, with *p*(∅) = 1 and *p*(*wQ*) + *p*(*wQ*′) = *p*(*w*). Then *p* = *P*.
- **States.** The states are rays, and the answer *Q* leads from the ray of *ψ* to the ray of *Q̂ψ*. This is the rule of Lüders.
- **Only one space.** It is unique up to a unitary or an antiunitary map.
- **Every space.** Every complex Hilbert space of dimension at least three, finite or infinite, comes out in this way, with all its projections as answers.

**Nothing can be left out.** For each of the ten properties there is a ranking that has the other nine, with three states that exclude one another, but does not come from a complex Hilbert space. In each case one takes the Born ranking for all projections in three dimensions and [changes one thing](../README.md#nothing-can-be-left-out).

**The trips have to lead back.** (d) does not say what comes after *QQ*′. That nothing possible does is a result, and it rests on (2), where the rows lead *a* back to *a*. If (2) only asked that they are possible in *a*, there would be a ranking with all the rest in which a sequence is not possible and a longer one is (`return_needed`). Then (d) would have to say *whatever follows* (`whatever_follows`).

## How the proof goes

Here it is in outline. The folder [`Proofs`](Proofs/README.md) has it in full.

**1. States.** In the state *x* the yes to *x* is certain. By (h), with *Q* = *x*, it stays certain after itself, so by (g) it leads back to *x*, and it ties with ∅. Its no is not possible, by (d). Now let *Q* be any answer. If *Q* ≽ *x* in the state *x*, then *x*′ ≽ *Q*′ by (e), so *Q*′ is not possible either, and (e) once more gives *x* ≽ *Q*. So by (a) no answer is more plausible than ∅. In the same way one sees that *Q* is certain exactly if *Q*′ is not possible, and by (h) it then leads back to *x*. And if *Q* leads from *x* to *y*, then *Q* ∼ *Qy* ∼ *y* in the state *x*, by (h). So a sequence of answers can be read as a sequence of states.

**2. What is not possible stays so.** (d) does not say this. Suppose that *x* excludes *y*. Then *y*′ is certain in *x*, so *x* ∼ *y*′*x* in the state *y*, by (h), and *y*′ is not possible there. So either *y* excludes *x* as well, or a sequence is possible although its beginning is not. To rule this out takes (2). Call a state *firm* if it excludes every state that excludes it. If a state *x* does not exclude another state *t*, then what the no to *t* leaves of *x* is firm exactly if *t* is. Now *y*′*z*′*b*′ leads back to *a*, so *a* excludes *b*. A third state is between them, so both are firm. Since the order of *y*′ and *z*′ matters, some state other than *a* excludes *b* and not *a*, or the same holds with *a* and *b* exchanged. Take the one case. Then every state that *a* does not exclude is firm, and by (e) every state that it excludes also excludes it. This carries over from *a* to the states that it does not exclude, from these to others, and so on. In the set of all these states exclusion is mutual, and they and the states outside exclude one another. A sequence whose beginning is not possible does not lead into this set, nor out of it. So the state at the start is in it, and what is not possible stays so. Then a further answer never makes a sequence more plausible, and exclusion is mutual.

**3. What follows makes no difference.** This comes from (f), as in Hölder’s theorem on ordered groups. Let *u* be a round trip from *x* that is less plausible than ∅. If *um* ≽ *m* for some possible *m*, then *u*ⁿ ≽ *u*ⁿ*m* ≽ *m* for all *n*. But by (f) *m* ≽ *u*ⁿ for some *n*, and *u*ⁿ⁺¹ is less plausible than *u*ⁿ. So *um* is always less plausible than *m*. If now *uv* were more plausible than *vu* for a second round trip *v*, then (*uv*)ⁿ*u* ≽ (*vu*)ⁿ for some *n*, by (f). But (*uv*)ⁿ*u* is the same sequence as *u*(*vu*)ⁿ, and this is less plausible than (*vu*)ⁿ. So round trips can be exchanged, up to ties, and an advantage at one end of a way is an advantage at the other.

**4. Three states that exclude one another.** Let *V* be the set of the states between *a* and *b*. The state *x* of (2) is not in it, since a round trip leads every state of *V* to *a*. Suppose that *x* does not exclude *b*, and let *x*₁ be what the no to *b* leaves of *x*. Then *b* is between *x* and *x*₁. The no to any other state of *V* keeps *x* and *x*₁ apart, and what it leaves of *b* is again between the two. So a row of noes to states of *V* that is possible in *b* leads *x* and *x*₁ to different states. But a no put twice in a row counts once, and if one takes *b*′*b*′*b*′ for *u*′*v*′*b*′ in (j), or *z*′*b*′*b*′ if *y* = *b*, one finds such a row that leads both to the same state. So *x* excludes *b*. Now let *c* be what the no to *a* leaves of *x*. Then *a*, *b* and *c* exclude one another, and *x* is between *a* and *c*.

**5. Numbers.** By Hölder’s theorem the round trips from a state have numbers, which are multiplied if one trip follows the other. As in Paper 4, they come from numbers *p*(*x*, *y*) for the single steps, and (h) becomes the chain law for *p*. Nothing is known yet about sums. The theorem of Paper 3 leaves three cases. Either of the two numbers for a yes and its no the larger one is always 1. Then some answers would cost nothing without being certain, against step 1. Or both can be as small as you like. This contradicts (e): of the tests on one line, those with a less plausible yes than a given one have a more plausible no. Or, once the scale is changed, the two numbers add up to 1. This is the case that is left.

**6. The space.** The products of these numbers along the sequences are probabilities, and they satisfy the assumptions of Paper 5. The second one is given here only for one round trip of three noes and for one state, and it follows for all of them (`all_round_trips`). The theorem of that paper gives the complex Hilbert space, the projections, the rays and the rule of Lüders. And of two sequences with different probabilities the more probable one is the more plausible.

**7. Equal probabilities tie.** Suppose that among sequences with the same probability those that lead to *y* came before those that lead to *s*. By step 3 this does not depend on the sequences. Take a state *x* in which *y* and *s* are equally probable. By (e), what the no to *s* leaves of *x* then comes before what the no to *y* leaves of *x*. The space has room for two triples of states that exclude one another, *y*, *b*, *c* and *s*, *a*, *d*, and for three such states *x*, by which “*y* before *s*” turns into “*a* before *b*”, then into “*c* before *d*”, and then into “*s* before *y*”.

**8. No other probabilities.** From three dimensions on, a sequence can be followed by an answer whose probability is as near as you like to any given number between 0 and 1. So every sequence can be cut into nearly equal parts, and counting these parts compares any two sequences. Numbers with the same order and the same sums have to agree with *P*.

The converse is a calculation. The powers of a number below 1 tend to 0, which gives (f). Complex numbers can be exchanged, which gives (j), and they need not be real, which gives (i).

## What stays open

- **Weaker forms.** None of the ten properties can be left out. Whether one of them could be weakened any further is not known.
- **Everything else** that [the papers leave open](../../README.md#what-stays-open): time, why a question gets the answer that it gets, and where the rule about round trips comes from.

## Earlier work

Orders on the events of a given Hilbert space have been represented by states, by [Ochs 1985](https://doi.org/10.1007/BFb0074487), [Mutangadura 1990](https://doi.org/10.1007/BF02156538) and [Lehrer and Shmaya 2006](https://doi.org/10.1098/rspa.2006.1672). On finite test spaces they give a probability and no space, as [Fritz and Leifer 2015](https://arxiv.org/abs/1505.01151) show. Here sequences are ranked and not events, and the space comes out. The papers say more: [Paper 4](https://doi.org/10.5281/zenodo.25575390) about orders in the place of probabilities, and [Paper 5](https://doi.org/10.5281/zenodo.25580797) about other ways to quantum theory.

## The results, and where their proofs come together

### In [`Results.lean`](Results.lean)

- `space`: The premises are quantum kinematics. Proof: [`Forward`](Proofs/Forward.lean), [`Backward`](Proofs/Backward.lean)
- `born`: The rule of Born. Proof: [`Unique`](Proofs/Unique.lean)
- `states`: States are rays, and answers change them as in the rule of Lüders. Proof: [`SameStates`](Proofs/SameStates.lean)
- `unique`: The space is unique. Proof: [`Answers/Proofs/Unique`](../Answers/Proofs/Unique.lean), [`Unique`](Proofs/Unique.lean)
- `occurs`: Every space occurs. Proof: [`Answers/Proofs/Projections`](../Answers/Proofs/Projections.lean), [`Backward`](Proofs/Backward.lean)

### In [`Limits.lean`](Limits.lean)

- `minimal`: No clause can be left out. Proof: [`Limits/Orders`](Proofs/Limits/Orders.lean), [`Limits/Machines`](Proofs/Limits/Machines.lean), [`Limits/Almost`](Proofs/Limits/Almost.lean), [`Limits/Fields`](Proofs/Limits/Fields.lean)
- `return_needed`: The trips have to lead back. Proof: [`Limits/OneWay`](Proofs/Limits/OneWay.lean), [`Limits/Heights`](Proofs/Limits/Heights.lean)

### In [`Further.lean`](Further.lean)

- `further_answers`: A further answer makes no sequence more plausible. Proof: [`Cost`](Proofs/Cost.lean)
- `exclusion_mutual`: Exclusion is mutual. Proof: [`States`](Proofs/States.lean)
- `round_trips`: If `a` excludes `b`, the trip leads back to `a`. Proof: [`Exclusive`](Proofs/Exclusive.lean)
- `what_follows`: What follows makes no difference. Proof: [`RoundTrips`](Proofs/RoundTrips.lean)
- `three_states`: Three states exclude one another. Proof: [`Exclusive`](Proofs/Exclusive.lean)
- `all_round_trips`: Any two round trips can be exchanged. Proof: [`Forward`](Proofs/Forward.lean), [`Answers/Proofs/Equator`](../Answers/Proofs/Equator.lean)
- `whatever_follows`: Instead of the return one can say: whatever follows. Proof: [`Cost`](Proofs/Cost.lean)
- `one_round_trip_in_a_world`: Also with probabilities one round trip and one state are enough. Proof: [`Exclusive`](Proofs/Exclusive.lean), [`Limits/Three`](Proofs/Limits/Three.lean)
