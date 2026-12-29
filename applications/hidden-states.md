# Is something hidden behind the state?

*An application: the chain law and hidden states*

Someone has drawn a card. You know that it is a heart, and a friend knows that it is a queen. You do not know the same, and yet both of you can be right: the queen of hearts fits both. Are quantum states like that? Are they knowledge about a card that nobody can turn over?

**In short.** Not from three exclusive states on, if a question that can have only one answer makes no difference. For everything that you can find this is so. The [chain law](../README.md#when-asking-makes-no-difference) says it of a question that is put before the finding, and it is also true of one that is put after the state was prepared. Say the same of the hidden cards, and no card fits two different quantum states. Then the state is not knowledge about something hidden. Either it is itself part of what is there, or nothing is hidden.

## What a question should do to a card

You know that the card is a heart. Ask whether it is red. The answer can only be yes. You have learned nothing, and the card is what it was.

Now let the card be a *hidden state*: what a photon is really like, behind its quantum state. The quantum state only says how probable each hidden state is. A hidden state *fits* a quantum state if it can occur in it; what has the probability zero does not count. This would explain a good deal. An answer changes the quantum state, because you have learned something. And a question that can have only one answer leaves it as it is, because you have learned nothing.

You need not ask that such a question leaves every hidden state alone. In a gas at rest the molecules go on moving, and the gas remains what it is. It is enough that the *probabilities* of the hidden states remain the same. What follows from that?

## Two questions that make no difference

A photon can take three ways, *a*, *b* and *c*. Here are two states, *x* and *y*, with their amplitudes. A state is always a pure state here, not a mixture. Question 1 asks whether the photon is in the state *w*<sub>1</sub>, and question 2 whether it is in the state *w*<sub>2</sub>.

| | *a* | *b* | *c* |
|---|:-:|:-:|:-:|
| *x* | 1 | 0 | 0 |
| *y* | 1/3 | 2√2/3 | 0 |
| *w*<sub>1</sub> | 0 | −√3/2 | 1/2 |
| *w*<sub>2</sub> | 0 | √3/2 | 1/2 |
| *z*<sub>1</sub> | 1/√3 | 1/√6 | 1/√2 |
| *z*<sub>2</sub> | 1/√3 | 1/√6 | −1/√2 |

- **In the state *x*** the photon is in *a*, and both questions are about *b* and *c* alone. The answer can only be no, and the state remains *x*.
- **In the state *y*** each question gets a no with probability 1/3. After a no to question 1 the state is *z*<sub>1</sub>, and after a no to question 2 it is *z*<sub>2</sub>. These two exclude each other: 1/3 + 1/6 − 1/2 = 0.

Suppose now that some hidden state fits both *x* and *y*. Call it the queen of hearts. Let *A*<sub>1</sub> be the set of the hidden states that fit *z*<sub>1</sub>, and *A*<sub>2</sub> the set of those that fit *z*<sub>2</sub>. No hidden state is in both, because there is a question that tells *z*<sub>1</sub> from *z*<sub>2</sub> without fail.

<p align="center"><img src="../pictures/hidden-states.svg" width="440" alt="Two large areas overlap: the hidden states that fit x, and those that fit y. In the overlap there is a dot, the queen of hearts. An arrow with the number 1 leads from it to a smaller area A1 at the top, and an arrow with the number 2 to another one, A2, at the bottom. A1 and A2 have nothing in common."></p>

1. **Question 1 takes the queen into *A*<sub>1</sub>.** The answer is no, because the queen fits *x*. And because she also fits *y*, what the no leaves fits *z*<sub>1</sub>.
2. **Nothing gets out of *A*<sub>1</sub>.** In the state *z*<sub>1</sub>, too, question 1 can only have the answer no, and the state remains *z*<sub>1</sub>.
3. **So the queen was in *A*<sub>1</sub> before.** Otherwise *A*<sub>1</sub> would gain something in the state *x*, and lose nothing. It would become more probable, but question 1 makes no difference there.
4. **For the same reason she was in *A*<sub>2</sub>.** But nothing is in both. So there is no queen of hearts.

## Any two states

These two states were chosen so that two questions are enough. This works if you find *y* in the state *x* with probability 1/9 or less. For states that are closer to each other the proof takes more questions, some of which *x* settles and others *y*. They always lead to two states that exclude each other.

> **Theorem.** Let there be three or more exclusive states, and let *x* and *y* be two different pure states. Suppose that the questions that *x* settles make no difference to the probabilities of the hidden states in *x*, and those that *y* settles make none in *y*. Then no hidden state fits both *x* and *y*.

The assumption holds, for example, if a state always comes with the same probabilities for the hidden states, however it was prepared.

[The proof](settled-questions.md) is a page of its own. It also names the price if some hidden states do fit both. Then questions that *x* or *y* settles must make a difference, and finitely many of these differences add up to at least the overlap.

## What it takes

- **Hidden states that decide.** The hidden state alone says how probable each answer is, and how probable each hidden state is after it, always by the same rule. It does not depend on questions still to come.
- **Three exclusive states.** If there are only two, a state settles no question but the one that asks for it. For this case [Kochen and Specker 1967](https://doi.org/10.1512/iumj.1968.17.17004) have a model in which the hidden states are the points of a sphere, and every point fits many states.
- **Both states.** Suppose that only the questions that *x* settles make no difference. With *d* exclusive states the theorem still holds if you find *y* in the state *x* with probability 1 − 1/*d* or less. Above that it fails.
- **All questions.** One part of quantum theory, the stabilizer states and their questions, has a model for systems of odd prime dimension in which hidden states fit several states, and a question that a state settles makes no difference. By the theorem no model for all questions has both properties.
- **The assumption itself.** Without it hidden states can fit several states. [Titov 2026](https://github.com/OpenRSI-Foundation/physics-commons/issues/435) has models for this in which all questions in a row have the right probabilities. With finitely many exclusive states one model can do it for all pairs of states at once that do not exclude each other, with one fixed way to prepare each state. But there a question that a state settles does make a difference. The hidden state keeps a record of it, and no answer ever shows it. If there are finitely many exclusive states, countably many hidden states are enough without the assumption. With it they are not, from three exclusive states on.
- **Questions, not rotations.** With finitely many exclusive states it does not help to assume the same of a change that can be undone, such as a rotation. In another model of Titov no such change leaves a trace: if it takes one state to another, it does the same with their probabilities for the hidden states.

## Infinitely many exclusive states

Let every state be prepared in one fixed way. With finitely many exclusive states one model can then make any two states share hidden states, unless they exclude each other. With infinitely many, as for a particle that can be anywhere, no model can do this for all states:

> **Theorem.** Let there be infinitely many exclusive states, and let a pure state be prepared in some way. Then as close as you like to every state there is one that shares no hidden state with this preparation, however it is prepared itself.

This needs no assumption on the questions that a state settles, and single measurements with any finite number of results are enough to show it. So the hidden states of a particle cannot be points of a space with finitely many coordinates on which every quantum state is a density, as it is for a gas. But the theorem does not decide the matter. For an oscillator in one dimension there is a model in which any two states share hidden states, unless they exclude each other, if only the mean square of the energy is finite in both. So the assumption is needed here, too. [The proofs](settled-questions.md#infinite-dimension) are on the other page.

## Three ways out

1. **The state is real.** Whoever saw the hidden state would know the quantum state. Then something else has to explain why an answer changes it.
2. **There are hidden differences.** A question that can have only one answer changes what is hidden, and nothing that you find will ever tell you.
3. **Nothing is hidden.** The state is about the answers to come, and not about something behind them. The papers here need no more than this: [their result](../README.md#what-it-takes-in-the-end) is about questions and answers alone.

## What stays open

How small the hidden differences can be. The proof says how large they must be at least. Whether a model can come close to this is not known.

## Where the question comes from

[Harrigan and Spekkens 2010](https://doi.org/10.1007/s10701-009-9347-0) said precisely what it means that the quantum state is knowledge about something hidden: some hidden states fit two different quantum states. [Pusey, Barrett and Rudolph 2012](https://doi.org/10.1038/nphys2309) showed that there are none if systems that are prepared independently have independent hidden states. [Hardy 2013](https://doi.org/10.1142/S0217979213450124) assumed instead that a transformation that leaves a state as it is can be carried out so that it also leaves its hidden states as they are. If the state is knowledge, there is no reason for this, as [Leifer 2014](https://doi.org/10.12743/quanta.v3i1.22) notes in his review. At most one can ask that the probabilities remain the same. In finite dimension this does not decide the matter for changes that can be undone, as we have seen. For questions it does. The comparison with a gas is that of [Combes, Ferrie, Leifer and Pusey 2018](https://doi.org/10.1007/s40509-017-0111-4).

[Ruebeck, Lillystone and Emerson 2020](https://doi.org/10.22331/q-2020-03-16-242) asked whether questions in a row decide the matter without any further assumption. They do not, as the models of [Titov 2026](https://github.com/OpenRSI-Foundation/physics-commons/issues/435) show. The model for the stabilizer states is discussed in the paper of 2020. [Aaronson, Bouland, Chua and Lowther 2013](https://doi.org/10.1103/PhysRevA.88.032111) and Leifer asked whether it helps if the model has to be the same after every rotation. In finite dimension it does not, again by a model of Titov. In infinite dimension it does, if every state is prepared in one fixed way and a preparation that is rotated counts as the preparation of the rotated state: then no hidden state fits two states. Aaronson and his coauthors also asked what else can be said about infinite dimension. If the space is separable, there is a model in which the states of a dense set share hidden states, unless they exclude each other, but there is none for all states. For three or more exclusive states the nearest theorem is that of [Saha, Ray, Manna and Leifer 2026](https://arxiv.org/abs/2612.34376), in which a state always comes with the same probabilities, and the hidden states are followed into systems of any size. Here three exclusive states and yes-or-no questions are enough.

[The proof](settled-questions.md) · [Back to the main page](../README.md)
