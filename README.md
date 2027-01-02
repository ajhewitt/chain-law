# THE CHAIN LAW

*How much of quantum theory can be recovered from comparisons alone?*

Suppose all you know of a system is which of any two sequences of yes-or-no answers is more plausible, or whether they are equally plausible. When does this ranking determine a complex Hilbert space, the Born rule and the change of a state by an answer?

At the heart of the result is a simple principle, the [chain law](https://en.wikipedia.org/wiki/Chain_rule_%28probability%29). A state cannot remember being asked what it now knows.

This page presents [the result](#what-it-takes-in-the-end) and the [six papers](#six-papers) that lead to it. [The reconstruction](reconstruction.md) states the result exactly and says how the proof goes, and [Lean](lean/README.md) has every step.

## What question does a polarizer ask of a photon?

Hold two polarizing filters one behind the other, and turn the rear one by 90 degrees. No light gets through. Now slide a third filter between them, turned by 45 degrees, and light comes through again: a quarter of what passed the front filter. You have added an obstacle, and more light arrives.

<p align="center"><img src="pictures/filters.svg" width="560" alt="Two crossed polarizers let no light through. With a diagonal polarizer between them, a quarter of the light behind the front filter comes through."></p>

Each filter puts a question to every photon: *are you polarized along my axis?* A photon that passes has answered yes, and one that is absorbed has answered no. After a yes to “vertical?” no photon ever says yes to “horizontal?”. But ask “diagonal?” in between, and half of the photons say yes to it, and half of these go on to say yes to “horizontal?”. The question in the middle has changed what comes after it.

Nothing like this happens with a ball. You can ask where it is, how fast it moves and what colour it has, in any order, and no question changes the answer to another. In quantum theory, asking makes a difference.

## When asking makes no difference

There is an exception, and the papers are about the exception.

Is the ball in the box? Is it in the left half? If you find it in the left half, it would have made no difference to ask about the box beforehand, because the answer could only have been yes.

Now put a quantum particle in the place of the ball, in an equal superposition of three places: the left half of the box, the right half, and outside.

- **Look for it in the left half.** Asked at once, the question gets a yes with probability 1/3. If you ask “in the box?” beforehand, you get a yes with probability 2/3, and then a yes to “in the left half?” with probability 1/2. Together that is 2/3 × 1/2 = 1/3. Asking about the box made no difference.
- **Look for it in an equal superposition of “left half” and “outside”.** Asked at once, this question gets a yes with probability 2/3. If you ask “in the box?” beforehand, only 1/3 is left. This time asking made a difference.

In the second case two ways lead to the same end, one through the box and one past it, and two ways can interfere. In the other case there is only one way, and it has nothing to interfere with.

> **The chain law.** If what you find leaves only one possible answer to a question, it makes no difference whether you asked that question beforehand.

For a ball this is hardly worth saying. It is a case of the well-known [chain rule of probability](https://en.wikipedia.org/wiki/Chain_rule_%28probability%29), which shares only its name with the chain rule of calculus. In quantum theory this case is the part of ordinary probability that survives interference, and it turns out to know a great deal about the rest.

## What the textbook takes for granted

John von Neumann gave quantum mechanics its mathematical form in a book of 1932, and textbooks still follow him. In short:

| The textbook says | What is packed into it | In these papers |
|---|---|---|
| A state is a direction in a complex Hilbert space. | There are amplitudes, they are complex numbers, and they can be added. | a theorem |
| A yes-or-no question is a projection onto a subspace. | Which questions there are, and which can be asked together. | a theorem |
| The probability of a yes is the squared length of the projection. | Probabilities are squares, and those of exclusive answers add up. | a theorem |
| After a yes, the state points along the projection. | What a question changes for all that follows. | a theorem |
| Two systems together have the tensor product of their spaces. | What a second system is. | a theorem in part |
| While nothing is asked, a unitary map turns the state. | What time does. | not treated |

These six sentences cover atoms and molecules, lasers and transistors, superconductors and quantum computers, and in nearly a century no experiment has contradicted them. But nobody would guess them, and nobody has ever seen a vector in a complex Hilbert space. What one sees are questions, answers, and how often each answer comes.

Von Neumann had doubts himself. Three years after the book he wrote to Garrett Birkhoff: “I do not believe absolutely in Hilbert space any more” ([letter of 13 November 1935](https://doi.org/10.1090/hmath/027), p. 59). A year later the two published [*The logic of quantum mechanics*](https://doi.org/10.2307/1968621). In 1937 he wrote down rules for a table of probabilities between propositions, with no Hilbert space behind it; that manuscript appeared only in [1981](https://doi.org/10.1090/memo/0252). The papers here take up such tables again, with one rule that his did not have: the chain law.

## Other places to begin

Many have looked for a better beginning. Each school has to put something in, and often it is something that another one gets out.

| Where it begins | Some of the work | What has to be put in | What comes out |
|---|---|---|---|
| Quantities that can be measured | [Jordan, von Neumann and Wigner 1934](https://doi.org/10.2307/1968117) | Any two quantities have a sum, even if they cannot be measured together; finite dimension | Real, complex and quaternionic matrices, the so-called spin factors, and one exception with octonions |
| Statements and their logic | [Birkhoff and von Neumann 1936](https://doi.org/10.2307/1968621); Piron 1964 and Solèr 1995, both in [Holland’s survey](https://doi.org/10.1090/S0273-0979-1995-00593-8) | Any two statements have an “and” and an “or”, even if they cannot be tested together | A space with an inner product; with an infinite set of exclusive states, only real, complex or quaternionic Hilbert space |
| The Hilbert space itself | [Gleason 1957](https://doi.org/10.1512/iumj.1957.6.56050) | The space, and that probabilities of exclusive answers add up | The rule for the probabilities, from three dimensions on |
| The set of all states | [Araki 1980](https://doi.org/10.1007/BF01962588); [Alfsen and Shultz 2003](https://doi.org/10.1007/978-1-4612-0019-2) | Mixtures of states, and a projection of the whole set for every question | The sets of states of quantum theory |
| Information and circuits | [Hardy 2001](https://arxiv.org/abs/quant-ph/0101012); [Chiribella, D’Ariano and Perinotti 2011](https://doi.org/10.1103/PhysRevA.84.012311); [Masanes and Müller 2011](https://doi.org/10.1088/1367-2630/13/6/063001) | Several systems side by side, reversible transformations, finite dimension | Complex quantum theory in finite dimension |
| Questions in a row | these papers; in other ways [Goyal, Knuth and Skilling 2010](https://doi.org/10.1103/PhysRevA.81.022109) and [van de Wetering 2019](https://doi.org/10.1063/1.5093504) | The chain law, a question of its own for every state, and a rule about order | Complex Hilbert space, finite or infinite, from three dimensions on |

## Six papers

Paper 0 asks where the chain law comes from. Papers 1 to 5 begin with it. Each of them takes away something that is usually given, and asks what the chain law leaves. At the end stands the **result**, [a theorem in which every condition is needed](#what-it-takes-in-the-end).

<p align="center"><img src="pictures/papers.svg" width="640" alt="The six papers and their result as a diagram. Paper 0 stands at the left and gives the chain law to Papers 1 and 2. Paper 2 needs theorems of Paper 1, and Paper 3 needs one of Paper 2. Ideas go on with new proofs from 1 to 3 and 4, from 2 to 5, and from 3 to 4 and 5. The result stands at the right and needs theorems of Papers 3, 4 and 5."></p>

**0. Without the chain law.** Here states can be mixed, and every pure state has a filter, as every polarization has a polarizer. Suppose that *x* passes the filter for *y* with the same probability as *y* the filter for *x*, whatever the two pure states are. Then what a filter leaves of a pure state is always pure, and the chain law follows. What remains are the states of quantum theory and of its few relatives. The converse holds, too, unless a separate part of the system has only two exclusive states: the chain law makes the two probabilities the same. The proof takes this step from Paper 5.<br>
*Filters leave pure states pure*: [PDF](https://github.com/ajhewitt/chain-law-pure/blob/main/chain_law_pure_states.pdf), [repository](https://github.com/ajhewitt/chain-law-pure), [doi:10.5281/zenodo.25702842](https://doi.org/10.5281/zenodo.25702842); closes [\[1\]](questions.md#q1) [\[2\]](questions.md#q2) [\[3\]](questions.md#q3) [\[4\]](questions.md#q4)

**1. Without a number system.** The space has an inner product, but nobody says which numbers it is built on. Only the real numbers, the complex numbers and the quaternions remain, or parts of them such as the fractions, and the probabilities have to follow the Born rule.<br>
*Transition probabilities with the chain law fix the scalars of a Hermitian space*: [PDF](https://github.com/ajhewitt/chain-law-hermitian/blob/main/chain_law_hermitian_spaces.pdf), [repository](https://github.com/ajhewitt/chain-law-hermitian), [doi:10.5281/zenodo.25033266](https://doi.org/10.5281/zenodo.25033266); closes [\[5\]](questions.md#q5) [\[6\]](questions.md#q6) [\[7\]](questions.md#q7)

**2. Without coordinates.** In three dimensions there are geometries without any good system of coordinates. Only four kinds of planes remain, the real, complex, quaternionic and octonionic ones, or parts of them.<br>
*Transition probabilities on orthocomplemented projective planes*: [PDF](https://github.com/ajhewitt/chain-law-planes/blob/main/chain_law_projective_planes.pdf), [repository](https://github.com/ajhewitt/chain-law-planes), [doi:10.5281/zenodo.25033319](https://doi.org/10.5281/zenodo.25033319); closes [\[8\]](questions.md#q8)

**3. Without sums.** Nobody says that the probabilities of exclusive answers add up. Exactly three cases remain, each for a whole plane at once. The larger of the two counts alone; or they add up once the scale is changed, and the plane is one of the four kinds above; or both can be as small as you like.<br>
*A trichotomy for the chain law on orthocomplemented projective planes*: [PDF](https://github.com/ajhewitt/chain-law-trichotomy/blob/main/chain_law_trichotomy.pdf), [repository](https://github.com/ajhewitt/chain-law-trichotomy), [doi:10.5281/zenodo.25506379](https://doi.org/10.5281/zenodo.25506379)

**4. Without numbers.** In the place of probabilities there is only a ranking: which of two sequences of tests is the more plausible? On a Hilbert space two rules give the order of the Born rule, and a third leaves no other ranking. From four dimensions on, the space need not be given either. It comes out, and so do the amplitudes.<br>
*The Born rule without probabilities*: [PDF](https://github.com/ajhewitt/chain-law-born/blob/main/chain_law_born_rule.pdf), [repository](https://github.com/ajhewitt/chain-law-born), [doi:10.5281/zenodo.25575390](https://doi.org/10.5281/zenodo.25575390)

**5. Without a space.** Given are the probabilities of sequences of answers, and nothing else. States, superpositions, amplitudes, the Born rule and the change of a state by an answer all come out.<br>
*Quantum kinematics from sequences of answers*: [PDF](https://github.com/ajhewitt/chain-law-kinematics/blob/main/chain_law_kinematics.pdf), [repository](https://github.com/ajhewitt/chain-law-kinematics), [doi:10.5281/zenodo.25580797](https://doi.org/10.5281/zenodo.25580797)

## What it takes in the end

Each paper takes something away. How far can this go? In the end there are only questions, their answers, and a ranking: of two sequences of answers, which is the more plausible? Only sequences that end with the same answer have to be comparable, and it follows that any two are. No probability is given, no state and no space. Four plain conditions go with the ranking. A question put again at once gets the same answer. The more plausible a yes, the less plausible its no. An advantage adds up when it is repeated. And every state has a question of its own, so you can always ask whether you are back. Then there are two assumptions.

1. **A state cannot remember being asked what it now knows.** Asking beforehand what a state settles makes no difference to finding it.\*
2. **A round trip can remember which way it went.** Its direction is the same for every state.†

\* *This is the [chain law](#when-asking-makes-no-difference).*<br>
† *Real numbers have no direction, [quaternions have too many](examples/round-trip.md#why-nothing-beyond-the-complex-numbers).*

> **The result.** Every such ranking comes from quantum theory. Out come a complex Hilbert space of three or more dimensions, the states as directions in it, the questions as projections, the change that an answer makes, and the Born rule. Nothing else fits, and none of the conditions can be left out: without any one of them something else is possible as well.

So four of the six sentences of [the textbook](#what-the-textbook-takes-for-granted) are results, and not even a probability has to be given for them. Answers need not lead to every direction in this space, but they come as close to each as you like. The converse holds, too: on every such space the Born rule gives a ranking of this kind. [The reconstruction](reconstruction.md) has the exact words, for each condition an example that has all the others, and the proof in outline. A computer has checked every step of [the proof](lean/README.md), and there is a signed [certificate](lean/certificate/certificate.txt) for this.

What is a round trip? Send vertically polarized light into the two arms of an interferometer. In one arm, let it pass a polarizer for diagonal light, then one for circular light, and then one for vertical light. It has made a round trip: its polarization is what it was. But it is weaker, and its phase against the other arm has shifted by 45 degrees. Exchange the diagonal and the circular polarizer, and the phase shifts by 45 degrees the other way. So the trip remembers which way it went.

How can you tell which way it went? Send the light in the other arm on such a trip, too. If both trips go the same way round, the two phases shift alike, and the light comes back as it was, only weaker. If they go opposite ways, the phases are 90 degrees apart, and less of the light is found as it was. This is so however the light is divided between the arms. And it is what (2) says: finding a state again is more plausible if two parts of it went round the same way than if they went opposite ways, whatever the state. A [worked example](examples/round-trip.md) has the numbers.

What a round trip cannot remember is *when* it went. Whether it went before or after another one makes no difference. Here this comes out. Paper 5 begins with probabilities and assumes it, as a part of (2). Its proof says what the space is made of:

- **Its vectors are changes.** Each records what it changes to put a question.
- **The imaginary unit is a difference in order.** Up to a factor, it is the difference between the two orders of two questions in a round trip.
- **Nothing stands alone.** A qubit by itself has no law, and its probabilities could be almost anything. One question about something else, which can be asked before or after those about the qubit with the same result, is enough to give it the rule cos²(θ/2).

## What stays open

- **Time.** The papers say nothing about what happens while no question is asked.
- **Why this answer?** Why a question gets the answer that it gets remains as open as before. Paper 5 only notes a price: whatever tells you the answer to an open question beforehand costs something that was certain.
- **Ideal questions.** That every state has a question of its own is an idealization.
- **Order.** The chain law can be traced to something simpler: for states that can be mixed in Paper 0, and for one half of a maximally entangled pair in Paper 5. The assumption about round trips would follow if what one such trip does in one arm could be made up for in the other, by the same means for every state. [Garner, Müller and Dahlsten 2017](https://doi.org/10.1098/rspa.2017.0596) assume this for every change of phase, and exclude the quaternions with it. Why it should be so is open.
- **Weaker conditions.** None of the conditions for the result can be left out. How far they can be weakened is not known.
- **No new predictions.** The papers ask where the rules come from. They do not change them.

## Reading on

- *You know quantum mechanics from a course:* begin with the introduction and the conclusion of Paper 5, then read the introduction of Paper 4.
- *You want to see it at work:* go through a [worked example](examples/README.md).
- *You like geometry:* begin with Paper 2, then read Papers 1 and 3.
- *You think of states as the points of a convex set:* begin with Paper 0.
- *You come from QBism:* read [what *q* counts, and when it is 2](applications/urgleichung.md); closes [\[9\]](questions.md#q9) [\[10\]](questions.md#q10).
- *You ask whether the state is real or only knowledge:* read [whether something is hidden behind it](applications/hidden-states.md); closes [\[11\]](questions.md#q11) [\[12\]](questions.md#q12).
- *You want to know exactly what goes in and what comes out:* read [the reconstruction](reconstruction.md).
- *You want to know what is settled here:* the page of [closed questions](questions.md) says who asked them, and where the answers are. The numbers behind the word “closes” lead there.
- *You want to check the proof:* [the proof in Lean](lean/README.md) has every step, and a computer has checked it. The folder has the main results of the papers, too, of Paper 0 those in finite dimension. The proofs on the pages of applications are not in it.
- *You want to check a formula or an example:* every repository has a folder `anc` with scripts for this.

## Citing and licence

The papers are preprints. Please cite them; the DOIs above always lead to the current versions. For the result at the end, for the theorems on the pages of applications, and for the proofs in Lean, please cite this repository. All versions are archived on Zenodo, and [doi:10.5281/zenodo.25723172](https://doi.org/10.5281/zenodo.25723172) always leads to the current one. These pages and their pictures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), like the papers. The Lean files in the folder `lean` are licensed under the [Apache License 2.0](lean/LICENSE). Claude (Anthropic) was used throughout this work, as each paper says, and also for these pages; a few ideas began with ChatGPT (OpenAI). The author is responsible for the content.

Alastair Hewitt, antÉ – Institute for Research in Anticipatory Systems, ORCID [0009-0005-0373-993X](https://orcid.org/0009-0005-0373-993X)
