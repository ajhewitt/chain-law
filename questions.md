# Closed questions

*Who left them open, what the answer is, and where to find the proof*

Each of these questions on the foundations of quantum theory was asked, or left open, in print, and is answered in the papers or on these pages. The table gives them in brief. The entries below it say where they can be read, under which conditions the answer holds, and where it is proved. The numbers are those behind the word “closes” on the [main page](README.md#six-papers).

| | Left open by | Question | Answer |
|:-:|---|---|---|
| [1](#q1) | Araki 1980 | Are filters and symmetric transition probabilities enough to get the states of quantum theory and of its few relatives? | Yes |
| [2](#q2) | Barnum and Hilgert 2019 | The same. And can a self-dual cone take the place of the symmetry? | Yes. No. |
| [3](#q3) | Barnum, Barrett, Krumm and Müller 2015 | Can the cone over a puffed-up triangle be self-dual? Are spectra unique in a perfect system? | Yes, to both |
| [4](#q4) | Niestegge 2024 | Are there more self-dual cones of a certain kind than those of the Jordan algebras? | No |
| [5](#q5) | Guz 1980 | On which numbers can the space of quantum logic be built? | With the chain law, on the real numbers, the complex numbers and the quaternions, or parts of them |
| [6](#q6) | Zhong 2015 | How are the numbers of the space related to the real ones? Are its probabilities the usual ones? | They are part of one of these three systems. Yes. |
| [7](#q7) | Cassinelli and Lahti 2016 | Do the probabilities come from the inner product? | With the projection postulate, yes |
| [8](#q8) | Cassinelli and Lahti 2016 | What about systems with exactly three exclusive states? | With the projection postulate, the same three systems of numbers and one exception, or parts of them |
| [9](#q9) | Appleby, Fuchs, Stacey and Zhu 2017 | If a qplex is made of smaller qplexes, down to qubits, is it quantum theory? | Asked of one set of states, no. Asked of every set, yes. |
| [10](#q10) | Appleby, Ericsson and Fuchs 2011 | Do four conditions on a set of probability vectors single out the quantum states? | No |
| [11](#q11) | Aaronson, Bouland, Chua and Lowther 2013 | In infinite dimension, can all pairs of states that do not exclude each other share hidden states in one model, with one law chosen for each state? | No, but in a separable space those of a dense set can |
| [12](#q12) | Montina 2010 | If there are finitely many exclusive states, are countably many hidden states enough? | Yes, for all questions in a row |

## States that can be mixed

<a name="q1"></a>**1. Araki 1980.** In [a talk in Strasbourg](https://www.numdam.org/item/RCP25_1980__28__59_0/), p. 65, Araki has two postulates for the states of a system of finite dimension: there is a filter for every face, and the transition probabilities are symmetric. He thinks it possible that they are enough. As he has neither a proof nor a counterexample, he adds a third one: what a filter leaves of a pure state is pure.<br>
*Answer.* The two are enough, and the third one follows from them. The states are those of a Euclidean Jordan algebra. A filter for every pure state will do. [Paper 0](README.md#six-papers), Theorems 1 and 2.

<a name="q2"></a>**2. Barnum and Hilgert 2019.** They call it an open question whether the state spaces with filters and symmetric transition probabilities are only those of the Jordan algebras, and it is not known, they write, whether the assumption about pure states can be dropped ([arXiv:1904.03753](https://arxiv.org/abs/1904.03753), Section 10.3.3, pp. 61 and 62). They ask the same with a self-dual cone in the place of the symmetry, and take the two to be equivalent.<br>
*Answer.* With the symmetry there are no others. With a self-dual cone there are. So the two are not equivalent. Paper 0, Theorems 1 and 2, and the example of Section 10.

<a name="q3"></a>**3. Barnum, Barrett, Krumm and Müller 2015.** If a triangle is puffed up into a third dimension, its center has two different spectra. They wish to know whether the cone over this set can be self-dual. And they ask whether spectra are unique in a perfect system, which is the same as one with filters and symmetric transition probabilities ([EPTCS 195](https://doi.org/10.4204/EPTCS.195.4), p. 49, and p. 52, Corollary 6.2 and Question 4).<br>
*Answer.* With the right thickness the cone is self-dual, and so are all its faces. It is a power cone, and in optimization such cones are known to be self-dual for a suitable inner product ([Lin, Lindstrom, Lourenço and Pong 2024](https://doi.org/10.1137/22M1542921), Section 4.1). So a perfect cone alone does not make the spectra unique. But the transition probabilities are not symmetric here, so this is not a perfect system. In a perfect system the spectra are always unique. Paper 0, Sections 10 and 11.

<a name="q4"></a>**4. Niestegge 2024.** He studies self-dual cones in which all maximal sets of orthogonal atoms have the same sum, with one further property. The Euclidean Jordan algebras give examples. Are there others, and can they be classified ([Section 7](https://doi.org/10.1098/rspa.2023.0941))?<br>
*Answer.* There are no others, and the further property is not needed. Paper 0, Corollary 11. So the classification is that of [Jordan, von Neumann and Wigner 1934](https://doi.org/10.2307/1968117).

## Spaces and planes

<a name="q5"></a>**5. Guz 1980.** The theorems of quantum logic give a space over some system of numbers. It still has to be shown, he writes, that these are the real numbers, the complex numbers or the quaternions, and the assumptions made for this so far seem to him extremely unphysical ([Ann. Inst. H. Poincaré 33](https://numdam.org/item/AIHPA_1980__33_1_63_0/), p. 64).<br>
*Answer.* If there are transition probabilities that obey the chain law, they are one of these three, or a dense part of one, such as the fractions. The rule for conditional probabilities that he takes from Pool (Section 2.5) contains the chain law. The answer holds from three dimensions on. [Paper 1](README.md#six-papers), Theorem 1; for infinite dimension Remark 3.6.

<a name="q6"></a>**6. Zhong 2015.** He takes the chain law as an axiom for symmetric transition probabilities, and gets a space over some system of numbers if there are four exclusive states. Among his “important open questions” are how these numbers are related to the real ones, and whether the probabilities are the usual ones if the space is a complex Hilbert space ([thesis](https://eprints.illc.uva.nl/id/eprint/2128/), pp. 171 and 172).<br>
*Answer.* The numbers are a dense part of the real numbers, the complex numbers or the quaternions, or all of them, and the probabilities are those of the Born rule. On a complex Hilbert space they are the usual ones. Paper 1, Theorem 1 and Remark 3.6.

<a name="q7"></a>**7. Cassinelli and Lahti 2016.** Their axioms give a space whose directions are the pure states. It is not known, they write, whether the probabilities between these states are related to the inner product ([arXiv:1508.03709](https://arxiv.org/abs/1508.03709), Section 5.2, p. 25).<br>
*Answer.* With the projection postulate, which is part of their second set of axioms, the chain law holds, and the probabilities are those of the Born rule. Without the chain law other probabilities are possible. Paper 1, Section 5 and Example 3.7.

<a name="q8"></a>**8. Three exclusive states.** The theorem that gives the coordinates of a space needs at least four exclusive states. So Cassinelli and Lahti 2016 leave out systems with three ([arXiv:1508.03709](https://arxiv.org/abs/1508.03709), Theorem 5).<br>
*Answer.* With the projection postulate, which is part of their second set of axioms, the chain law holds. What remains are the real, complex and quaternionic planes and one exception, the plane of the octonions, or parts of them. [Paper 2](README.md#six-papers), Theorems 1 and 7. The proof needs no coordinates.<br>
*Still open.* Von Neumann, in a manuscript of 1937 that was published in [1981](https://doi.org/10.1090/memo/0252), and Landsman 1997 had to leave out the same case, but their axioms do not contain the chain law. Landsman was confident that his theorem holds there, too, but did not succeed in showing it ([arXiv:quant-ph/9603005](https://arxiv.org/abs/quant-ph/9603005), Section 2, p. 11). Under his own axioms we have no answer.

## Applications

<a name="q9"></a>**9. Appleby, Fuchs, Stacey and Zhu 2017.** Take *d* mutually maximally distant pure states of a qplex, let any *d* − 1 of them define a smaller qplex, and so on down to two. They saw no way to meet this condition other than quantum theory ([arXiv:1612.03234](https://arxiv.org/abs/1612.03234), Section VII, p. 24).<br>
*Answer.* They ask this of one set of *d* states. Then there are other ways, and also for any finite number of sets, if *d* ≥ 3 and there is a SIC in dimension *d*. If the condition is asked of every set, there is none. [When any two states define a qubit](applications/any-two-states.md), Remark 1 and Theorem 1; the proof of the theorem uses Paper 0.

<a name="q10"></a>**10. Appleby, Ericsson and Fuchs 2011.** They have four conditions on a set of probability vectors, and know of no set that meets them all but that of the quantum states. They guess that the fourth one, on maximally distant states, might be crucial for getting quantum theory back ([arXiv:0910.2750](https://arxiv.org/abs/0910.2750), pp. 7, 8 and 15).<br>
*Answer.* The four are not enough. If *d* ≥ 3 and there is a SIC in dimension *d*, there are other sets that meet them. [The same page](applications/any-two-states.md#remarks), Remark 4.

<a name="q11"></a>**11. Aaronson, Bouland, Chua and Lowther 2013.** For every finite dimension they have a model for single measurements in which one law can be chosen for each state such that any two states that do not exclude each other share hidden states. What can be said about infinite dimension they left open ([Phys. Rev. A 88, 032111](https://doi.org/10.1103/PhysRevA.88.032111), Section 4).<br>
*Answer.* There is no such model for all states. For every law of a state there are other states, as close to every state as you like, that share no hidden state with it, whatever law they have. But in a separable space there is a model in which all pairs from a dense set of states share hidden states, unless they exclude each other, and it has the right probabilities for all measurements in a row. [Settled questions and hidden states](applications/settled-questions.md#infinite-dimension), Theorems 4 and 5.

<a name="q12"></a>**12. Montina 2010.** By [Hardy's theorem](https://doi.org/10.1016/j.shpsb.2003.12.001) even the smallest quantum system needs infinitely many hidden states. Montina notes that a countable set would satisfy this, and calls it a weak condition ([Phys. Lett. A 375, 1385](https://doi.org/10.1016/j.physleta.2011.02.010), introduction). In a talk he asked whether such a set is enough ([slides](https://casinoqmc.net/tti_talks/deBB_10/montina_tti2010.pdf), p. 11). Dakić, Šuvakov, Paterek and Brukner had stated that there must be at least as many hidden states as pure states ([Phys. Rev. Lett. 101, 190402](https://doi.org/10.1103/PhysRevLett.101.190402), p. 4). But the theorem that they cite for this has conditions on how the hidden states change.<br>
*Answer.* If there are finitely many exclusive states, countably many hidden states are enough, for all questions in a row. If there are infinitely many, they are not. And if no settled question leaves a trace, they are enough only for two exclusive states. [Settled questions and hidden states](applications/settled-questions.md#how-many-hidden-states), Theorem 6 and the table above it.

[Back to the main page](README.md)
