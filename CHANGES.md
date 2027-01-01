# Changes

## Version 1.2 (in preparation)

- The condition on repeated questions asks for less. If a question is put twice in a row and gets two different answers, the sequence is impossible. That nothing possible comes after it was part of the condition. Now it is a result.
- Assumption 2 is shorter and asks for less. It speaks only of round trips of three noes, which lead a state *a* back to *a*. That any two round trips can be exchanged, of any length and in every state, is a result: `all_round_trips`.
- The round trips have to lead back. If they only had to be possible, there would be a ranking with all the rest in which something impossible becomes possible again: `return_needed`. With the longer condition on repeated questions this cannot happen: `whatever_follows`.
- The two assumptions have the same words everywhere: a state cannot remember being asked what it knows; a round trip can remember which way it went, but not when.
- The main page has a new opening.
- The theorem in words, with the ten examples and the outline of its proof, has a page of its own, `reconstruction.md`. It says what is given, what is assumed and what is outside. It comes after the main page, and the pages of the folder `lean` come after it. The applications have a page that lists them. The menu follows this order.

## Version 1.1 (29 December 2026)

- Assumption 2 asks for less. In version 1.0 any two round trips had to be exchangeable, in every state. Now it is enough that one round trip in which the order of the two questions matters can be exchanged with every other, in one state. That any two can be exchanged is a result: `all_round_trips`.
- In `lean/Reconstruction` the assumption no longer names a third state. Three states that exclude one another come out, by a shorter proof that does not use that an advantage adds up.
- The source of the chain law is carried over from the own state of a matched pair to a state that has a question of its own: `source_in_a_state`.
- The main page opens with the result, and the diagram of the papers shows it as a solid circle.
- The proof on settled questions: Theorem 4 holds for every probability law on the hidden states. So with infinitely many exclusive states there is no σ-finite measure with respect to which all states have densities. With finitely many, countably many hidden states are enough if settled questions may leave a trace (Theorem 6). The construction of Theorem 5 also gives a model in finite dimension.
- Closed questions: number 8 is that of Cassinelli and Lahti, whose projection postulate contains the chain law. Under the axioms of von Neumann and of Landsman the case of three exclusive states stays open.
- Closed questions: number 12 is new, a question of Montina on the number of hidden states. Number 3 is about perfect systems, for which the answer is yes, and it names the earlier work on power cones. Number 9 says that the condition of 2017 is not enough if it is asked of one set of states.
- The page on *q* says what Fuchs, Stacey and Weiss have on this number, and that the condition of 2017 on smaller qplexes has other solutions if it is asked only of finitely many sets of states. This is shown on the page of the proof, in Remark 1.
- The main page names earlier work on the rule about round trips, by Garner, Müller and Dahlsten.
- The pages have the address [chainlaw.ante.institute](https://chainlaw.ante.institute/).
- The main page says that the ranking compares any two sequences, that the papers are preprints, and which proofs are not in Lean.
- The library in Lean has a [certificate](lean/certificate/certificate.txt). A machine of GitHub builds the library from scratch, checks it with two programs and signs what came out.
- The page on Lean says how many lines there are, and names ChatGPT beside Claude.

## Version 1.0 (28 December 2026)

The version released on Zenodo, [doi:10.5281/zenodo.25723173](https://doi.org/10.5281/zenodo.25723173).

- The theorem on rankings of sequences of answers, with its proof in Lean: `lean/Reconstruction`.
- The library in Lean with the main results of the six papers: `lean`.
- The page on the chain law, worked examples and applications, among them a theorem on hidden states.
- A list of questions from the literature that are closed here: `questions.md`.
