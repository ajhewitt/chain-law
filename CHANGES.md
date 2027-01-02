# Changes

## Version 1.2 (in preparation)

- Assumption 2 is a new one: a round trip can remember which way it went, and its direction is the same for every state. It is a single condition and only compares sequences, so there are nine conditions in all and not ten.
- The former assumption 2 is now a result: a round trip can remember which way it went, but not when. Two round trips of the same part of a state can always be exchanged, whatever their length: `all_round_trips`. Given the other conditions, the two assumptions come to the same. For probabilities, this is `Answers.all_agree`.
- The new assumption names three states that exclude one another. In version 1.1 they were a result.
- It would be enough that some state can tell which way the trip went and that none disagrees: `none_disagrees`. With real numbers no state can tell, and with quaternions the states disagree: `other_numbers`.
- Each of the two assumptions is now one condition. That every state has a question of its own was counted with assumption 1. Now it is one of the seven conditions for the ranking.
- Assumption 1 has one word more: a state cannot remember being asked what it *now* knows. The question comes before, and the state that is found knows the answer.
- Three conditions for the ranking ask for less. What they no longer say is now a result.
  - Only sequences that end with the same answer have to be comparable. It follows that any two are: `all_compared`.
  - If a question is put twice in a row and gets two different answers, the sequence is impossible. That nothing possible comes after it was part of the condition.
  - An advantage of one round trip over another, repeated often enough, has to pay for one more of the same. It follows that it makes up for any loss: `makes_up`. The argument is in the outline of the proof.
- The worked example on round trips shows how every state can tell which way one went.
- The main page has a new opening.
- The theorem in words, with the nine examples and the outline of its proof, has a page of its own, `reconstruction.md`. It says what is given, what is assumed and what is outside. It comes after the main page, and the pages of the folder `lean` come after it. The applications have a page that lists them. The menu follows this order.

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
