# Which atom was it?

*A worked example: one photon and a row of atoms*

In the [bomb test](bomb-test.md) one thing is in the way of the photon. What if there are several, one behind the other, each of them only half in the way? Shahar Dolev and Avshalom Elitzur [worked this out in 2001](https://arxiv.org/abs/quant-ph/0102109). They found that the photon does not seem to meet the atoms one after another. The chain law gives their main result without a calculation.

**In short.** After the click, ask the atoms one by one where they are. As soon as you find one in the arm, all those that you have not asked are exactly as they were prepared, as if no photon had come by. And whichever atom you begin with, you find it in the arm in more than half of the cases.

## The experiment

The interferometer is that of the bomb test: two equal arms, and a detector D that never clicks as long as both are free. Three atoms stand one behind the other at arm 1. Each of them is in two boxes at once, one in the arm and one beside it. An atom in the arm absorbs a photon that comes this way, and an atom beside the arm lets it pass. Arm 2 is free.

<p align="center"><img src="../pictures/row-of-atoms.svg" width="560" alt="An interferometer with two arms and the detectors C and D. Three atoms stand one behind the other at arm 1, each in two boxes at once, one in the arm and one beside it. Arm 2 is free."></p>

When D clicks, something was in the way at arm 1. Open the boxes of one atom. If it is beside the arm, go on to another, until you find one in the arm.

## What the chain law says

Suppose that you begin with atom 3 and find it in the arm. It would have absorbed a photon that came this way. So only one answer is left to the question “by which arm?”, asked behind the atoms: arm 2.

> If what you find leaves only one possible answer to a question, it makes no difference whether you asked that question beforehand.

So all that you find besides comes exactly as often as if you had asked for the arm, and the answer had been “arm 2”. A photon in arm 2 meets no atom. Therefore atoms 1 and 2 are as they were prepared, for certain. This is the whole argument, and it holds for any number of atoms.

It is a strange result. On its way along arm 1 a photon would come to atoms 1 and 2 before it comes to atom 3. Yet nothing about them shows that it was ever there.

## The calculation

You can check it by hand. Three atoms with two places each have eight arrangements. By arm 2 the photon comes to D with the same amplitude for all eight. By arm 1 it gets through only if all three atoms are beside the arm, and for this arrangement the two ways cancel. So a click leaves seven arrangements with equal amplitudes. Only “all beside” is missing.

- In four of the seven, atom 3 is in the arm. In these four, atoms 1 and 2 have all their four arrangements, with equal amplitudes. This is how they were prepared, as the chain law says.
- In the other three, atom 3 is beside the arm. Atoms 1 and 2 then have three arrangements left, and again only “all beside” is missing. So the same begins anew with two atoms.

| You ask an atom | and find it in the arm in |
|---|:-:|
| to begin with | 4 of 7 cases |
| after one that was beside | 2 of 7 cases |
| after two that were beside | 1 of 7 cases |

These numbers are the same in whatever order you ask. Where an atom stands in the row does not count. What counts is when you ask it.

## Was it settled before you asked?

Perhaps one of the atoms was in the way all the time, and you only find out which? You can begin with any of them, and so each of the three would have been the one in 4 of 7 cases. Together this makes 12/7, which is more than one.

Or perhaps several atoms were in the way, and each was really in one of its boxes? Then the others would not be as they were prepared. If you brought their boxes together again and asked whether they have changed, the answer would be yes in half of the cases. It never is.

With more atoms it gets worse. With *n* atoms, the one that you begin with is found in the arm in 2ⁿ⁻¹ of 2ⁿ − 1 cases, which is always more than half. For ten atoms these shares add up to more than five.

## What to take from it

You can also ask for the arm directly: block arm 1 behind the atoms. Then a click at D always means arm 2, and every atom is as it was prepared, every time. For the atoms that you have not asked, finding one atom in the arm is as good as this block. That is the chain law once more: a finding that leaves only one answer is as good as the question itself.

With an atom at each arm in the place of the row you get the [quantum liar](quantum-liar.md).

[All worked examples](README.md) · [Back to the main page](../README.md)
