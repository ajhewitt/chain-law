# Which way did the photon come?

*A worked example: the chain law and the quantum liar*

In 2005 Avshalom Elitzur and Shahar Dolev described [an experiment](https://doi.org/10.1007/3-540-26669-0_17) whose result seems to deny how it came about. They called it the quantum liar and compared it with the sentence “This sentence has never been written.” What can be said about the photon in this experiment, once it has been detected? The [chain law](../README.md#when-asking-makes-no-difference) gives an exact answer. If you have not met the [bomb test](bomb-test.md), begin there; it is simpler.

**In short.** After the same click you can choose between two tests. In three of four cases one of them tells you that the photon came by arm 2. In three of four cases the other tells you that it came by arm 1. Each is exact, and they do not fit into one story.

## The experiment

A photon can reach a beam splitter by two arms, set so that the two ways cancel at the detector D. It never clicks. Now put an atom at each arm, and put it in two boxes at once: one box lies in the arm, the other beside it. An atom in the arm absorbs a photon that comes this way. An atom beside the arm lets it pass.

<p align="center"><img src="../pictures/quantum-liar.svg" width="560" alt="Two arms lead from one beam splitter to another, with the detectors C and D behind it. At each arm there is an atom in two boxes at once, one box in the arm and one beside it. Without the atoms D never clicks."></p>

With the atoms in place the two ways no longer cancel, and D clicks for one photon in eight. After the click you can put one of two questions to each atom.

- **Where is it?** Open its boxes and look.
- **Has it changed?** Bring its boxes together again and check whether it is still as it was prepared.

## What the atoms can tell

A photon that comes to the detector by arm 1 leaves traces. Atom 1 is beside its arm, or it would have absorbed the photon. Atom 2 is as it was prepared, because the photon never met it. **Test A** looks for these traces: ask atom 1 where it is, and atom 2 whether it has changed. If you find anything else, the photon cannot have come by arm 1.

This is how a detective thinks, and with a ball nobody would object. But nobody has asked for the arm, and in quantum theory asking makes a difference. So what is the conclusion worth? The chain law says it:

> If what you find leaves only one possible answer to a question, it makes no difference whether you asked that question beforehand.

The question here is “by which arm?”, asked between the atoms and the beam splitter. Suppose that your findings cannot come about by arm 1. If you ask for the arm, then the answer is “arm 2” every time you end with these findings, and you end with them exactly as often as if you had not asked. In this sense the findings *tell* arm 2. They say no more than this about a question that was not asked, and no less.

## The calculation

Write the atom as it was prepared as (in + beside)/√2. If it has changed, it is (in − beside)/√2. The two ways reach D with opposite signs. So each finding of test A has two amplitudes, one by arm 1 and one by arm 2. The table gives them in units of 1/√32, so that their squares count clicks among 32 photons. Beside them it gives the number of clicks if the arm is not asked, and if it is asked.

| Atom 1, atom 2 | By arm 1 | By arm 2 | Not asked | Asked | Tells |
|---|:-:|:-:|:-:|:-:|---|
| in, unchanged | 0 | −1 | 1 | 0 + 1 | arm 2 |
| in, changed | 0 | 1 | 1 | 0 + 1 | arm 2 |
| beside, changed | 0 | 1 | 1 | 0 + 1 | arm 2 |
| beside, unchanged | 2 | −1 | 1 | 4 + 1 | nothing |
| *all clicks* | | | *4* | *8* | |

If the arm is not asked, add the two amplitudes and square the sum. In the fourth row this gives (2 − 1)² = 1. If the arm is asked, square each amplitude and add the squares, which gives 4 + 1 = 5. Where one of the two amplitudes is zero, both rules give the same number. This is the chain law at work.

The fourth row holds the traces of arm 1. The other three rows are “anything else”, and they make up three of the four clicks. So test A tells arm 2 in three of four cases.

## Two tests of the same click

**Test B** looks for the traces of arm 2: atom 2 beside its arm, and atom 1 as it was prepared. Everything is the same with the arms exchanged, so test B tells arm 1 in three of four cases.

You can choose between the tests long after the click. Suppose now three things:

1. In every run with a click, the photon came by one of the two arms.
2. How often it came by which arm does not depend on what you ask after the click.
3. Whenever the findings tell an arm, the photon came by this arm.

Then at least three of four photons came by arm 2, and at least three of four by arm 1. That is impossible, so the three things do not hold together.

**A trap.** It is tempting to say more. After a click exactly one atom is in its arm. So if atom 1 is found beside its arm, then atom 2 must be in its own, and the photon came by arm 1? Look at the third row of the table: atom 1 is beside its arm, and the findings tell arm 2. That exactly one atom is in its arm is certain only if the arm is not asked. If you ask, then after half of the clicks both atoms are beside their arms. The chain law goes back one step from what you have found. It does not go back from what you would have found.

## When does this happen?

Suppose that the photon came by arm 2 and you look for the traces of arm 1. You may find them all the same, with a probability *p* that measures how much alike the traces of the two arms are. Here *p* = 1/4, as the table shows: one of the four clicks by arm 2 is in the fourth row.

In all other cases the findings tell arm 2. By the chain law you can count these cases as if the arm had been asked: they are the share 1 − *p* of the clicks by arm 2, here three of four. In the same way test B tells arm 1 in the share 1 − *p* of the clicks by arm 1. Put together:

> The two tests contradict each other exactly when asking for the arm makes the click more frequent by more than the factor 1/(1 − *p*).

Here the factor is 4/3, and asking makes the click twice as frequent.

If the two arms count the same, and the detector is as dark as the traces allow, each test tells an arm in the share (1 + *V*)/2 of the cases, where *V* = √*p*. The fainter the traces, the more they are alike, and the rarer is the click. And the closer each test comes to telling the arm every time: one of them arm 2, the other arm 1.

- **With one atom.** In [Hardy’s experiment of 1992](https://doi.org/10.1016/0375-9601%2892%2990618-V) there is an atom at one arm only. Ask where it is, and after every click you find it in its arm, which tells the other arm. Ask whether it has changed, and after half of the clicks it has, which tells its own arm.
- **With photons.** In [an experiment of 2018](https://doi.org/10.1103/PhysRevA.98.022110) the two arms were marked by the polarization of a partner photon. A test with three outcomes showed that every photon at the dark exit had a known path, half of them by each arm. For the two tests of this page one polarizer is enough. Put it in the way of the partner photon, crossed with the mark of arm 1, and every partner that passes tells arm 2. Cross it with the mark of arm 2, and every partner that passes tells arm 1. Both times the share (1 + *V*)/2 passes. Which path is known depends on how you ask for it.

## What remains of the liar

You can ask for the arm in time. Then you know it, but D clicks twice as often, and it is no longer certain that exactly one atom is in its arm. You can know the arm or have these clicks, but not both.

“This sentence has never been written” contradicts itself, because it is written and denies it. Nothing in the experiment does this. No finding tells both arms, and no run has two contrary findings. The contradiction appears when the findings of different tests are put into one story. There is a way out for each of the three things supposed above:

- Elitzur and Dolev keep the story and let later measurements rewrite it. This gives up number 2.
- In David Bohm’s theory the path is a fact, but the reading of a detector [can mislead](https://doi.org/10.1016/0375-9601%2893%2990337-Y). This gives up number 3.
- The chain law does not need number 1. It says what the findings tell about a question that was not asked, and stops there. Then there is no story to rewrite.

## Related paradoxes

Contrary statements about the past, each of them certain, are also known from the [three boxes](https://doi.org/10.1088/0305-4470/24/10/018) of Aharonov and Vaidman, from [consistent histories](https://doi.org/10.1103/PhysRevLett.78.2874), and from [an experiment with three sources of light](https://doi.org/10.1038/s41467-026-69034-7). There, three ways are divided into two in different manners, and the contrary answers belong to different questions. In the quantum liar there are two ways and one question, and only what you ask after the click is different.

An earlier paper by [Elitzur, Dolev and Zeilinger](https://doi.org/10.1142/9789812704634_0028) describes the experiment and the choice between tests that show one path and tests that show both. The chain law in the general form used here is Corollary 5 of [Paper 5](../README.md#five-papers).

[All worked examples](README.md) · [Back to the main page](../README.md)
