# Can you find a bomb without touching it?

*A worked example: a question that gets a no*

Some bombs go off at the touch of a single photon. Others are duds: the trigger is missing, and a photon passes as if nothing were there. Can you pick out a bomb that works without setting it off? With a ball in the place of the photon you could not. Either the ball hits the trigger, or it goes past, and then you have learned nothing. In 1993 Avshalom Elitzur and Lev Vaidman [found a way](https://doi.org/10.1007/BF00736012).

**In short.** A bomb that works puts a question to every photon: *are you here?* In one of four cases the answer is no, nothing explodes, and yet you can tell that the question was asked. So you know that the bomb works.

## The test

Send a single photon into an interferometer with two equal arms, set so that the two ways cancel at the detector D. It never clicks. Then put the bomb into arm 1.

<p align="center"><img src="../pictures/bomb-test.svg" width="560" alt="Two arms lead from one beam splitter to another, with the detectors C and D behind it. The bomb sits in arm 1. With a dud D never clicks."></p>

- **A dud** changes nothing. D stays dark, and every photon comes to C.
- **A bomb that works** asks each photon whether it is in arm 1. A yes is an explosion.

## The calculation

A photon takes either arm with the amplitude 1/√2. From either arm it goes on to C with the amplitude 1/√2. To D it goes with 1/√2 from arm 2 and with −1/√2 from arm 1.

| The photon ends | By arm 1 | By arm 2 | Dud | Works |
|---|:-:|:-:|:-:|:-:|
| in the explosion | | | 0 | 1/2 |
| at C | 1/2 | 1/2 | 1 | 1/4 |
| at D | −1/2 | 1/2 | 0 | 1/4 |

With a dud nobody asks. Add the two amplitudes and square the sum: for C this gives (1/2 + 1/2)² = 1, and for D it gives 0. With a bomb that works, the way by arm 1 ends in the explosion. Only the way by arm 2 is left, and (1/2)² = 1/4 for each detector.

So a click at D leaves no doubt. With a dud it never comes. The bomb works, and it has not gone off. A click at C tells you nothing, and you can send another photon.

## What made the difference?

Nothing touched the bomb. It asked whether the photon was in arm 1, and the answer was no. For a ball, a no changes nothing. Here it does, because before the question the photon was neither in arm 1 nor in arm 2. The no took away one of two ways, and with it the balance that kept D dark.

The [chain law](../README.md#when-asking-makes-no-difference) says where a question can do this and where it cannot:

> If what you find leaves only one possible answer to a question, it makes no difference whether you asked that question beforehand.

What you find is a click at D, and there are ways to D by both arms. So both answers are possible, and asking may make a difference. If only arm 2 led to D, asking would make none, and D could tell you nothing about the bomb.

## How much can a no tell?

Make the arms unequal: let a photon take arm 1 with probability *q* and arm 2 with probability *p* = 1 − *q*, and set D dark again. For a bomb that works, the calculation now gives:

| Explosion | Click at C | Click at D |
|:-:|:-:|:-:|
| *q* | *p*² | *p* · *q* |

The chance to find the bomb is the product of the probabilities of the two answers. This product measures in general how much a question changes. In [Paper 5](../README.md#five-papers) it is the square of the length of a vector, and the Hilbert space is built from such vectors. It is zero as soon as one of the answers is certain.

With a small *q* you risk little, but you also find little. For every *q* explosions there are *p* · *q* finds. So with this test you never save more than half of the bombs that work.

There is a better way: ask often, with a small risk each time. Let the photon pass from arm 2 to arm 1 little by little, in 20 equal steps, so that with a dud it is certain to be in arm 1 at the end. A bomb that works asks at every step. It nearly always gets a no, and every no puts the photon back into arm 2. After 20 steps the bomb has exploded in 12 of 100 cases. In the other 88 the photon is still in arm 2, which tells you that the bomb works. With more steps the risk becomes as small as you like. This is the quantum Zeno effect: what is asked again and again stays as it is.

Paul Kwiat and co-workers showed the idea [with single photons in 1995](https://doi.org/10.1103/PhysRevLett.74.4763), with an ordinary object in the place of the bomb. In 1999 they [passed the limit of one half](https://doi.org/10.1103/PhysRevLett.83.4725) by asking repeatedly.

## What to take from it

A question can make a difference even if the answer is no and nothing else happens. What could have happened, and did not, shows in what you find.

Now put an atom in the place of the bomb, half in the way and half beside it. Several atoms in a row lead to the question [which atom it was](row-of-atoms.md), and one atom at each arm to the [quantum liar](quantum-liar.md).

[All worked examples](README.md) · [Back to the main page](../README.md)
