# Why are the numbers complex?

*A worked example: a round trip of 45 degrees*

The amplitudes of quantum theory are complex numbers. Nobody has ever seen one. Is there something in an experiment that cannot be had without them? There is, and it is the order of two questions. This page works through the experiment that the [main page](../README.md#what-it-takes-in-the-end) describes in a few lines.

**In short.** Let light pass a diagonal and a circular polarizer, and then one that brings it back to where it began. Whichever of the two comes before the other, the same amount of light gets through. But its phase has shifted by 45 degrees, one way for one order and the other way for the other. Real numbers cannot do this.

## The experiment

Vertically polarized light goes into the two arms of an interferometer. In arm 1 it passes three polarizers: one for diagonal light, one for circular light, and one for vertical light. Behind the third its polarization is what it was. It has made a round trip. In arm 2 a grey filter makes the light just as weak, and a plate shifts its phase by as much as you choose.

<p align="center"><img src="../pictures/round-trip.svg" width="560" alt="An interferometer. In arm 1 there are a diagonal, a circular and a vertical polarizer, one behind the other. In arm 2 there are a grey filter and a phase plate. Behind the second beam splitter are the detectors C and D."></p>

Each polarizer asks the photon a question: *are you polarized as I am?* So the experiment is about the order of two questions, “diagonal?” and “circular?”.

## The calculation

A polarization is a pair of amplitudes, one for vertical and one for horizontal:

- vertical: (1, 0)
- diagonal: (1, 1)/√2
- circular: (1, *i*)/√2

The amplitude to get through a polarizer is the inner product of its polarization with the one that arrives. The amplitude for the round trip is the product of three of them.

| | Diagonal, then circular | Circular, then diagonal |
|---|:-:|:-:|
| from vertical | 1/√2 | 1/√2 |
| between the two | (1 − *i*)/2 | (1 + *i*)/2 |
| back to vertical | 1/√2 | 1/√2 |
| **round trip** | **(1 − *i*)/4** | **(1 + *i*)/4** |
| probability | 1/8 | 1/8 |
| phase | −45° | +45° |

Each of the three polarizers lets half of the photons through, so one in eight completes the trip, in either order. The orders differ in the phase alone.

## How to see it

In arm 1 by itself there is nothing to see. A phase shows only against something else, and this is what arm 2 is for. Set the plate so that with “diagonal, then circular” the detector D stays dark. Then exchange the two polarizers and touch nothing else. Of 16 photons that go in, this many arrive on average:

| | At C | At D |
|---|:-:|:-:|
| diagonal, then circular | 2 | 0 |
| circular, then diagonal | 1 | 1 |

A detector that was dark begins to click, only because two questions have changed places.

## All states agree

Take the filter and the plate out of arm 2, and send the light there on a round trip of its own, past the same three polarizers. Now the light in both arms is equally weak, and only one thing matters: whether the two trips go the same way round.

Let a photon go into the arms in a superposition, with probability *p* for arm 1, and ask behind the polarizers whether it is still in this superposition. The amplitude for a yes is *p* times that of the trip in arm 1 plus 1 − *p* times that of the trip in arm 2. So this is the probability:

| | Yes |
|---|:-:|
| both trips the same way round | 1/8 |
| opposite ways | (*p*² + (1 − *p*)²)/8 |

If the trips go opposite ways, their phases are 90 degrees apart, and the two parts do not interfere. For a photon that is equally in both arms only 1/16 is left. The same way round has the greater probability for every *p* between 0 and 1, and whatever the phase between the arms. So all these states agree which way the light in arm 1 went. This is the [second assumption](../README.md#what-it-takes-in-the-end).

In its [exact words](../reconstruction.md#what-goes-in) the answers are noes, because each part of the photon has to pass the questions that are meant for the other. And the two trips share a state, so that three states are enough. Take three states *a*, *b* and *c* that exclude one another, and halfway states between them:

- *y* = (*a* + *b*)/√2 and *z* = (*a* + *ib*)/√2,
- *s* = (*b* + *c*)/√2 and *t* = (*b* − *ic*)/√2.

After the noes to *y*, *z*, *b*, *s* and *t* every superposition of *a* and *c* is found again with probability 1/8. If the noes to *y* and *z* change places, it is (*p*² + (1 − *p*)²)/8, where *p* is the probability of *a*.

## Where the real numbers fail

With real amplitudes each step would be the same forwards and backwards: from diagonal to circular the amplitude would be the one from circular to diagonal. Both products would then have the same three factors. So the exchange could change nothing, and D would stay dark. You can try this with polarizers for linear light, whose amplitudes are real. Turn the two as you like: as long as the light comes back to where it began, their order does not matter.

The words “back to where it began” are needed. If the light ends with another polarization than it had, the order of two questions can matter with real numbers too. And it does not help to write each complex number as a pair of real ones. That is the same thing in another notation.

## Where the 45 degrees come from

Every polarization is a point on a sphere. Vertical, diagonal and circular light are the corners of a triangle that covers an eighth of it, and the round trip runs once around this triangle.

<p align="center"><img src="../pictures/round-trip-sphere.svg" width="380" alt="The sphere of polarizations. The points for vertical, diagonal and circular light are the corners of a triangle that covers an eighth of the sphere. Arrows run around it."></p>

The phase is half the area of the triangle. The angles of a flat triangle add up to 180 degrees. On a sphere they add up to more, and the excess measures the area. This triangle has three right angles, 270 degrees together, so the excess is 90. Half of it is 45. Shivaramakrishnan Pancharatnam [found the rule in 1956](https://doi.org/10.1007/BF03046050). If you run around the triangle the other way, the sign changes. With linear polarizers alone all points lie on one great circle, and forwards and backwards come to the same.

## Why nothing beyond the complex numbers?

The [chain law](../README.md#when-asking-makes-no-difference) and the assumption that every state can be asked for leave only a few possibilities from three dimensions on: real numbers, complex numbers, quaternions, and in exactly three dimensions also octonions. The [second assumption](../README.md#what-it-takes-in-the-end) leaves only one of them. What matters is in how many directions a phase can shift. Real numbers have none, so a round trip cannot remember which way it went. Complex numbers have one and its opposite, and two trips that go the same way do so for every state. Quaternions and octonions have many. How two of these directions compare depends on the state: the same way for one state is the opposite way for another.

Then it also follows that any two round trips can be exchanged, because a product of two complex numbers does not depend on their order. With quaternions no round trip of this kind can be exchanged with every other.

Is it so in nature? Asher Peres [proposed a test in 1979](https://doi.org/10.1103/PhysRevLett.42.683). Experiments [with neutrons](https://doi.org/10.1103/PhysRevA.29.2276) and [with photons](https://doi.org/10.1038/ncomms15044) have found no effect of the order. Whether they could have found one [is disputed](https://doi.org/10.1103/PhysRevA.95.060101).

So the imaginary unit has a plain meaning. Up to a factor, *i* is the difference between the two orders: here (1 + *i*)/4 − (1 − *i*)/4 = *i*/2. This is how [Paper 5](../README.md#six-papers) finds it.

[All worked examples](README.md) · [Back to the main page](../README.md)
