# Files from "Quantum topology in Lean"

The folder [`Canon`](../../Canon) holds 25 files of the library [Quantum topology in Lean](https://github.com/formal-math-library/quantum-topology), Copyright 2026 Anthropic PBC, from the commit `4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf` of 23 December 2026. They are unchanged, and at the same place below `library/`. They are licensed under the Apache License 2.0: see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE), which are the library's own. None of the 25 is in the library's list of files adapted from Mathlib.

[`FILES.tsv`](FILES.tsv) gives the git blob of every file at that commit. In the folder `lean`, `git ls-tree -r HEAD Canon` gives the same blobs.

What is used: the Hilbert tensor product with the operators `leftAmp` and `rightAmp` ([`SpatialTensor.lean`](../../Canon/VonNeumann/SpatialTensor.lean)), for `Answers.noise` and `Answers.two_systems`, and the theorem on a minimal projection ([`MinimalProjection.lean`](../../Canon/Lemmas/VonNeumann/MinimalProjection.lean)), for `Answers.two_systems`. The other files are what these two need.
