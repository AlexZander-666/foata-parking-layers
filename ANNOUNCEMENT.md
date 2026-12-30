# Parking functions that commute with Foata's transformation

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Version 1.1.0 · [Paper](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/paper.pdf) · [LaTeX](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/paper.tex) · [Proof guide](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/SCOPE.md) · [Reproduction instructions](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/README.md)

The words 1112 and 1211 park in the same order. They have the same sorted preferences, yet different cars prefer space 2. Stable ranks retain that information. Together with the parking outcome, they let us describe all words for which parking commutes with Foata's second fundamental transformation.

This revision gives a test on the original cars and a way to generate just the pairs of outcomes and ranks that can occur on the first run. At each leaf the second run can rule out every word or leave several choices. Counting a single greedy witness would miss that distinction. The bound on the number of leaves gives no overall running-time guarantee.

## Proofs and verification

[Lean source](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/Formal/P53.lean) · [Target types](https://github.com/AlexZander-666/foata-parking-layers/blob/167e87d16501eb9fc3b5b1adb9be279e1d7262d0/Formal/Targets.lean) · [Verification record](https://github.com/AlexZander-666/foata-parking-layers/blob/bc23fdef2422166aa8a9f205328124e1b10cb0a6/evidence/run.json) · [Build log](https://github.com/AlexZander-666/foata-parking-layers/blob/bc23fdef2422166aa8a9f205328124e1b10cb0a6/evidence/build.log) · [Kernel replay](https://github.com/AlexZander-666/foata-parking-layers/blob/bc23fdef2422166aa8a9f205328124e1b10cb0a6/evidence/kernel.log) · [Axiom audit](https://github.com/AlexZander-666/foata-parking-layers/blob/bc23fdef2422166aa8a9f205328124e1b10cb0a6/evidence/audit.log) · [Target checks](https://github.com/AlexZander-666/foata-parking-layers/blob/bc23fdef2422166aa8a9f205328124e1b10cb0a6/evidence/targets.log)

1. For every positive length and every ordered pair of permutations, the bounded stable-rank chain is equivalent in both directions to successful parking with those spaces and ranks and the Foata commutation identity. It gives unique reconstruction, a partition, generation, suffix count and greedy feasibility. `Parking53.classification` · `Checked.Full` · `foata-classification`

2. For every positive length and ordered permutation pair, the forward recurrence on the intersected rows counts exactly the words in that layer. `Parking53.forward_count` · `Checked.Count` · `foata-forward_count`

3. For every positive length, summing the forward counts over ordered permutation pairs counts the commuting parking functions without multiplicity. `Parking53.total_count` · `Checked.Total` · `foata-total_count`

4. For every positive length, given the actual outcome and stable ranks, the second-run interval test on the original cars is equivalent to commutation. The union of the sorted sets is the identity layer in sorted coordinates, exactly the nondecreasing sequences with entry r at most r. Distinct diagonal pairs share the identity sequence and decode it differently. `Parking53.coordinate_description` · `Checked.Coordinates` · `foata-coordinate_description`

5. For each first outcome and each list of cars, greedy acceptance is equivalent to being an initial segment of an attainable inverse stable ranking. It gives a completion with minimal preferences along the prefix. Each attainable pair has a unique greedy leaf. `Parking53.attainable_paths` · `Checked.Paths` · `foata-attainable_paths`

6. For every positive length n, the number of attainable pairs is at most the number of parking functions, (n+1)^(n-1), which is less than (n!)^2 for n at least two. The sum of layer counts over just the attainable pairs counts all commuting parking functions. `Parking53.attainable_counts` · `Checked.Reachable` · `foata-attainable_counts`

The first three statements carry over from version 1.0.0. The last three cover Sections 4 and 5. The circular count uses Pollak's argument as presented by Foata and Riordan. See the paper for the prior work of Celano and coauthors, jacobMschiller and Sombhatta.

The proofs use Lean 4.33.1. The Python comparisons supply no proof assumptions. The operation counts and optional backward pruning are explained in the paper.

Repository edition `github:AlexZander-666/foata-parking-layers:v1.1.0`

GitHub Release edition `github-release:AlexZander-666/foata-parking-layers:v1.1.0`

Code is distributed under Apache 2.0. The authors retain copyright in the article. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding, Lean proofs and exposition. Xiaojuan Luo supervised the research direction.
