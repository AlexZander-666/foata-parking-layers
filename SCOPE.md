# From the parking algorithm to the theorem

All proof names below are in Parking53. Space, car, rank and preference labels are each shifted down by one. A word W n is a function Fin n → Fin n. A P n is a permutation of Fin n. The proof includes the harmless empty-word extension. The article and command line use n ≥ 1.

| Article | Formal meaning and evidence |
|---|---|
| §1 and (1) | park uses the minimum of choices with occupied spaces removed, returning none on failure. F folds step from the empty prefix. side tests its last letter and rotateBlocks moves each separator to the front of its block. F_perm preserves the multiset. Commutes existentially binds the first output and requires exactly its F image as the successful second output. |
| Permutations | park_length and outcome_injective turn any successful output into a permutation in commutes_iff_original. Although fp is written using rank, transformed_bijective and ofFn_fp identify it with the actual F image. |
| (2), Lemma 2 | past_perm characterizes earlier occupied spaces. In zero-based coordinates lower takes the supremum of h+1 over later occupants to the left, with empty supremum zero. park_iff, firstFree_interval and park_intervals prove both directions. |
| Lemma 3, (6) | rank_lt resolves ties by original index. rank_test and F_map justify transported for every word with its actual rank. same_car reads the original label, same_letter_same_order and rank_transformed check tie stability. |
| (3)–(5), Theorem 1 | rows intersects intervals at inverse rank and inverse transformed rank. StrictMono on lexicographic keys is equivalent to the adjacent rule by chain_weak_strict, whose injectivity hypothesis holds for the inverse permutation. rank_iff_chain recovers actual ranks before using transported. original_iff_static, static_iff_original and unique_recovery give both readings. |
| §3 | mem_gen, card_join and card_gen handle generation and distinct branches. possible_iff and feasible_iff justify choosing the minimum permissible key. number_eq_card proves the suffix count. advance_prefix, dp_eq and forward_count give (7) and its exact cardinality. unique_layer, disjoint_layers, allWords_iff and total_count justify the outer sum. |
| §4 | coordinate_description gives the original-word test, the union of sorted sets, the identity layer and an overlap family. static_1112_pi4 and encode_1211_eq_sorted1112 verify the opening example. before_five and after_five count choices on either side of the second test. |
| §5 | prefixGreedy_iff, prefixGreedy_sound and prefixGreedy_complete prove extendibility, completion by the unused cars’ upper endpoints and minimality along the prefix. prefixLeaf_unique gives the path for each attainable pair. attainable_paths collects these statements. |
| §§4–5 | circleWord_inj and circleWord_surj implement the circular count. attainable_counts bounds the leaves, compares the two search spaces for n ≥ 2 and restricts the sum to attainable pairs via reachable_sum. The bound concerns leaves, without a time comparison. |
| §6 and endpoints | singleton_run, singleton_number, permutation_commutes, all_first, no_row_no_solution, bad121, empty_121, good1211, outside1211 and singleton_1211. The layer with two words is a worked application of Theorem 1, also tested by compare.py. |

Checked.Full expands all seven clauses of classification, including the definitions of the two-run predicate and fixed-layer equivalence. Checked.Count and Checked.Total bind the forward and summed counts. Checked.Coordinates, Checked.Paths and Checked.Reachable bind the three new statements respectively. The proof file uses no external numerical witness. The kernel proofs concern mathematical algorithms. Optional backward pruning and operation bounds are paper arguments. Python implementation checks, historical attribution and novelty are outside the kernel claims.

## Single changes that invalidate tests

* For 121, reversing ties gives 231 in place of 132. At step three the first letter is incorrectly cut. Transport alone would predict 121 instead of 211. The authentic stable chain would already reject the wrong ordering. Omitting only strict rises admits the constant rank vector 111 in the empty layer.
* For 221 the true outcome 231 places car 1 in space 2. Inverting just this outcome changes that car's interval from [2,2] to [3,3].
* For 131 the transformed outcome 312 becomes 231 when inverted. In arrival order the first interval changes from [3,3] to [2,2]. In rank order the first test concerns arrival 2 and changes from [1,1] to [2,3]. The latter is the witness used in wrong_second_orientation.

These tests correspond to wrong_tie_order, wrong_weak_edges, wrong_first_orientation and wrong_second_orientation.

## Scope relative to the sources

The label argument and sufficient diagonal family are in Sombhatta, Lemma 4.4, Corollary 4.5 and Theorem 6.1. The one-run interval is the untruncated specialization of Celano et al., §4.1 (6)–(7). Their displacement limit n−1 suffices for n ≥ 2. At n = 1 the unique interval is immediate. In their notation the car permutation is the inverse outcome. A single outcome and total displacement do not decide commutation. Both 112 and 121 park as 123 with total displacement 2, yet only 112 commutes. The contribution here is the intersection on common labels together with the stable chain for every pair. We make no priority claim.
