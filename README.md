# Parking functions that commute with Foata's transformation

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Corresponding author Xiaojuan Luo (luoxj@ecust.edu.cn)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](SCOPE.md) · [Lean theorem](Formal/P53.lean)

For any ordered pair of permutations, prescribe the spaces taken by the cars and the stable ranks of their preferences. Theorem 1 of the paper gives all commuting parking functions in this layer as bounded, weakly increasing sequences with specified strict rises. The solver transforms just the two permutations.

## Version 1.1.0

Sections 4 and 5 distinguish sorted preferences from original words and give a way to visit only attainable pairs. At a fixed first outcome, try the cars one by one in rank order. The following commands test a prefix and return a witness in arrival order, or null if the prefix is impossible.

~~~sh
python3 -IB prefixes.py 1,2 2
python3 -IB prefixes.py 1,2,3,4,5 1,2,4,5,3
~~~

The witness certifies the first run. A layer can still be empty after the second run, or contain several solutions. Apply the full layer algorithm at each leaf. The paper bounds the number of leaves and makes no claim of a global speedup.

## One layer

Use Python 3.11 or later and a shell at the root of the distribution. No third-party Python packages are used.

~~~sh
python3 -IB solver.py 1,2,3 1,3,2 --generate
python3 -IB solver.py 1,2,3,4 1,4,2,3 --generate
python3 -IB solver.py 1,3,2 1,2,3
python3 -IB solver.py 1,2,3,4,5 1,4,5,2,3 --generate
~~~

Both arguments must permute 1 through n, with n positive. The first permutation gives spaces by car, the second ranks by car. The first JSON line gives the transformed permutations q and rho, rows [lower, upper, required rise from the previous row], the least word or null, and the exact count. The counts here are 0, 1, 0 and 2. Generation prints one JSON list per word, in lexicographic order of rank values. The fourth command returns 12211 and 12311. Omit --generate for counting alone. Input length is subject to operating system limits. Large counts are unquoted decimal integers. Use a reader with arbitrary precision and sufficient digit capacity. The solver formats them in chunks without changing Python's digit limit.

## Reproduce the checks

~~~sh
sha256sum -c SOURCE.sha256
python3 -IB revision_test.py
python3 -IB check.py 5
python3 -IB compare.py
python3 -IB boundary.py
~~~

The revision tests cover strict ties, overlap, prefixes and the five-to-one example. The first enumeration checks all words and all permutation pairs through n = 5, including empty layers. The second compares sets, multiplicities, order, counts and least words with the iterative implementation. Expect 15,017 pairs and totals 1, 3, 14, 88, 693. The last test uses the identity layer at n = 7153. Its 4301-digit count checks the actual command line, assuming an environment with sufficiently long arguments. Leave assertions enabled.

## Lean 4

Use Lean 4.33.1 with leanchecker, Lake, Git and the nine Git checkouts in [the lock file](Formal/lake-manifest.json). The toolchain root has bin/lean. The package directory contains mathlib and its sibling dependencies, with the compiled objects needed by the imports in their standard .lake/build/lib/lean locations. Use previously trusted builds matching the pinned commits. Set LEAN_PREFIX and PACKAGES to these two absolute paths.

~~~sh
python3 -IB verify.py fresh --packages "$PACKAGES" --toolchain "$LEAN_PREFIX"
~~~

Choose a different, unused output subdirectory for each run. The verifier checks the version, lock, dependency commits and tracked changes. It rebuilds the three project modules with one thread and warnings as errors and replays each with leanchecker. It does not build Lean or its third-party dependencies. The command records local paths in the new subdirectory. Do not distribute those raw paths. The archived reference output uses Lean 4.33.1 on Linux aarch64. Byte comparisons can also detect differences in pretty-printing.

The two expected files are reference transcripts. The verifier checks printed types or definitions and axiom reports for 228 declarations (163 theorems) against the complete transcript, checks the new target module separately and runs negative controls. The six main claims in [Targets.lean](Formal/Targets.lean) have separately prescribed target types. See the guide for scope. No external computational certificate is needed.

## Paper and rights

Run pdflatex -no-shell-escape -halt-on-error paper.tex twice in a fresh copy. The article uses standard LaTeX, AMS fonts, microtype, xcolor, geometry, fancyhdr, booktabs and hyperref. Code is licensed under [Apache 2.0](LICENSE). The article remains copyright of the authors. The code license does not license the article or third-party dependencies.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code, including the Lean formalization, and with drafting and checking the exposition. Xiaojuan Luo supervised the research direction.
