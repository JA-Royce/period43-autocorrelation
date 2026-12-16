# How to check the classification

All commands run at the release root. Python 3.10 or newer is sufficient for the numerical calculations. The supplied transcripts used CPython 3.14.7 on macOS arm64. The project pins Lean 4.28.0. No mathlib cache, external lattice package, random seed or network lookup enters the proof. Installing a toolchain or TeX bundle can require network access.

## Two proof routes

| Claim | Short proof and numerical evidence | Formal route |
|---|---|---|
| Definition of a solution and exceptions | Equation (1) and the explicit alphabet | [Basics](../Period43/Basics.lean) defines Solution and outside |
| Root choices | Section 2, simple roots lifted modulo powers of 947 | [Spectrum](../Period43/Spectrum.lean) proves orient and compatible by finite orthogonality |
| A single translation class per realized mask | Lemma 2, trace equality | [Energy](../Period43/Energy.lean) proves transfer_norm, reject and unique |
| Necessity and sufficiency modulo 211 | Lemma 3, two positive seeds, one negative vector, determinant −211 | [Census](../Period43/Census.lean), [Verified](../Period43/Verified.lean) and [Reduction](../Period43/Reduction.lean) prove coverage, classify and the count reduction |
| Dilation, translation and canonical masks | Sections 3–4 | [Symmetry](../Period43/Symmetry.lean) and [Affine](../Period43/Affine.lean) |
| All orders of indexing, counts and equality | Table in Section 4 and the explicit extremizer | [Main file](../Period43.lean) proves enumeration, distinct, totals, affineCover, affineDistinct, minimum and equalityCase |
| Order-3788 application | Section 6 starts from the functions on the group | [Projection](../Period43/Projection.lean) and ordinary_obstruction start from the projected sums and equations |

In the main file, criterion is an equivalence for an arbitrary natural mask less than 2^21. uniqueMask excludes ambiguity for a genuine solution. oneClass handles translation. Param packages a passing mask, and entry pairs such a mask with a residue modulo 43. enumeration proves surjectivity onto the solutions, distinct proves injectivity. totals counts filtered masks and multiplies by 43. affineCover and affineDistinct give the corresponding quotient interpretation for the canonical masks. sharpWitness gives existence at seven, equalityCase identifies the entire extremal class. The exact decomposition by individual orbit lengths is also checked by Python.

The Lean proof is an independent proof of the classification. The general cyclotomic closure argument, determinant computation, raw multiplier-orbit decomposition of the 11-point fibres, lift from block equations to projected equations and full bordered matrix identities are not formalized. The proof of the restricted application uses the arithmetic of the projected equations. There is no order-3788 candidate to test for full orthogonality.

## File formats and trust boundary

* [basis.csv](../certificates/basis.csv) has two 43-entry solutions followed by 42 integers. Append zero to the last row to obtain the exclusion vector for mask zero.
* [period43.tsv](../certificates/period43.tsv) stores 244 positive representatives. Columns are the least mask, mask-orbit size, number of exceptions and 43 comma-separated integers. Within one translation class the recorded origin is a convention.
* The five raw files extra_zero.txt and zero0.txt through zero3.txt contain 11, 12,500, 12,500, 12,500 and 12,429 records. Each line holds a decimal mask, tag and 42 signed integers. Append zero. For tag 1 reduce the coefficient sum to its least nonnegative residue by subtracting the same integer from all entries. For tag 2 first negate if the sum is −1 modulo 43. These operations preserve all prescribed nontrivial zeros.
* Tag 1 gives a common-zero vector with squared length plus 22 times its squared sum strictly less than 947 times its sum. Tag 2 gives a normalized solution of mass one. The checker tests the tag, the roots and the inequalities or equalities. The tag alone carries no evidentiary weight.
* [lean-witnesses.hex](../certificates/lean-witnesses.hex) is ordered by mask. Each record has six lowercase hexadecimal digits for the mask, two per entry for the 43 values offset by 128, and one LF, for 93 bytes. The untrusted binary search supplies candidates. The Lean predicate Accept tests the result against the requested mask, with no assumption about parsing or lookup success. The Python program checks the encoding itself, including each raw-to-normalized conversion.
* Bits start at zero. The short proof shifts left and complements the wrapping bit. Lean's rot shifts right and complements the wrapping bit. The two actions are inverses. The least numerical mask of an orbit is independent of this choice.

A small proof step illustrates the role of the negative records. Given a putative solution x and a vector y for the same choice, form D(t) = sum of y(j)x(j+t). The Fourier transform of D vanishes at all nontrivial roots modulo 947. Consequently (D(t)+22 sum(y))/947 is integral. Its squared length is (sum of squares of y + 22 sum(y)^2)/947 and its sum is sum(y). An integer vector cannot have squared length smaller than its sum.

## Run the checks

~~~sh
python3 -B verification/short.py certificates/basis.csv
python3 -B verification/short.py certificates/basis.csv certificates/period43.tsv
python3 -B verification/pack.py
python3 -B verification/paper_data.py
python3 -B verification/independent.py
lake build
lake env lean Audit.lean
~~~

The first checker uses rational elimination and a 211-state count. It refuses optimized Python execution with assertions disabled. The independent checker imports no generator or short checker. It uses fraction-free elimination, explicit coverage in a byte array, Gray-code evaluation of the whole cube and 10,248 actual dilations with 43 correlations each. It reads all 49,940 raw records and cross-checks the positive data against the TSV. Its 11 corrupted controls include a single changed entry, a mass-preserving perturbation, alternate mask, invalid tag, bad exclusion, wrong length, duplicate and missing orbits, two false metadata columns and a corrupted packed byte. Each control must be rejected by a mathematical or format check independently of file hashes.

Run **python3 -B verification/replay.py** to include all of the above plus SHA-256, regeneration of the three derived data files, transcript comparison and supplementary kernel checks. The --python-only switch omits Lean. The --development switch skips the release manifest for an edited local copy. A fresh extraction contains no .lake cache. To test modified certificate bytes, use a fresh build directory because include_str embeds data during elaboration.

### Kernel checks

The axiom audit covers 13 named results. Permitted dependencies in this build are propext, Classical.choice, Quot.sound, Lean.ofReduceBool and Lean.trustCompiler. The last two expose the use of native_decide. The Lean compiler, evaluator and environment are part of the trusted base. The package does not claim compiler-free kernel normalization.

A separate stock command, **lake env leanchecker -v Period43**, stopped on a missing generated nativeDecide name in Symmetry. Its [diagnostic](../logs/stock-limitation.txt) is retained. The stock checker rebuilds a module's environment from its imports. Its replay does not attach the current module's executable IR required by this native computation. Stock replay is used on Energy and Reduction.

The supplementary [Replay.lean](../verification/Replay.lean) runs LeanChecker's replay' separately for each of the ten proof modules. For each one it imports only the dependencies into the base environment and checks that the module being tested is absent. It attaches the current module's intermediate code through the compiler's IR extension. It sends the declarations to the standard replay routine and checks for their presence in the resulting kernel environment. Six compiler-generated recursion helpers marked partial, with suffix _unsafe_rec, are named in the [replay log](../logs/replay-ir.txt) and are outside the kernel replay. Other unsafe or partial declarations and local axioms are rejected. The replay covered 413 declarations across ten modules, including 285 theorem declarations. These counts include generated auxiliaries and do not measure the number of mathematical results. The Python driver obtains library paths from Lake's setup file for Verified. This supplemental check retains the same compiler trust as the build. The Python numerical checks provide a different implementation.

### Optional discovery

The data are sufficient for verification. The original floating-point reduction is also included. A C++17 compiler is needed for this optional step. Use an output path that does not already exist, outside the release directory.

~~~sh
python3 -B generation/discover.py ../period43-sample
python3 -B generation/discover.py ../period43-rediscovery --full
~~~

The first command handles the 11 short orbits and 16 long orbits. The second uses four sequential batches for 49,929 long orbits, with at most 20,000 reduction-loop counter increments per record and a per-batch stop above 220,000,000 counted steps. The original four ranges are [0,12500), [12500,25000), [25000,37500), [37500,49929). Mode 1 rotates root indices by 13 and uses 0.9 as its reduction parameter. Short orbits use rotation zero and parameter 0.99. No pseudorandom generator is used. Different hardware can yield different vectors or a failed search. Failure is inconclusive. Always run the integer verifier on new outputs. The release audit regenerated the derived tables from all existing witnesses and ran the small discovery sample. It did not repeat the full floating-point discovery.
