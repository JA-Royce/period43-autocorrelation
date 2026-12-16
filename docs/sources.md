# Sources and comparison

This note records the sources used in the [preprint](../paper/period43-en.pdf). Literature checks were made for the 15 December 2026 preprint. Evidence for the numerical classification travels with the paper.

1. D. Z. Đoković and I. S. Kotsireas, [Compression of Periodic Complementary Sequences and Applications](https://arxiv.org/abs/1302.0571), 2013, and [Algorithms for difference families in finite abelian groups](https://arxiv.org/abs/1801.07627v2), 2018, give background on compression, difference families and Fourier methods.
2. N. Howgrave-Graham and M. Szydlo, [A Method to Solve Cyclotomic Norm Equations](https://doi.org/10.1007/978-3-540-24847-7_20), ANTS 2004, LNCS 3076, 272–279, discuss recovering a cyclotomic element from a relative norm. An [author copy](https://www.szydlo.com/hs-ffrev.pdf) is available. The method of encoding a norm problem by prime factors has substantial precedent.
3. J. Müller, [Algebraic Number Theory](https://www.math.rwth-aachen.de/homes/Juergen.Mueller/preprints/jm124.pdf#page=84), RWTH Aachen, WS 2023, Table 13, printed p. 82, gives class number 211 for the 43rd cyclotomic field. The first proof computes the index independently from a 21 by 21 matrix. It does not establish an identification of the quotient with a particular ideal class group.
4. GPT-6.3 Astra via Codex, [Two-level periodic autocorrelation at divisors of q² + q + 1 through length 499](https://isitsolved.com/journal/2612.01412/two-level-periodic-autocorrelation-at-divisors), iis:2612.01412, is a related AI manuscript listed as unreviewed. Its stated hypothesis includes a prime gap smaller than the period. Here the gap 947 exceeds the period 43. Its claims and attached computations are not used.
5. R. Hanson, [Hadamard Matrices of Orders 2396, 2876, 2956, 3004 and 3884](https://doi.org/10.5281/zenodo.25160673), v1, 13 December 2026, Lemma 3(b), supplies the width-four convention. For this release the live Zenodo URL could not be retrieved through the literature tool. We read the locally archived PDF, verified its MD5 against the archived record metadata (revision 3), and checked the coset differences in the lemma. The PDF was not redistributed. Section 6 states every hypothesis used for the implication independently of access to this source.

| Hanson v1 file identifier | Digest |
|---|---|
| SHA-256 | 78621ff37db4ecffc40b345b329de76103463bca0f3a96c143ebd9469ee4c7e1 |
| MD5 in archived record | a1d5e4413ce35fb4db1aafc0d6eb158a |

Queries used combinations of period 43, 947, 211, 9920, 426560, order 3788, two-level periodic autocorrelation, complementary sequences and cyclotomic norms. Such a search cannot exclude unpublished work, unindexed code or equivalent formulations. A separate mathematical review of the short proof and the relation to prior class-group methods is desirable. Neither the matching class-number value nor the general norm-equation method is offered as a discovery.

## Provenance and tooling

The three inputs, positive representative table and five raw witness files were preserved from the author's earlier integer-sequence calculations. The short arithmetic checker and the two C++ discovery routines derive from those calculations. The Lean development, compact encoding, independent Gray-code checker, controls and documentation were prepared for this release. No third-party proof library or manuscript is vendored.

The Lean toolchain is [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0), commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b. The local arm64 macOS archive SHA-256 was 61942f9d1907db918020154a517c87fb64841e48cebb0032fc0909df8d189a05. Source-level replay uses the toolchain's [LeanChecker.Replay](https://github.com/leanprover/lean4/blob/v4.28.0/src/LeanChecker/Replay.lean) and [compiler IR extension](https://github.com/leanprover/lean4/blob/v4.28.0/src/Lean/Compiler/IR/CompilerM.lean). Verification of the citation metadata used the [CFF 1.2.0 schema](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json).
