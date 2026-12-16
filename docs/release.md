# Period 43 · v0.1.0

**JA-Royce · English preprint and computational supplement**

The [paper](../paper/period43-en.pdf) classifies integer sequences of period 43 with sum one and two-level periodic autocorrelation of gap 947. Section 6 gives a restricted application at order 3788. The manuscript is a preprint dated 15 December 2026 and has not been peer reviewed.

## Contents

* The [LaTeX source](../paper/period43-en.tex) includes an appendix with the two starting solutions, the exclusion vector and one extremizer.
* The [proof guide](verification.md) maps the paper to the [Lean statements](../Period43.lean) and [integer checks](../verification/independent.py). The [source notes](sources.md) describe prior work.
* [CITATION.cff](../CITATION.cff) and [BibTeX](../paper/citation.bib) give citation information.

## Reproduction

Verify an unmodified clone from its root with the following command.

~~~sh
python3 -B verification/replay.py
~~~

The [GitHub workflow](../.github/workflows/verify.yml) has read-only contents permission. It checks the distribution and runs the Python and Lean calculations. The manifest covers the exact files in this version, apart from the manifest itself.

To typeset the paper with Tectonic 0.17.0, use a separate working copy.

~~~sh
cd paper
tectonic period43-en.tex
~~~

The prebuilt PDF can be read offline. TeX packages and build timestamps can change its hash. The source data and printed arrays can be checked with the paper_data.py program in the verification folder.

## Rights and inactive configuration

[LICENSE](../LICENSE) records all rights reserved under the public pen name JA-Royce. [license-options.json](license-options.json) has empty slots for manuscripts, software including Lean and certificate data. It does not grant rights or automatically change any file. If a future release is expressly licensed by the author, record each selected license identifier and its text file there. Update LICENSE, the relevant scope notices, citation metadata and checksums together. No option is preselected. Third-party sources retain their own terms.

## Release integrity

Use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. Hashes let readers compare bytes with the checked-in manifest. They do not authenticate the author.
