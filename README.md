# Stock–Yogo #7943: Lean verification of the three-point dip

Independent proof artifact for [Formal Conjectures issue #7943](https://github.com/google-deepmind/formal-conjectures/issues/7943).

**Project lead and main contributor:** [RETSAM3301](https://github.com/RETSAM3301). The Lean implementation and verification were prepared with GPT-6.3 Astra Ultra assistance.

This artifact proves the analytic Table 1 dip at tolerated relative bias
$B=1/5$ and quantile level $p=19/20$ using the pinned formal-conjectures
definitions. For instrument counts $k=2,3,4$ it proves
$$
  c(3)< 6.604 < c(2),\qquad c(3)< 6.604 < c(4).
$$
In particular $c(3)<\min(c(2),c(4))$. The ordered triple violates weak
single-peakedness: nondecreasing up to some peak index and nonincreasing
thereafter, with ties and endpoint peaks allowed.

Final unconditional Lean declarations in `StockYogoClosed7943.lean`:
- `InstrumentalVariables.StockYogo7943.stockYogoDip_7943`
- `InstrumentalVariables.StockYogo7943.stockYogoStrictDip_7943`
- `InstrumentalVariables.StockYogo7943.stockYogoNotWeakSinglePeak_7943`

`StockYogoAudit7943.lean` checks the literal statement with the instrument
counts 2, 3, 4 and the explicit fractions 1/5 and 19/20, independently
of the bundled names of those constants.

This is the analytic interpretation of the 20% column of
[Skeels and Windmeijer (2018)](https://doi.org/10.3390/econometrics6040044)
including the authors' $k=2$ row. The paper notes a finite-sample caveat
for that row. This does not address a version restricted to $k\ge3$,
a finite-sample F law, or other quantile levels. No rounded table values,
simulation, or floating-point CDF calls are used.

## Evidence chain

- Fixed witness noncentralities: $1609/500$ for $k=2$, $784/125$ for $k=3$,
  and $99/10$ for $k=4$, at raw cutoffs $1651/125$, $4953/250$, and
  $3302/125$ respectively. The upper CDF bounds for the two even branches
  follow from strict lower survival bounds; the middle uses a strict
  lower CDF bound proved from finite normal integral bounds.
- The true bias roots lie on the needed sides of the witnesses, the
  noncentral CDF is antitone in noncentrality, and the quantile comparison
  uses the actual normalized critical value.
- The common radial lower bound uses a truncated nonnegative series;
  the even-dimensional survival proof uses exact finite integration
  and rational bounds. The final results have no hypotheses.
- The original v3 reduction is included with imports redirected to
  the already checked k3 source. The only edit to the checked k4
  source modules is that the import of `StockYogoPolar` resolves to
  `StockYogoK3Verified`, which supplies the same polar declarations;
  this avoids loading identical Lean declarations twice.

## Reproduce

### Prerequisites

Install [elan](https://lean-lang.org/lean4/doc/setup.html), and make sure
`elan`, `lean`, and `lake` are on your PATH. This repository's
`lean-toolchain` selects Lean 4.33.1. You also need Bash, Git, curl,
standard archive tools, and GNU coreutils (`sha256sum`).

- **Linux:** GNU coreutils normally provides `sha256sum`. Install Git,
  Bash, curl, and coreutils from your distribution if needed. Use a
  standard C toolchain if Lake needs to build its cache utility.
- **macOS:** Install Xcode Command Line Tools (`xcode-select --install`)
  if you do not already have them. With Homebrew, install `coreutils`
  and run `export PATH="$(brew --prefix coreutils)/libexec/gnubin:$PATH"`
  so the same `sha256sum` command is available. Use the elan toolchain
  for your architecture. The included replay log is from Linux; macOS
  instructions are provided, not a claim of a separate macOS run.

Install the pinned toolchain if it is not already available:

    elan toolchain install leanprover/lean4:v4.33.1

### Exact pins

- Lean release `leanprover/lean4:v4.33.1`, compiler commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- [Formal Conjectures PR #7950](https://github.com/google-deepmind/formal-conjectures/pull/7950)
  parent commit `1e7b40e146a8cb60601d052ef0133275f150b2e1`.
- [PR #7954](https://github.com/google-deepmind/formal-conjectures/pull/7954)
  stacked commit `b6a4cd14fbab1afb417777c9b97e02620a64f2ed` in
  `bocowgill/formal-conjectures`.

Use a separate checkout of the exact stack commit:

    git init formal-conjectures
    git -C formal-conjectures fetch --no-tags --depth=1 https://github.com/bocowgill/formal-conjectures.git b6a4cd14fbab1afb417777c9b97e02620a64f2ed
    git -C formal-conjectures checkout --detach FETCH_HEAD
    (cd formal-conjectures && lake exe cache get)
    bash verify.sh /path/to/formal-conjectures

Review those pinned dependencies before setup. `verify.sh` checks the
upstream and Mathlib Git pins, verifies the four upstream files against
canonical Git blob SHA256s, and uses a fresh temporary module output
directory.

`verification.log` records an actual end-to-end run of the bundled
`verify.sh` from the exact detached Git checkout, with the pinned Mathlib
build cache already available. The test ran in a fresh Linux network namespace (`unshare -Urn`), with no routes and Git protocols disabled. This network-isolation command is not required for ordinary replay. Only local environment identifiers and the temporary build path are redacted from the included log.
The one-time Git fetch and cache acquisition are setup steps; the
verification itself required no network. No binaries or caches are
included.
See `SHA256SUMS` for hashes of the exact contents.

This repository is an independent companion artifact, not an upstream PR or a claim over a larger instrument-count/bias domain. See `NOTICE` for credits and `LICENSE` for Apache-2.0 terms.
