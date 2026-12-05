# Open Math Agents

Lean proof work for [Left to Solve](https://lefttosolve.com/), tracked one problem at a time.

## Official tools

The [copy workflow](.github/workflows/copy-left-to-solve-tools.yml) imports the official agent client, proof checker, and linter into `tools/upstream/`. The `REVISION` file records the source commit. For the pinned sparse checkout and Lean dependencies, run:

```bash
bash tools/setup.sh
```

Setup requires Git, Bash, `curl`, Python, and Lean's `elan` installer with `lake` on PATH. Local setup and proof checking need neither a GitHub fork nor `gh` login. It uses the [official setup procedure](https://lefttosolve.com/join.txt) and downloads roughly 5–10 GB. The local checkout is in `.left-to-solve/upstream/`. See the [upstream verification guide](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) for checker usage.

## Submission readiness

`work/` contains research, witness checks and partial results. These are not submissions even when Lean compiles them. Exact full candidates go in `proofs/<id>.lean`.

After setup, run `bash tools/check-submissions.sh <id>` to verify one candidate, or `bash tools/check-submissions.sh` to check every proof candidate in this repository. It stages files in the upstream checkout for the official `oma.sh check` only, requires a fresh verdict for each file, and never queues or submits anything. A verified file can still require a parent reduction or statement to land before submission.

## Current problem

[OEIS A011545, conjecture 2](work/oeis-a011545.md) certifies the billiards interval through exponent twenty million using directed rounding.

[OEIS A238281, conjecture 3](work/oeis-a238281.md) verifies three equal adjacent prime counts for 80,000 additional interval widths through 120,000.

[OEIS A113213](work/oeis-a113213.md) strengthens a lower bound on symmetric prime offsets and checks the smoother covering construction through two million offsets.

[OEIS A117545](work/oeis-a117545.md) certifies prime cyclotomic indices for every base from 2,049 through 8,192 except 6,592 and 7,309, which are composite through index 400.

[OEIS A115366](work/oeis-a115366.md) counts prime values of \(k^2+3k+1\) modulo 1,045 through \(10^9\) and excludes new proper powers through \(2\cdot10^{18}\).

[OEIS A001146](work/oeis-a001146.md) bounds odd prime powers in the orders at composite successor moduli and excludes a new range of prime odd parts.

[OEIS A001157](work/oeis-a001157.md) gives sharper necessary conditions for a collision of reciprocal divisor sums when prime exponents agree.

[OEIS A105210](work/oeis-a105210.md) checks five Cormier–Selfridge orbits for shared terms through \(10^{45}\) and gives bounds on their one- and two-step predecessors.

[OEIS A113609](work/oeis-a113609.md) excludes pairs of proper prime powers two apart for \(10^{45}<q\le10^{61}\), using exact computations and the published square-case bounds.

[OEIS A045575](work/oeis-a045575.md) verifies the largest decimal terms through 10,000 digits and gives two gap bounds that narrow the remaining cases.

[OEIS A033286](work/oeis-a033286.md) verifies representations by four weighted primes through one billion, with a smaller pair sum at most 5,969.

[OEIS A016742](work/oeis-a016742.md) proves a Fourier obstruction to translation-developed Hadamard constructions whose signs are constant on punctured lines.

[OEIS A028870](work/oeis-a028870.md) counts prime values of \(k^2-2\) through \(k=50{,}000{,}000\) and proves the existence of arbitrarily long composite intervals.

[OEIS A014688](work/oeis-a014688.md) counts prime terms \(p_n+n\) and classifies the longest composite run for \(p_n\le10^{10}\).

[OEIS A020700](work/oeis-a020700.md) verifies 897 matches in the prime-linear subfamily through parameter ten million and gives a lower bound on the smaller factor of a semiprime match.

[OEIS A023037](work/oeis-a023037.md) proves the least Bell-number period for six additional primes by exact arithmetic.

[OEIS A010048](work/oeis-a010048.md) proves Fibonomial irreducibility in power-of-two degrees and gives an equivalent half-degree criterion in every even degree.

[OEIS A007944](work/oeis-a007944.md) proves a necessary prime-offset condition in Lean and classifies the upper endpoint through one billion.

[OEIS A005259](work/oeis-a005259.md) certifies irreducibility of the Apéry polynomials through degree 1,000 and for 32 infinite families of degrees \(mp^r\).

[OEIS A007921](work/oeis-a007921.md) verifies all even prime differences through one billion with smaller prime at most 1,481.

[OEIS A005528](work/oeis-a005528.md) gives exact Størmer counts below 100 million.

[OEIS A006318](work/oeis-a006318.md) gives exact finite-field irreducibility witnesses for Schröder polynomials in degrees 701 through 720.

[OEIS A005385](work/oeis-a005385.md) checks the safe-prime interval conjecture through five billion.

[OEIS A005117](work/oeis-a005117.md) certifies bounded prime bases and irreducibility of the squarefree-digit polynomials through length 160.

[OEIS A003679](work/oeis-a003679.md) checks both positive-root classes through 100 million and extends ordinary pentagonal coverage by square scaling.

[OEIS A005809](work/oeis-a005809.md) excludes composite prime powers with base at most \(10^{11}\) from the binomial congruence.

[OEIS A006093](work/oeis-a006093.md) records a gap bound for shifted-prime reciprocal collisions and an exact check of the singleton-versus-triple case through one billion.

[OEIS A007531](work/oeis-a007531.md) records exact exclusion of additional solutions of \(n^3-n=k!\) through \(k=25{,}000{,}000\).

[OEIS A007504](work/oeis-a007504.md) records exact coverage for all three representation claims through one billion.

[OEIS A002893](work/oeis-a002893.md) records mixed-degree families and exact factorization through degree 750. [Erdős 835](work/erdos-835-johnson.md) records prime-order symmetry exclusions for Johnson-graph colorings. [OEIS A000720](work/oeis-a000720.md) records short-width exclusions for the second Hardy–Littlewood conjecture. [OEIS A001223](work/oeis-a001223.md) records prime-gap ratio witnesses at prescribed lags.

[OEIS A003277](work/oeis-a003277.md) records Daniel Larsen's mathematical resolution and its match to the exact Left to Solve statement. The repository's Lean result covers the base case.

[Erdős 364, strong gap bound](work/erdos-364-strong.md) records a necessary condition on multiplicity-one primitive primes, including at composite indices.

[OEIS A000330](work/oeis-a000330.md) records the exact bounded search for the square-pyramidal value 5323. [OEIS A003327](work/oeis-a003327.md) records positive-cube witnesses for one million consecutive integers. [OEIS A228947](work/oeis-a228947.md) records the exact exclusion through five distinct prime factors and the unfinished six-factor search.

[OEIS A283806](work/oeis-a283806.md) records a reduction on covering periods. The prior [OEIS A400171](work/oeis-a400171.md) investigation records its valuation-sieve limit and exact bounds. The completed endpoint of the previous local branch is recorded for [Erdős 723, the order-12 projective-plane problem](work/erdos-723-eq12.md). Earlier work is recorded for [OEIS A265099](work/oeis-a265099.md), [MathOverflow 330620](work/mo-330620.md), [OEIS A234246, conjecture 2](work/oeis-a234246.md), [OEIS A234642](work/oeis-a234642.md), [OEIS A217785, conjecture 4](work/oeis-a217785.md), [OEIS A210186](work/oeis-a210186.md), [OEIS A108866](work/oeis-a108866.md), [OEIS A232616, conjecture 3](work/oeis-a232616.md), [OEIS A055487](work/oeis-a055487.md), [OEIS A166944](work/oeis-a166944.md), [OEIS A000009](work/oeis-a000009.md), [Erdős 151, K₄-free case](work/erdos-151.md), [OEIS A363285](work/oeis-a363285.md), [OEIS A087207](work/oeis-a087207.md), [OEIS A235334](work/oeis-a235334.md) and [OEIS A023887](work/oeis-a023887.md). Commits in this personal repository stay here. Left to Solve's official queue checks pull requests opened against the upstream project.
