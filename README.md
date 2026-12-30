# Robin and Lagarias inequalities through 53-free integers, with compact 34-free in Lean conditional on `Robin.Published`

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

This v1.0.1 archive preserves the RH-independent method of 29 December 2026, including the explicit circle Jensen derivation and the compact Mathlib proof. The author's [68-free continuation](https://github.com/waydelyle/robin-lagarias-68free-classical-lean4) of 30 December 2026 ([DOI 10.5281/zenodo.25794823](https://doi.org/10.5281/zenodo.25794823)) supersedes all three numerical tests here.

The paper proves the inequalities unconditionally. The 45-free and 53-free Lean reductions require both `Robin.Published` and `Robin.JointChecks`. The computation uses four rational certificates and 384-bit Arb arithmetic. There is no extension of the large prime computation, with a local sieve through $10^7$ for the Büthe endpoint repair.

![Unconditional Robin and Lagarias bounds summary across 21-free through 53-free tiers](figures/fig1_track_a1_robin_breakthrough.png)

## Summary of Main Results

For every integer $n > 5040$, Robin's inequality $\sigma(n) < e^{\gamma_E} n \log\log n$ and Lagarias's inequality $\sigma(n) \le H_n + e^{H_n}\log H_n$ hold unconditionally whenever at least one of the following holds:
1. $\omega(n) \le \pi(e^c)$,
2. $n \le N(c) = (e^c)\#$, or
3. some prime $p$ (including absent primes with $v_p(n) = 0$) satisfies $p^{v_p(n)+1} \le M$.

| Tier | Method & Certificate | Cutoff $c = \log x$ | Valuation Cutoff $M$ | $t$-Free Class | Unconditional $\log_{10}\log_{10} N(c)$ | Formal / Arb Verification |
|---|---|---:|---:|---:|---:|---|
| **Tier 1 (Compact)** | Frozen IBP (`cert_34free_compact.json`, 3 cells, 18 bins) | `41.8` | `17,179,869,184` ($= 2^{34}$) | **34-free** | `> 17.791293` | Lean conditional on `Robin.Published` (`Robin.theorem_34free_robin`, `Robin.theorem_34free_lagarias`) + 384-bit Arb |
| **Tier 1 (Fine)** | Frozen IBP (`cert_34free_frozen.json`, 9 cells, 35,236 bins) | `42.229795` | `22,735,417,297` | **34-free** | `> 17.977951` | 384-bit Arb + `Robin.frozen34` assuming `MorrillPlatt` and `Estimates` |
| **Tier 2** | Direct Mellin + Zero Symmetry + Simultaneous Loss (`cert_45free_mellin_sym.json`, 188 cells, 24,064 bins) | `53.8` | `41,642,879,777,121` ($> 2^{45}$) | **45-free** | `> 23.002827` | 384-bit Arb + Lean conditional on `Robin.Published` and `Robin.JointChecks` (`Robin.theorem_45free_simultaneous`) |
| **Tier 3** | Direct Mellin + Explicit Mollified Jensen Zero-Density + Simultaneous Loss (`cert_53free_mellin_jensen.json`, 87 cells, 11,136 bins) | `64.4` | **`12,175,816,685,845,571`** ($> 2^{53}$) | **53-free** | **`> 27.606348`** | 384-bit Arb + Lean conditional on `Robin.Published` and `Robin.JointChecks` (`Robin.theorem_53free_simultaneous`) |

Without simultaneous loss the symmetry test at $c=53.8$ still gives $M=2^{43}$. Panel A plots the fine Arb row for 34-free. The compact Lean row uses the smaller $M=2^{34}$. Theorem 11 gives a separate optimum of 22,735,671,416 under the relaxed frozen rules in the manuscript. The fine certificate uses the stricter mesh rule $2b\le s$.

### Historical context

The [32-free predecessor](https://github.com/waydelyle/robin-lagarias-32free-bounds) already included the absent-prime test. Earlier benchmarks include the 21-free results of Axler and of Assani, Chester and Paschal, and the [teal-sea 25-free candidate](https://zeta.teal-sea.com/read/hunts/robin_tfree/RESULTS.html) (2026). [Bell's October 2026 support bound](https://github.com/epicycloids/robin-integrality-gap/blob/main/support-bound/main.tex) uses a quasi-RH strip estimate. In November 2026, [Sutherland](https://math.mit.edu/~drew/grh/index.html) reported an RH-based composition with [Robin1984](https://github.com/kimihiro64/Robin1984). [robin-rh](https://github.com/senamakel/robin-rh/blob/main/Unconditional/RobinUnconditional.lean) also composes a formal RH theorem with arithmetic implications.

For the same unknown high-zero mass $W(u)$, the ratios of the certified symmetry and Jensen upper bounds are $196.5\times$ at $u=64.4$ and $275.8\times$ at $u=72$. These ratios measure the improvement in the bound alone.

[IEANTN issue 283](https://github.com/teorth/IEANTN/issues/283) disclosed the 1426.9 counterexample and the corrected endpoint 1427 in November 2026. At 1426.9 the normalized error is $1.961047\ldots>1.95$, so the printed domain starting at 1423 fails for real arguments. Lemma 6 combines the local sieve with Büthe's Lemma 1 to establish the repaired estimate on $[1427,10^{19}]$.

## Repository Layout

- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Robin.lean`, `Robin/` (17 submodules): Lean 4.36.0 + Mathlib v4.36.0 project at repository root so `lake build` runs directly here.
- `certificates/`: Four exact rational JSON certificates (preserved byte-for-byte with verified SHA-256 digests):
  - `certificates/cert_34free_compact.json` (`39b9fd1999ba6a49a43af30524f7e22210db8618fd9b7a0b0e33b9700f511b69`)
  - `certificates/cert_34free_frozen.json` (`9e042559a46c9858015e5a84d18c75ce03318e22bc9c1bb8571181176043032f`)
  - `certificates/cert_45free_mellin_sym.json` (`63d4a1c4e97524484bbf19235ac862be5527ac91a34c582edcf0e7de27f74286`)
  - `certificates/cert_53free_mellin_jensen.json` (`1b8754061b9aee53dd33cf0a9c64589e4591fba138042583d24583db7cca3568`)
- `verification/verify_all.py`: Standalone, portable 384-bit `python-flint` (Arb) verifier checking SHA-256 digests, deterministic Lucas primality of $x_0$, the repaired Buthe range $[1427, 10^{19}]$, all 4 certificates, the pure 43-free check, Lemmas 16-21 Jensen zero-density bounds, and 6/6 hostile negative controls.
- `verification/verify_frozen_optimum.py`: Separate Arb check of the inequalities in Theorem 11 across 29 knots, 32 intervals and 42 lower cells.
- `paper/PROOF_TRACK_A1_53FREE.md`: Proof manuscript covering the three tests, the relaxed frozen optimum, certificate arithmetic and formal scope.
- `figures/make_figure.py` & `figures/fig1_track_a1_robin_breakthrough.png`: Historical benchmarks and illustrative curves sampled using Arb. Regeneration also requires Matplotlib, NumPy and Pillow.
- `.zenodo.json`, `SHA256SUMS`, `requirements.txt`, `LICENSE`: Archival metadata, file integrity manifest, Python dependency, and MIT license.

## What the proofs assume

The compact theorems `Robin.theorem_34free_robin` and `Robin.theorem_34free_lagarias` derive the result for 34-free $n>5040$ from [`Robin.Published`](Robin/Published.lean). Lean checks the compact mesh independently of the JSON files. The hypothesis collects published estimates together with two derived inputs, the repaired Büthe bound (Lemma 6) and the unconditional convergence argument for the integrated identity. For Nicolas (1983), equations (13), (17) and (18), Lemmas 9 and 12 replace the RH-dependent step (14) with the integrated explicit formula and a summable bound for the zero terms.

For 45-free and 53-free, [`Robin.JointChecks`](Robin/Simultaneous.lean) adds the cap conditions, support cells, adjusted middle cells and far comparison to `Robin.Published`. The paper supplies the analysis and Arb checks the finite inequalities outside Lean. The auxiliary Möbius estimates, the Trudgian comparison and the zeta derivative evaluation in the paper are outside both Python scripts.

The six negative controls require the following failures in order, with zero-based cell and bin indices.

1. Raising the 53-free cutoff by one fails the far test at 72.
2. Raising the 45-free cutoff by one fails joint cell 74.
3. Setting the fine frozen cutoff to $2^{35}$ exceeds its threshold.
4. Reducing the symmetry height to $3\cdot10^{11}$ fails support cell 2.
5. Raising the first Jensen coefficient breaks monotonicity in bin 0.
6. Starting at 1423 fails the upper bound just before 1427.

## Reproducibility

The project pins Lean and Mathlib to `v4.36.0`. That Lean toolchain was unavailable during preparation of v1.0.1, so the build and kernel replay remain unverified for this revision. With the pinned dependencies installed, run the commands below from the repository root. Inspect the 42 `#print axioms` reports and four theorem types printed by `Robin.lean`.

```bash
# 1. Install python-flint
pip install -r requirements.txt

# 2. Run the standalone 384-bit Arb verifier (4/4 certificates + 6/6 negative controls)
python3 -B verification/verify_all.py
python3 -B verification/verify_frozen_optimum.py

# 3. Build and kernel-check the Lean 4.36.0 project (requires elan / Lean v4.36.0)
lake build
lake env lean Robin.lean
for mod in Robin.Base Robin.Factors Robin.Reduction Robin.Bins Robin.Tail \
           Robin.Main Robin.Analytic Robin.Prime Robin.Mesh Robin.Bridge \
           Robin.Kernel Robin.Powers Robin.Oscillation Robin.Zeros Robin.Compact \
           Robin.Published Robin.Simultaneous; do
  lake env leanchecker -v "$mod" || exit 1
done

# 4. Verify repository checksums
shasum -a 256 -c SHA256SUMS
```

## Key References

1. G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann*, J. Math. Pures Appl. 63, 187-213.
2. J. C. Lagarias (2002), *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly 109(6), 534-543.
3. J. B. Rosser and L. Schoenfeld (1962), *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6, 64-94.
4. J.-L. Nicolas (1983), *Petites valeurs de la fonction d'Euler*, J. Number Theory 17, 375-388.
5. J. Buthe (2018), *An analytic method for bounding $\psi(x)$*, Math. Comp. 87(312), 1991-2009 (`arXiv:1511.02032`).
6. T. Morrill and D. J. Platt (2021), *Robin's inequality for 20-free integers*, Integers 21, #A28.
7. D. J. Platt and T. S. Trudgian (2021), *The Riemann hypothesis is true up to $3 \cdot 10^{12}$*, Bull. Lond. Math. Soc. 53(3), 792-797 (`arXiv:2004.09765`).
8. E. Hasanalizade, Q. Shen, and P.-J. Wong (2022), *Counting zeros of the Riemann zeta function*, J. Number Theory 235, 219-241 (`arXiv:2107.06506`).
9. Fiori, Kadiri, and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, *Research in Number Theory* 9, 63 (2023), [doi:10.1007/s40993-023-00454-w](https://doi.org/10.1007/s40993-023-00454-w).
10. Axler, *On Robin's inequality*, *The Ramanujan Journal* 61, 909-919 (2023), [doi:10.1007/s11139-022-00683-0](https://doi.org/10.1007/s11139-022-00683-0).
11. Assani, Chester, and Paschal, [*On Robin's Inequality and the Kaneko-Lagarias Inequality*](https://math.colgate.edu/~integers/aa86/aa86.pdf), *Integers* 26, A86 (2026).
12. W. Lyle (2026), *Unconditional 32-Free Robin and Lagarias Bounds*, v1.0.0, [`waydelyle/robin-lagarias-32free-bounds`](https://github.com/waydelyle/robin-lagarias-32free-bounds), Zenodo DOI [`10.5281/zenodo.25766347`](https://doi.org/10.5281/zenodo.25766347) (superseded by this work).

## License

MIT License. Copyright (c) 2026 Wayde Lyle.
