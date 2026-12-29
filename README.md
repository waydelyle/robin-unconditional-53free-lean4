# Unconditional Robin and Lagarias Inequalities up to 53-Free Integers and $10^{10^{27.606348}}$ with a Complete Lean 4 Proof of the 34-Free Case

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Unconditional three-tier analytic number theory proofs, four exact rational JSON certificates verified in 384-bit interval arithmetic (`python-flint` / Arb), and an 18-file Lean 4.36.0 formalization completely discharging the compact 34-free Robin and Lagarias theorems from published peer-reviewed inequalities, with zero Riemann Hypothesis assumption and zero new prime enumerations.

![Unconditional Robin and Lagarias bounds summary across 21-free through 53-free tiers](figures/fig1_track_a1_robin_breakthrough.png)

## Summary of Main Results

For every integer $n > 5040$, Robin's inequality $\sigma(n) < e^{\gamma_E} n \log\log n$ and Lagarias's inequality $\sigma(n) \le H_n + e^{H_n}\log H_n$ hold unconditionally whenever at least one of the following holds:
1. $\omega(n) \le \pi(e^c)$,
2. $n \le N(c) = (e^c)\#$, or
3. some prime $p$ (including absent primes with $v_p(n) = 0$) satisfies $p^{v_p(n)+1} \le M$.

| Tier | Method & Certificate | Cutoff $c = \log x$ | Valuation Cutoff $M$ | $t$-Free Class | Unconditional $\log_{10}\log_{10} N(c)$ | Formal / Arb Verification |
|---|---|---:|---:|---:|---:|---|
| **Tier 1 (Compact)** | Frozen IBP (`cert_34free_compact.json`, 3 cells, 18 bins) | `41.8` | `17,179,869,184` ($= 2^{34}$) | **34-free** | `> 17.791293` | **Complete Lean 4.36.0 proof** (`Robin.theorem_34free_robin`, `Robin.theorem_34free_lagarias`) + 384-bit Arb |
| **Tier 1 (Fine)** | Frozen IBP (`cert_34free_frozen.json`, 9 cells, 35,236 bins) | `42.229795` | `22,735,417,297` (exact optimum `22,735,671,416 < 2^35`) | **34-free** | `> 17.977951` | 384-bit Arb + Lean 4 reduction (`Robin.frozen34`) |
| **Tier 2** | Direct Mellin + Zero Symmetry + Simultaneous Loss (`cert_45free_mellin_sym.json`, 188 cells, 24,064 bins) | `53.8` | `41,642,879,777,121` ($> 2^{45}$; `> 9.3398e12 > 2^43` without simultaneous loss) | **45-free** | `> 23.002827` | 384-bit Arb + Lean 4 simultaneous reduction (`Robin.theorem_45free_simultaneous`) |
| **Tier 3 (Headline)** | Direct Mellin + Explicit Mollified Jensen Zero-Density + Simultaneous Loss (`cert_53free_mellin_jensen.json`, 87 cells, 11,136 bins) | `64.4` | **`12,175,816,685,845,571`** ($> 2^{53}$) | **53-free** | **`> 27.606348`** | 384-bit Arb + Lean 4 simultaneous reduction (`Robin.theorem_53free_simultaneous`) |

### Comparison to Prior Art

- **Supersedes prior 32-free release:** This work directly supersedes our earlier unconditional 32-free release [`waydelyle/robin-lagarias-32free-bounds`](https://github.com/waydelyle/robin-lagarias-32free-bounds) (v1.0.0, Zenodo DOI [`10.5281/zenodo.25766347`](https://doi.org/10.5281/zenodo.25766347)), raising the valuation cutoff $M$ from $4{,}991{,}830{,}819$ to $12{,}175{,}816{,}685{,}845{,}571$ (**$2{,}439{,}148\times$** higher, $+21$ binary orders), raising the unconditional Robin/Lagarias range from $10^{10^{16.575269}}$ to $10^{10^{27.606348}}$ ($+11.03$ orders of magnitude in the double exponent), and upgrading the formalization from algebraic lemmas to a complete Lean 4.36.0 proof of the compact 34-free theorems.
- **Advance over peer-reviewed literature:** $+32$ binary orders past published 21-free bounds (Axler 2023; Assani, Chester, and Paschal 2026) and $+14.49$ orders of magnitude in $\log_{10}\log_{10} N$ past the Morrill-Platt (2021) unconditional range $10^{10^{13.11485}}$, without assuming RH and without extending prime enumerations beyond $x_0 = 29{,}996{,}208{,}012{,}611$.
- **High-zero mass reduction:** The self-contained explicit mollified Jensen zero-density argument (Lemmas 16-22) reduces the weighted high-zero mass $W(u)$ relative to zero symmetry alone by a factor ranging from $196.5\times$ (at $u = 64.4$) to $275.8\times$ (at $u = 72$).
- **Small-domain repair of Buthe (2018):** Explicitly repairs the lower endpoint of $y - \theta(y) \le 1.95\sqrt{y}$ from $1423$ (where $1426.9$ violates $1.95$ with normalized error $> 1.961$) to $[1427, 10^{19}]$, verified via an exact prime sieve through $10^7$ (664,579 primes) plus Buthe's Lemma 1 ranges.

## Repository Layout

- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Robin.lean`, `Robin/` (17 submodules): Complete Lean 4.36.0 + Mathlib v4.36.0 formalization at repository root so `lake build` runs directly here.
- `certificates/`: Four exact rational JSON certificates (preserved byte-for-byte with verified SHA-256 digests):
  - `certificates/cert_34free_compact.json` (`39b9fd1999ba6a49a43af30524f7e22210db8618fd9b7a0b0e33b9700f511b69`)
  - `certificates/cert_34free_frozen.json` (`9e042559a46c9858015e5a84d18c75ce03318e22bc9c1bb8571181176043032f`)
  - `certificates/cert_45free_mellin_sym.json` (`63d4a1c4e97524484bbf19235ac862be5527ac91a34c582edcf0e7de27f74286`)
  - `certificates/cert_53free_mellin_jensen.json` (`1b8754061b9aee53dd33cf0a9c64589e4591fba138042583d24583db7cca3568`)
- `verification/verify_all.py`: Standalone, portable 384-bit `python-flint` (Arb) verifier checking SHA-256 digests, deterministic Lucas primality of $x_0$, the repaired Buthe range $[1427, 10^{19}]$, all 4 certificates, the pure 43-free check, Lemmas 16-21 Jensen zero-density bounds, and 6/6 hostile negative controls.
- `paper/PROOF_TRACK_A1_53FREE.md`: Complete proof manuscript covering Lemmas 2-21, Theorems 1, 11, 15, and 22, certificate arithmetic, and exact formal scope.
- `figures/make_figure.py` & `figures/fig1_track_a1_robin_breakthrough.png`: Reproducible 3-panel summary figure generated directly from 384-bit Arb calculations.
- `.zenodo.json`, `SHA256SUMS`, `requirements.txt`, `LICENSE`: Archival metadata, file integrity manifest, Python dependency, and MIT license.

## Honest Scope of Formal and Numerical Certification

- **Tier 1 (`34-free` compact) inside Lean 4.36.0:** `Robin.theorem_34free_robin` and `Robin.theorem_34free_lagarias` are completely proved inside Lean 4.36.0 with zero remaining numerical premises beyond the published peer-reviewed inequalities recorded as explicit fields of the `Robin.Published` proposition in [`Robin/Published.lean`](Robin/Published.lean) (Morrill-Platt 2021 finite range, Rosser-Schoenfeld 1962 eq. (4.20) and Theorem 12, repaired Buthe 2018 bounds, Platt-Trudgian 2021 Corollary 1 and verified height $H$, Fiori-Kadiri-Swidinsky 2023 Table 2 row 58, Hadamard sum, weakened Hasanalizade-Shen-Wong 2022 count, and Nicolas 1983 integrated identity). They are proposition hypotheses, not Lean `axiom` declarations. All 42 `#print axioms` reports in `Robin.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`, and every submodule passes `leanchecker -v`.
- **Tier 2 (`45-free`) and Tier 3 (`53-free`):** `Robin.theorem_45free_simultaneous` and `Robin.theorem_53free_simultaneous` formalize the bijection, distinguished valuation loss (present and absent prime cases), withheld minimum, joint budget, and simultaneous reduction inside Lean 4.36.0 conditional on `Robin.JointChecks`. The extended Mellin, zero-symmetry, explicit mollified Jensen zero-density (Lemmas 16-21), and multi-bin numerical cell verifications are proved in `paper/PROOF_TRACK_A1_53FREE.md` and certified in 384-bit Arb by `verification/verify_all.py`.

## Reproducibility

```bash
# 1. Install python-flint
pip install -r requirements.txt

# 2. Run the standalone 384-bit Arb verifier (4/4 certificates + 6/6 negative controls)
python3 verification/verify_all.py

# 3. Build and kernel-check the Lean 4.36.0 project (requires elan / Lean v4.36.0)
lake build
lake env lean Robin.lean
for mod in Robin.Base Robin.Factors Robin.Reduction Robin.Bins Robin.Tail \
           Robin.Main Robin.Analytic Robin.Prime Robin.Mesh Robin.Bridge \
           Robin.Kernel Robin.Powers Robin.Oscillation Robin.Zeros Robin.Compact \
           Robin.Published Robin.Simultaneous; do
  lake env leanchecker -v "$mod"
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
9. A. Fiori, H. Kadiri, and J. Swidinsky (2023), *Sharper bounds for the Chebyshev function $\theta(x)$*, J. Math. Anal. Appl. 527(2), 127426 (`arXiv:2206.12557`).
10. C. Axler (2023), *Effective estimates for some functions defined over primes*, Integers 23, #A22.
11. I. Assani, A. Chester, and A. Paschal (2026), *Robin's inequality for 21-free integers* (and extensions).
12. W. Lyle (2026), *Unconditional 32-Free Robin and Lagarias Bounds*, v1.0.0, [`waydelyle/robin-lagarias-32free-bounds`](https://github.com/waydelyle/robin-lagarias-32free-bounds), Zenodo DOI [`10.5281/zenodo.25766347`](https://doi.org/10.5281/zenodo.25766347) (superseded by this work).

## License

MIT License. Copyright (c) 2026 Wayde Lyle.
