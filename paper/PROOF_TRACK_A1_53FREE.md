# Robin and Lagarias inequalities through 53-free integers, with compact 34-free in Lean conditional on `Robin.Published`

## Abstract

For \(n>5040\) we prove the implication
\[
 \left(\exists\,p\text{ prime},\quad p^{v_p(n)+1}\le 12\,175\,816\,685\,845\,571\right)
 \quad\Longrightarrow\quad \sigma(n)<e^{\gamma_E}n\log\log n.
\]
Taking \(p=2\) covers every 53-free integer. We also obtain an unconditional range through a primorial \(N\) with \(\log_{10}\log_{10}N>27.606348\). The proof uses a weighted zeta-zero sum, an explicit mollified Jensen estimate and a way to retain the losses at the other primes while charging a distinguished prime. We give independent weaker conclusions using zero symmetry alone and using a finite integrated explicit formula with a tabulated remote tail.

The paper argument is unconditional. The compact 34-free Lean theorems assume `Robin.Published`, and the 45-free and 53-free reductions assume both `Robin.Published` and `Robin.JointChecks`. Section 9 describes the inputs. We use the published large prime computation without extending it and sieve locally through \(10^7\).

This v1.0.1 archive preserves the RH-independent method of 29 December 2026, including the explicit circle Jensen derivation and the compact Mathlib proof. The author's [68-free continuation](https://github.com/waydelyle/robin-lagarias-68free-classical-lean4) of 30 December 2026 ([DOI 10.5281/zenodo.25794823](https://doi.org/10.5281/zenodo.25794823)) supersedes all three numerical tests here.

The [32-free predecessor](https://github.com/waydelyle/robin-lagarias-32free-bounds) already included the absent-prime test. Earlier benchmarks include the 21-free results of Axler and of Assani, Chester and Paschal, and the [teal-sea 25-free candidate](https://zeta.teal-sea.com/read/hunts/robin_tfree/RESULTS.html) (2026). [Bell's October 2026 support bound](https://github.com/epicycloids/robin-integrality-gap/blob/main/support-bound/main.tex) uses a quasi-RH strip estimate. In November 2026, [Sutherland](https://math.mit.edu/~drew/grh/index.html) reported an RH-based composition with [Robin1984](https://github.com/kimihiro64/Robin1984). [robin-rh](https://github.com/senamakel/robin-rh/blob/main/Unconditional/RobinUnconditional.lean) also composes a formal RH theorem with arithmetic implications.

## 1. Statements and notation

All unmarked logarithms are natural. Let \(y\#=\prod_{p\le y}p\), \(\theta(y)=\log(y\#)\), \(\psi(y)=\sum_{k\ge1}\theta(y^{1/k})\), and \(N(c)=(e^c)\#\). Sums over zeros include multiplicities and both signs of the ordinate unless restricted explicitly. Write \(\rho=\beta+i\gamma\), with \(\gamma_E\) reserved for Euler's constant. Set
\[
 x_0=29996208012611,\quad u_0=\log x_0,\quad
 u=\log x,\quad s=\sqrt x,\quad S(a)=e^{a/2},\quad
 \ell(y)=-\log(1-1/y).
\]
The verifier certifies primality of \(x_0\) via a deterministic Lucas chain; the prime count \(\pi(x_0)=999,999,476,056\) is recorded for informational context only (only Lucas primality of \(x_0\) is used in the proof). For positive integers put \(\omega(n)=\#\{p:p\mid n\}\). The term \(t\)-free means \(v_p(n)<t\) for every prime.

**Theorem 1 (three sufficient tests).** For any row and every \(n>5040\), Robin's inequality and
\[
 \sigma(n)\le H_n+e^{H_n}\log H_n,\qquad H_n=\sum_{j=1}^n1/j,
\]
hold if at least one of the following is true.

1. \(\omega(n)\le\pi(e^c)\).
2. \(n\le N(c)\).
3. Some prime \(p\), possibly absent, satisfies \(p^{v_p(n)+1}\le M\).

| Method | \(c\) | \(M\) | Free class | Lower bound for \(\log_{10}\log_{10}N(c)\) | Lean premises beyond the integer and free-class conditions |
|---|---:|---:|---:|---:|---|
| Compact frozen | 41.8 | 17,179,869,184 | 34 | 17.791293 | `Robin.Published` |
| Fine frozen | 42.229795 | 22,735,417,297 | 34 | 17.977951 | `MorrillPlatt` and `Estimates` |
| Direct Mellin and symmetry | 53.8 | 41,642,879,777,121 | 45 | 23.002827 | `Robin.Published` and `Robin.JointChecks` |
| Direct Mellin and Jensen | 64.4 | 12,175,816,685,845,571 | 53 | 27.606348 | `Robin.Published` and `Robin.JointChecks` |

For symmetry alone one may also omit the joint loss argument and take \(M=2^{43}\). Theorem 11 determines the best integer cutoff possible with arbitrarily fine rational partitions in the relaxed frozen tests defined in Section 5. Its existential optimum exceeds the finite JSON witness.

**Lemma 2 (finite range and comparison).** It suffices to prove Robin's inequality for \(n>x_0\#\).

*Proof.* Morrill and Platt, Integers 21 (2021), [Theorem 5 and Corollary 2](https://math.colgate.edu/~integers/v28/v28.pdf#page=6), cover respectively the range strictly above 5040 through \(10^{10^{13.11485}}\) and from \(13\#=30030\) through \(x_0\#\). We use the published computation. Since \(H_n>\log n+\gamma_E\) by the decreasing harmonic remainder, \(e^{H_n}>ne^{\gamma_E}\) and \(\log H_n>\log\log n>0\) here. This proves the harmonic comparison. Finally \(2^{v_2(n)+1}\le2^t\) for \(t\)-free \(n\). \(\square\)

## 2. Prime support and simultaneous losses

**Lemma 3 (support matching).** For \(n>x_0\#\), take \(x=x_0\) if \(\omega(n)\le\pi(x_0)\), and otherwise take the \(\omega(n)\)-th prime. Write \(P=\{r:r\le x,\ r\text{ prime}\}\) and \(S_n=\{q:q\mid n,\ q\text{ prime}\}\). There is an injection \(f:S_n\to P\) fixing the intersection with \(f(q)\le q\). It is bijective if \(x>x_0\). Also \(x\#\le n\).

*Proof.* Map the common primes identically and inject \(S_n\setminus P\) into \(P\setminus S_n\), possible by cardinality. Every moved prime exceeds \(x\). Put \(a_{f(q)}=v_q(n)\), padding unused positions by zero. The compressed product \(\prod r^{a_r}\le n\), and is divisible by \(x\#\) in the bijective case. At \(x=x_0\) use the initial restriction on \(n\). The geometric factor \(\sum_{i=0}^a q^{-i}\) decreases with \(q\), so compression increases the divisor ratio. The logarithmic loss relative to \(\ell(r)\) at a compressed position is at least
\[
 C(r,a_r)=-\log(1-r^{-a_r-1})\ge r^{-a_r-1}.
\]
This holds also at an unused position. \(\square\)

Put \(T=\theta(x)\), \(A=\log n-T\ge0\), and
\[
 E(x)=\sum_{r\in P}\ell(r)-\gamma_E-\log\log T,\qquad
 J_n=\sum_{r\in P}\ell(r)-\log(\sigma(n)/n).
\]
We need \(E(x)<J_n+\log\log(T+A)-\log\log T\). Fix \(0<d<1\), \(K>0\) with
\[
 d(T+Ks)\log(T+Ks)\le xu . \tag{1}
\]
Then the denominator gain is at least \(d\min(A,Ks)/(xu)\) by the decreasing derivative of \(\log\log t\) on \(t>1\).

**Lemma 4 (bin inequality).** Suppose \(1\le r_0=e_0<\dots<e_m=b\), \(2b\le s\), \(\theta(y)\ge dy\) on \([r_0s,bs]\). Put \(g(t)=1/2+\log(t)/u\). Assume \(dr_0^2g(r_0)\le1\) and positive nonincreasing \(c_i\) with \(c_i\le d e_{i-1}^2\), \(c_i g(e_i)\le1\). Then
\[
 su\sum_{p\le bs} m(p)\ \ge\
 L=d^2r_0+d\sum_{i=1}^m c_i(1/e_{i-1}-1/e_i),
 \qquad m(p)=\min\left(\frac{d\log p}{xu},\frac1{p^2}\right). \tag{2}
\]
Moreover \(su[J_n+\log\log(T+A)-\log\log T]\ge\min(L,dK)\).

*Proof.* Up to \(r_0s\), \(p^2\log p\) is increasing and the first branch is smaller. On \((e_{i-1}s,e_i s]\) each branch dominates \(c_i\log p/(up^2)\). For \(y_0<y_1\) partial summation gives
\[
 \sum_{y_0<p\le y_1}\frac{\log p}{p^2}
 =\frac{\theta(y_1)}{y_1^2}-\frac{\theta(y_0)}{y_0^2}
  +2\int_{y_0}^{y_1}\frac{\theta(t)}{t^3}\,dt.
\]
After multiplication by \(s c_i\), and addition of \(d\theta(r_0s)/s\), the coefficients of \(\theta(e_j s)/s\) are \(d-c_1/r_0^2\), \((c_j-c_{j+1})/e_j^2\) and \(c_m/b^2\). They are nonnegative. Replace \(\theta(t)\) everywhere by \(dt\), obtaining (2).

If \(A\ge Ks\) the denominator alone suffices. Otherwise add \(d(a_r-1)\log r/(xu)\) to each local loss. Their sum uses no more than \(dA/(xu)\) since compression decreases \(n\). For \(a_r=1\) the loss pays \(1/r^2\), for \(a_r\ge2\) the added term pays the logarithmic branch. For \(a_r=0\) the loss \(1/r\) pays the negative term of magnitude at most \(1/x\), and if \(r\le bs\) it pays another \(1/x\) since \(2r\le x\). Outside the bins only nonnegativity is needed. \(\square\)

For the frozen existence argument alone \(b<s\) can replace \(2b\le s\), provided \(s(1-\epsilon)-b>suE_{\rm ub}\), where \(|T/x-1|\le\epsilon\), \(\theta(bs)\le bs\). If padding is needed one may instead sort all support primes increasingly and move them to the first \(\omega(n)\) primes. This still decreases the product and increases its ratio. If an unused position occurs up to \(bs\), all positions above \(bs\) are unused. Their losses alone are at least \((\theta(x)-\theta(bs))/(xu)\), because \(1/r\ge\log r/(xu)\). Otherwise the preceding proof applies unchanged.

**Lemma 5 (withholding one position).** If \(x>x_0\), \(p^{v_p(n)+1}\le M\le x\), then \(J_n\ge\ell(M)-\ell(x)\). Under the bin hypotheses and (1),
\[
 J_n+\log\log(T+A)-\log\log T
 \ge \frac1M-\ell(x)-\frac1x+\frac{\min(L,dK)}{su}. \tag{3}
\]

*Proof.* Use the bijection of Lemma 3. If \(p\mid n\) it is fixed and its loss is at least \(\ell(M)\). If absent, its assigned prime exceeds \(x\) and contributes at most \(\ell(x)\) in log units in place of \(\ell(p)\ge\ell(M)\). All other losses are nonnegative. Reserve this position's entire loss. Every position now has exponent at least one, so its extra denominator contribution is nonnegative and can be dropped. Retain the other contributions for \(A<Ks\), or take \(dK/(su)\) for \(A\ge Ks\). For every real \(p>0\) the withheld minimum obeys \(m(p)\le1/x\). Indeed for \(p\le x\) use \(d\log p\le u\), and for \(p>x>1\) use \(p^{-2}\le1/x\). This proves (3), including when \(p\) is outside the bins. \(\square\)

## 3. Analytic inputs and boundary cancellation

**Lemma 6 (repaired Buthe range).** For \(1427\le y\le10^{19}\),
\[
 0.05\sqrt y < y-\theta(y)\le1.95\sqrt y .
\]
The left inequality holds from 1. The lower endpoint 1423 for the second inequality would be false. [IEANTN issue 283](https://github.com/teorth/IEANTN/issues/283) disclosed the example \(1426.9\) and the boundary \(1427\) in November 2026. The regression test evaluates the normalized error at \(1426.9\) as \(1.961047\ldots>1.95\).

*Proof.* Through \(10^7\) the verifier sieves 664,579 primes and compares \((y-\theta(y))/\sqrt y\) immediately after every jump with 0.05 and immediately before each prime strictly above 1427 with 1.95. These direct Arb comparisons give a post-jump minimum of \(0.407864\ldots\) and a maximum admissible left limit of \(1.937220\ldots\). The verifier also checks the terminal endpoint. The value at 1 is 1. Between primes the derivative is \((y+\theta(y))/(2y^{3/2})>0\), so this covers all real arguments including 1427 itself.

For larger arguments use [Buthe (2018), section 6, (6.2), Table 1 and Lemma 1](https://arxiv.org/pdf/1511.02032v2), starting at \(100\), with \(|\psi(t)-t|\le D\sqrt t\) through each indicated upper endpoint. Equations (6.4)-(6.5) bound the normalized theta error between
\[
 1-D(1+y^{-1/4}),\quad
 1+D(1+y^{-1/4})+1.03883(y^{-1/6}+y^{-3/10}+2\log(y)y^{-11/26}).
\]
The former increases and the latter decreases here. Direct substitution at the left endpoints gives the outward bounds below.

| Range | \(D\) | Lower exceeds | Upper below |
|---|---:|---:|---:|
| \(10^7\) to \(5\cdot10^{10}\) | .81 | .17559 | 1.940020 |
| \(5\cdot10^8\) to \(32\cdot10^{12}\) | .88 | .11411 | 1.933999 |
| \(32\cdot10^{12}\) to \(10^{19}\) | .94 | .05960 | 1.946443 |

In particular the check uses the published psi estimates independently of the disputed small endpoint. The bounds also follow by writing \(\theta(y)=\sum_k\mu(k)\psi(y^{1/k})\). Partial sums of \(\mu\) starting at 4 are nonpositive through 38. The remaining positive tail is at most \((2/39)y^{1/39}\log^2 y<.82y^{1/3}\le\psi(y^{1/3})\), by \(\psi(t)\le t\log t\), the elementary \(\lfloor\log_2 y\rfloor\le2\log y\), and Rosser-Schoenfeld Theorem 10. For the lower estimate retain negative terms 3 and 5, use nonnegative partial sums from 6 to 12 and bound the rest by \(1.03883\cdot2\log(y)y^{1/13}\) using Theorem 12. This alternative Möbius argument, including its partial sums and tail ratio, is outside the verifier. \(\square\)

All uses of the 1.95 estimate in the emitted proofs are at least \(\sqrt{x_0}>5.47\cdot10^6\). Smaller roots in the frozen argument use only the left inequality.

Write \(h_*=19\log10\). By [Platt and Trudgian (2021), Corollary 1](https://arxiv.org/pdf/2004.09765) the relative theta error is bounded by \(u^2/(8\pi S(u))\) between \(h_*\) and \(58\), since \(e^{58}<2.169\cdot10^{25}\). This bound decreases for \(u>4\). From 58 use [Fiori, Kadiri and Swidinsky (FKS), Table 2](https://arxiv.org/pdf/2206.12557), row 58. Thus for \(u\ge a\ge u_0\) one may use
\[
 \epsilon(a)=\max\left(\frac{1.95}{S(a)},\frac{z^2}{8\pi S(z)},2.8393\cdot10^{-11}\right),
 \qquad z=\max(a,h_*).
\]
If the whole cell is below \(h_*\), use just \(1.95/S(a)\) and \(T\le x\).

**Lemma 7 (cancellation).** Put \(f(t)=(1+\log t)/(t^2\log^2 t)\), \(\delta=T/x-1\) and \(h(\delta,u)=\delta/u-\log(1+\log(1+\delta)/u)\). Then
\[
 E(x)\le h(-\epsilon,a)+\int_x^\infty (t-\theta(t))f(t)\,dt
\]
when \(u\ge a\), \(|\delta|\le\epsilon<1-e^{-a}\).

*Proof.* Rosser and Schoenfeld (1962), (4.20), or partial summation against \(d\theta/(t\log t)\) followed by the Mertens limit, gives
\[
 \sum_{p\le x}p^{-1}=\log u+B_1+\delta/u+\int_x^\infty(t-\theta(t))f(t)\,dt.
\]
Here \(B_1=\gamma_E-\sum_p(\ell(p)-1/p)\) by the Euler-product limit in their Theorem 8. Adding the finite correction and subtracting \(\gamma_E+\log\log T\) leaves \(h(\delta,u)\), the integral and the nonpositive tail \(-\sum_{p>x}(\ell(p)-1/p)\). With \(q=-\log(1-\epsilon)\), the expansion \(h(-\epsilon,u)=(q-\epsilon)/u+\sum_{k\ge2}(q/u)^k/k\) has nonnegative coefficients in \(\epsilon,1/u\). It dominates \(|h(\delta,u)|\) term by term. Absolute convergence of the theta integral follows from FKS (28) below. \(\square\)

## 4. Zeros and integrated explicit formula

**Lemma 8 (two-sided zero tail).** Let \(N_+(v)\) count positive ordinates up to \(v\), \(T\ge3\cdot10^{12}\), and
\[
 K(v)=.1038\log v+.2573\log\log v+9.3675+.2/v.
\]
Then
\[
 \sum_{|\gamma|>T}\gamma^{-2}
 \le D(T)=\frac{\log(T/(2\pi))+1}{\pi T}
       +\frac{(4+1/\log T)K(T)}{T^2}.
\]

*Proof.* [Hasanalizade, Shen and Wong (HSW), 2022, Corollary 1.2](https://arxiv.org/pdf/2107.06506) bounds the error from \(F(v)=v\log(v/(2\pi e))/(2\pi)\) directly. The 9.3675 already allows for \(7/8\). We include .2/v as harmless slack. \(K(v)/\log v\) decreases here by differentiation, so \(|N_+(v)-F(v)|\le k\log v\) for \(k=K(T)/\log T\). With the right limit at \(T\), Stieltjes integration by parts gives
\[
\begin{aligned}
 2\int_{(T,\infty)}v^{-2}dN_+(v)
 &= -2N_+(T)/T^2+4\int_T^\infty N_+(v)v^{-3}\,dv\\
 &\le 2\int_T^\infty v^{-2}F'(v)\,dv+2k\log T/T^2+4k\int_T^\infty v^{-3}\log v\,dv\\
 &=\frac{\log(T/(2\pi))+1}{\pi T}
   +\frac{2k\log T+4k(\log T/2+1/4)}{T^2}\\
 &=D(T).
\end{aligned}
\]
The upper boundary vanishes by \(N_+(v)=O(v\log v)\). In the frozen cross-check, Trudgian (2014), J. Number Theory 134, 280-292, uses coefficients .112, .278 and 2.510 with a constant \(7/8\) that cancels. Substituting the coefficients at \(3\cdot10^{12}\) gives \(D_{\rm Trud}<D_{\rm HSW}\). This auxiliary comparison is external. The verifier uses HSW throughout. \(\square\)

**Lemma 9 (explicit formula).** With \(\psi_1(t)=\int_1^t\psi(y)\,dy\), \(t>1\),
\[
 F_1(t)=t^2/2-\psi_1(t)=
 \sum_\rho\frac{t^{\rho+1}}{\rho(\rho+1)}
 +t\log(2\pi)-\frac{\zeta'(-1)}{\zeta(-1)}
 +\sum_{j\ge1}\frac{t^{1-2j}}{2j(2j-1)} . \tag{4}
\]
In particular for \(t\ge x_0\),
\[
 |F_1(t)|\le Ct^{3/2}+D_0 t^2,\qquad
 C=2+\gamma_E-\log(4\pi)+\log(2\pi)/\sqrt{x_0},\quad
 D_0=D(3\cdot10^{12}).
\]

*Proof.* Integrate \(-(\zeta'/\zeta)(z)t^{z+1}/(z(z+1))\) on \(\Re z=2\) with the Perron normalization \(1/(2\pi i)\). Termwise integration of the absolutely convergent Dirichlet series yields \(\sum_{n\le t}(t-n)\Lambda(n)\) by the two elementary residues of the Perron kernel. Equality at an integer causes no ambiguity. Move the contour to \(-m\) for odd \(m\ge3\).

For each sufficiently large integer \(j\) choose a height \(Y\in[j,j+1]\) at distance at least \(c/\log j\) from the ordinates. HSW gives \(O(\log j)\) zeros in the enlarged interval, so a small fixed \(c>0\) suffices. Use conjugate heights. On \([-1,2]+iY\) compare the logarithmic derivative of the completed xi function with its value at \(2+iY\). Hadamard's expansion gives \(O(\log^2 Y)\) for the local terms and \(O(\log Y)\) for the rest by summing the differences \(O((1+|\gamma-Y|^2)^{-1})\) in unit strips. The rational factors and the gamma logarithmic derivative are \(O(\log Y)\) here by Stirling. On \([-m,-1]+iY\) instead apply the zeta functional equation. The reflected logarithmic derivative is absolutely bounded since \(\Re(1-z)\ge2\), the cotangent term is bounded, and Stirling gives \(O(\log(m+|Y|+2))\) for the gamma term. This also holds on the entire odd left edge, where the cotangent stays bounded. First let \(j\to\infty\) for fixed \(m\), using the quadratic denominator to discard the horizontals. Then the left edge is \(O(t^{1-m}\log(m+2)/m)\), tending to zero. The residues of the integrand for \(\psi_1\) at \(1,\rho,0,-1,-2j\) respectively give \(t^2/2\), the negative zero sum, \(-t\log(2\pi)\), the positive logarithmic derivative at \(-1\), and the negative trivial-zero series. Rearrangement gives (4).

For \(\xi(z)=z(z-1)\pi^{-z/2}\Gamma(z/2)\zeta(z)/2\), subtract the logarithmic derivatives at 0 and 1 in the Hadamard product. The functional equation, the Laurent expansion at 1 and \(\Gamma'(1/2)/\Gamma(1/2)=-\gamma_E-2\log2\) give
\[
 \sum_\rho\Re\frac1{\rho(1-\rho)}=2\xi'(1)/\xi(1)=2+\gamma_E-\log(4\pi).
\]
Each real part is positive. Platt-Trudgian Theorem 1 puts every zero through \(H=3000175332800\) on the critical line. There \(1/|\rho(\rho+1)|\le1/|\rho|^2\), exactly the latter summand of the identity. For the higher ordinates above the chosen split use \(|\gamma|^{-2}\) and Lemma 8. Finally the trivial series is bounded by \(1/(2t(1-t^{-2}))\), less than \(\zeta'(-1)/\zeta(-1)\), itself less than \(x_0\log(2\pi)\) by a separate Arb Taylor evaluation (\(1.9850537244\ldots\), outside the supplied scripts). Thus the elementary part is between 0 and \(t\log(2\pi)\). \(\square\)

## 5. Tier 1 and the frozen supremum

**Lemma 10 (frozen cost).** Choose \(k\in\{59,\ldots,87\}\), \(B=e^k\), and use the following positive primitives and endpoint quantities,
\[
\begin{aligned}
 G(v)&=e^{-v/2}(2/v-2/v^2+8/v^3),&
 R(v)&=e^{-v/2}(4/v-2/v^2+12/v^3),\\
 H_2(v)&=2\log v-3/v-1/v^2,&
 U(v)&=(C/S(v)+D_0)(1+1/v)/v,\\
 I_m(v)&=e^{-q_m v}/(q_m v),& q_m&=1-1/m,\\
 (b_3,b_4,b_5,b_6)&=(1,.95,1,k/\log2).
\end{aligned}
\]
Let \(\eta_j\) be the relative theta-error row at logarithmic knot \(j\) in FKS Tables 2 and 3. Using consecutive knots \(j,j'\) from \(k\) through 10000, put
\[
 Q_k=\sum_j\eta_j[\log(j'/j)+1/j-1/j']
 +\frac{121.0961}4(1+1/10000)(w^2+2w+2)e^{-w},
 \quad w=2\sqrt{10000/5.5666305}.
\]
For \(u_0<a<k\), \(E(x)\) on \(u\ge a\) is at most \(E_k(a)\), the larger of \(h(-\eta_k,k)+Q_k\) and
\[
 h(-\epsilon(a),a)+G(a)-G(k)
 +\sum b_m[I_m(a)-I_m(k)]+U(a)+U(k)
 +C[R(a)-R(k)]+D_0[H_2(k)-H_2(a)]+Q_k. \tag{5}
\]

*Proof.* For \(x_0\le t\le B\), all roots of degree at least two are at most \(e^{87/2}<10^{19}\). The upper bound for \(\theta(\sqrt t)\) saves \(.05t^{1/4}\), reducing the quartic coefficient to .95. All powers from six onwards together are at most \((k/\log2)t^{1/6}\). Writing \(v=\log t\), differentiation gives
\[
 \frac d{dt}[-G(v)]-\sqrt t f(t)=24t^{-3/2}/v^4,\quad
 \frac d{dt}[-I_m(v)]-t^{1/m}f(t)=(q_m^{-1}-1)t^{-1-q_m}/v^2 .
\]
For the oscillating integral use \(F_1'=t-\psi(t)\) almost everywhere and integrate by parts. Bound both endpoint products by \(U\). Since \(-f'=(2v^2+3v+2)/(t^3v^3)\), the derivative of \(-R(v)\) exceeds \(t^{3/2}(-f')\) by \(36t^{-3/2}/v^4\), and the derivative of \(H_2(v)\) equals \(t^2(-f')\). This proves the middle-range budget. On the tail, \(tf(t)\,dt=(1/v+1/v^2)\,dv\). Integrate each table row and then FKS Corollary 14 (28), \(121.0961(v/5.5666305)^{3/2}e^{-2\sqrt{v/5.5666305}}\), substituting \(w=2\sqrt{v/5.5666305}\) and bounding \(1+1/v\) at 10000. All middle integral bounds decrease as the lower endpoint increases. Above \(B\) the same positive remote bound and row \(k\) suffice. \(\square\)

For \(u\in[a,v]\) below \(h_*\), the frozen normalized upper bound \(Z_k(a,v)\) for \(suE(x)\) is
\[
\begin{aligned}
 &2-2/v+8/v^2+\sum b_m q_m^{-1}e^{-(q_m-1/2)a}
 +C(5-1/v+12/v^2)-aS(a)[G(k)+CR(k)]\\
 &\quad+vS(v)\left[h(-1.95/S(a),a)+U(k)+D_0(H_2(k)-H_2(a))
 +Q_k+D_0(1+1/a)/a\right]. \tag{6}
\end{aligned}
\]
This follows before taking the tail maximum in (5), with \(a=u_0\) allowed. The two normalized polynomials increase for \(v>8,24\) respectively. The higher-power upper-end subtractions are discarded. This leaves only positive decreasing terms times \(vS(v)\) and the negative term evaluated at \(aS(a)\). For each JSON cell, (1) follows from
\[
 d(1+\lambda)\left(1+\log(1+\lambda)/a\right)<1,\quad
 \lambda=3/S(a)+\max(0,\sup \delta),
\]
using 0 for the excess below \(h_*\) and an upper bound \(\epsilon(a)\) otherwise. Equation (2) is checked with \(g\) at the left endpoint. The fine certificate has nine cells and 35,236 bins, with \(\min(\min(L,3d)-Z_{62})>1.62758\cdot10^{-6}\). The compact one has endpoints \(u_0,39,40.5,41.8\) and six bins per cell with the same \(d=.999\), \(r_0=1.395\) and successive upper endpoints and coefficients
\[
 (2,1.913),(3,1.867),(5,1.811),(10,1.740),(25,1.655),(1000,1.383).
\]
Its margin exceeds .03898. In the large range Lemma 5 without the exponent term requires only
\[
 M<\mathcal T_k(c)=[1-(1-1/x_0)e^{-E_k(c)}]^{-1}.
\]
These bounds exceed 22,735,417,297.26 and 18,908,051,504.15 respectively. This proves the two frozen rows by Lemmas 2-5. A support beyond the cap has \(\omega(n)=\pi(x)>\pi(e^c)\) and \(n\ge x\#>N(c)\).

**Relaxed frozen tests.** Fix \(K=3\), \(u_0<c<h_*\) and one knot \(k\in\{59,\ldots,87\}\). Cover \([u_0,c]\) by finitely many cells \([a,v]\) with rational endpoints except \(u_0\). Use rational mesh data as in Lemma 4, including \(r_0\ge1\), with \(g_a(t)=1/2+\log(t)/a\) and the derivative test above. Require \(r_0S(a)\ge1427\), \(d<1-1.95/\sqrt{r_0 S(a)}\), \(bS(v)\le10^{19}\) and \(\min(L,3d)>Z_k(a,v)\). Replace \(2b\le S(a)\) by the missing-prime condition after Lemma 4,
\[
 b < S(a)-1.95-Z_k(a,v).
\]
Here \(b\) is the last mesh endpoint. The fine JSON cells satisfy this condition too, since \(2b\le S(a)\), \(Z_k(a,v)<3\) and \(S(a)>10^6\). Use \(M<\mathcal T_k(c)\) for the tail. The JSON verifier retains \(2b\le S(a)\) throughout.

**Theorem 11 (exact frozen optimum).** In these relaxed tests with arbitrary finite rational partitions the supremal cap \(c_*\) satisfies
\[
 42.2298215984872975669<c_*<42.229821598487297573.
\]
The maximum attainable integer \(M\) is 22,735,671,416. In particular a 35-free conclusion by \(M\ge2^{35}\) is impossible in these tests.

*Proof.* Here is also an implicit exact specification of \(c_*\). On \(I=[42.229795,42.229822]\) set \(z=Z_{62}(u,u)\), \(D_u(t)=1-1.95/\sqrt{tS(u)}\), \(g_u(t)=1/2+\log(t)/u\), and \(b_*=S(u)-1.95-z\). Let \(r\in(1,2)\) be the unique solution \(D_u(r)r^2g_u(r)=1\), and \(d_*=D_u(r)\). Put
\[
 \mathcal L(u)=d_*^2 r+d_* u S(u)
 [E_1(u/2+\log r)-E_1(u/2+\log b_*)],
 \quad E_1(y)=\int_y^\infty e^{-w}\,dw/w .
\]
Then \(c_*\) is the first zero on \(I\) of \(\mathcal L(u)-z\).

The separate script `verification/verify_frozen_optimum.py` covers \(I\) by 32 overlapping interval enclosures and checks that 62 minimizes (6) at every point among the 29 knots, \(2<z<3\), \(3D_u(1)>z\), the crossing signs at 1 and 2 and the strict derivative restriction even with \(D_u(2)\). The crossing function increases on \([1,2]\) and the solution depends continuously on \(u\). For a frozen cell containing \(u\), widening the point to that cell can only increase the cost, by the separate endpoint choices in (6) and the theta envelope. Thus the mandatory missing-prime check forces \(b<b_*\). The Buthe check gives \(d\le D_u(r_0)\), while \(dr_0^2g_u(r_0)\le1\). Since \(r_0\ge1\), \(g_u(t)>0\) and \(t^2g_u(t)\) increases for \(t\ge r_0\). Consequently \(d\le d_*\), since otherwise \(r_0>r\) contradicts the crossing.

Interpret \(L\) as the integral of \(d^2\) up to \(r_0\) followed by \(d c_i/t^2\) on each bin. On \((0,r]\) the integrand is at most \(d_*^2\). Above \(r\) it is at most \(d_*/(t^2g_u(t))\), including any remaining part of the first regime. Integrating up to \(b_*\) by \(w=u/2+\log t\) gives \(\mathcal L(u)\). Thus every covered point requires strict positivity of the gap.

Conversely at any positive gap take rational \(r_0\) just below \(r\), \(d\) just below \(D_u(r_0)\), and \(b\) just below \(b_*\). The ceiling \(b S(u)<10^{19}\) holds throughout \(I\). With \(f_0=dr_0^2g_u(r_0)<1\), the continuous coefficient \(f_0/g_u(t)\) is decreasing and bounded by \(dr_0^2\). Its right-endpoint lower sums, with rational endpoints and coefficients rounded down on a common grid, converge to the integral with factor \(f_0\). The resulting strict finite inequalities persist on a small open interval by continuity. Compactness and a rational subdivision give a finite cover of each closed subinterval preceding the first zero, joined to the fine JSON cover. Endpoint coincidences in the mesh inequalities can be avoided by a common slight decrease. This proves the specification.

For the upper sign the code rounds the crossing upward to 35 decimal places, uses the larger \(D_u\) there and extends the constant integrand up to that rounded point. This majorizes the exact envelope, since above the true crossing \(1/(t^2 g_u(t))\le d_*\). The computed gap at the displayed upper endpoint is below \(-2.52\cdot10^{-19}\). For the lower sign the code appends 42 successive cells, each halving the distance to that upper endpoint, and uses (6) on the whole cell, the lower rounded crossing at the left endpoint \(a\), and the factor \(f_0\). It subtracts \(10^{-35}\) from each of \(D_a(r_0)\) and \(S(a)-1.95-Z_{62}(a,v)\) to obtain \(d,b\). Strict inequalities permit rational approximations by continuity. Every gap, including the last, exceeds \(1.38\cdot10^{-18}\). These checks prove the strict bracket by continuity. For each knot \(\mathcal T_k(c)\) increases weakly with \(c\). The maximum over all knots at the upper endpoint is below 22,735,671,416.201, while the lower construction at 62 exceeds 22,735,671,416.200. The same integer is therefore attainable and optimal. This existence proof does not assert that the fine JSON realizes it. \(\square\)

## 6. Direct Mellin integration and Tier 2

**Lemma 12 (kernel and interchange).** Put \(A(u)=(1+1/u)/u\), \(D_{\rm all}=D(H)\), and
\[
 W(u)=\sum_{|\gamma|>H}\frac{e^{-(1-\beta)u}}{\gamma^2}.
\]
Then
\[
 \int_x^\infty(t-\psi(t))f(t)\,dt
 \le A(u)\left(\frac{2+\gamma_E-\log(4\pi)}s+W(u)\right)+\frac2{xu}. \tag{7}
\]

*Proof.* For \(t>1\), integrate \(v e^{-v\log t}\) by parts. Multiplication by \(t^{-1}\) gives
\[
 f(t)=\int_1^\infty v t^{-v-1}\,dv .
\]
For a single zero the double integral of the absolute value is \(|\rho|^{-1}\int_x^\infty t^\beta f(t)\,dt<\infty\) because \(\beta<1\). Fubini therefore gives
\[
 I_\rho(x)=\int_x^\infty\frac{t^\rho}{\rho}f(t)\,dt
   =\int_1^\infty\frac{v x^{\rho-v}}{\rho(v-\rho)}\,dv,\qquad
 |I_\rho(x)|\le\frac{A(u)e^{-(1-\beta)u}}{|\rho||1-\rho|}.
\]
Indeed \(|v-\rho|\ge|1-\rho|\) and \(\int_1^\infty v e^{-u(v-1)}\,dv=A(u)\).

To justify the zero sum, first integrate \(F_1'f\) on \([x,B]\) by parts. Equation (4) converges absolutely and uniformly there by Lemma 8 and local finiteness of zeros. In the resulting boundary terms and integral against \(f'\), insert (4) and integrate back separately for each zero. Its contribution is exactly \(I_\rho(x)-I_\rho(B)\). For \(B\ge x\) these differences are bounded by \(2A(u)/\gamma^2\) since \(0<\beta<1\), with neither \(|\rho|\) nor \(|1-\rho|\) smaller than \(|\gamma|\). There are no real nontrivial zeros, for example by the alternating eta series. Each \(I_\rho(B)\) tends to zero, so dominated convergence for the counting measure applies. The elementary derivative in (4) is \(\log(2\pi)-\sum_{j\ge1}t^{-2j}/(2j)\), positive and below 2 here. Its integral is at most \(2/(xu)\) because \(f=-(1/(t\log t))'\). Apply Platt-Trudgian and the positive Hadamard identity of Lemma 9 to the low zeros, and use \(\gamma^{-2}\) above \(H\). This proves (7). \(\square\)

**Lemma 13 (symmetry).** \(W(u)\le(1+e^{-u})D_{\rm all}/2\) for \(u\ge0\).

*Proof.* The involution \(\rho\mapsto1-\overline\rho\) preserves the ordinate, the cutoff and multiplicities. Average the two copies of the absolutely convergent series. The inequality
\[
 e^{-\beta u}+e^{-(1-\beta)u}\le1+e^{-u}
\]
is the expansion of \((1-e^{-\beta u})(1-e^{-(1-\beta)u})\ge0\). Fixed points require no exception. Finish with Lemma 8. \(\square\)

**Lemma 14 (prime powers and baseline).** Suppose \(\mathcal W(a)\ge W(a)\). For \(u\in[a,b]\), \(a\ge u_0\), put
\[
\begin{aligned}
 B(a,b)={}&1.000001(2-2/b+8/b^2)+2.1e^{-a/6}\\
 &+\frac{1.4}{\log2}\frac43(a+1+4/3)e^{-a/4}
 +(C+.000001)(1+1/a),\\
 R(a)={}&h(-\epsilon(a),a)+A(a)\mathcal W(a).
\end{aligned}
\]
Then \(E(x)\le B(a,b)/(su)+R(a)\). For \(b=\infty\) replace the square polynomial by exactly 2.

*Proof.* Lemma 6, Platt-Trudgian and FKS give \(\theta(\sqrt t)\le1.000001\sqrt t\) for every \(t\ge x_0\). In particular the relative bound at \(10^{19}\) is below \(10^{-6}\), as is row 58. For all other roots \(\theta(y)\le y\log4<1.4y\) by the elementary primorial bound. To see this, for odd \(n=2m+1\) the primes from \(m+2\) to \(2m+1\) divide \(\binom{2m+1}{m}\le2^{2m}\), since the two middle coefficients coincide. Induct from \(m+1\), and for even \(n>2\) use \(n\#=(n-1)\#\). This covers real \(y\) by taking floors. The nonsquare contribution is at most \(1.4t^{1/3}+(1.4/\log2)\log(t)t^{1/4}\). Lemma 10 supplies the square and cube integrals. For the rest integrate \(e^{-3v/4}(1+1/v)\) from \(u\) to infinity against \(dv\), bounding \(1/v\le1/u\). After multiplication by \(su\) this gives \((4/3)(u+1)e^{-u/4}\) before the coefficient. The extra \(4/3\) in the parentheses is positive slack. All these expressions decrease from \(a\), except the square polynomial which increases to 2. Equation (7) uses \(2/s<10^{-6}\) after normalization. Finally \(W(u)\le W(a)\) termwise, and Lemma 7 supplies the boundary. \(\square\)

**Theorem 15 (symmetry row).** Without any zero-density estimate, \(c=53.8\) and \(M=41642879777121>2^{45}\) suffice. Without (3) one still obtains 43-free.

*Proof.* Take \(\mathcal W(a)=(1+e^{-a})D_{\rm all}/2\). For each cell \([a,b]\) use (1)-(2) with \(d=.999,K=3,r_0=1.395\), final bin endpoint 1000, and \(L_*=\min(3d,L)\). The mesh respects the upper limit in Lemma 6 since \(1000S(72)<10^{19}\). The first endpoints are
\[
 u_0,40,48,52,53,53.7,53.8 .
\]
The verifier checks positivity of \(L_*-B(a,b)-bS(b)R(a)\) on each and reports a minimum above .0116608, so the support conclusion follows. Above \(c\), partition into steps of .1 through 72. The checked sign \(L_*>B(a,b)\) permits use of the larger right-endpoint denominator. Equation (3) reduces the test to
\[
 M\left(R(a)-\frac{L_*-B(a,b)}{bS(b)}+e^{-a}+\ell(e^a)\right)<1. \tag{8}
\]
Beyond 72 use the pure valuation test of Lemma 5 with \(\ell(M)\ge1/M\), requiring
\[
 M\left(R(a)+\frac{B(a,\infty)}{aS(a)}+\ell(e^a)\right)<1,\qquad a=72. \tag{9}
\]
The two parenthesized upper bounds are respectively below \(2.401371\cdot10^{-14}\) and \(2.084230\cdot10^{-14}\). For the integer near the threshold one must use the unrounded enclosures. The reciprocal of their unrounded maximum exceeds 41,642,879,777,121.996. Repeating (9) at 53.8 gives a reciprocal above 9,339,836,581,499, larger than \(2^{43}\). In this entire argument \(M<e^c\), so the matching is legitimate. \(\square\)

## 7. A mollified Jensen bound for the high zeros

Fix an integer \(V=2^\nu H\), \(\nu\ge0\), and a local mollifier length \(m=10^j\) with \(6\le j\le11\). Set \(N=V\), \(Y=Nm\) in this section. The random variable \(y\) has triangle density
\[
 w_V(y)=V^{-1}(1-|y-3V/2|/V)_+.
\]
It is \(3V/2\) plus the sum of two independent uniforms on \([-V/2,V/2]\). Its characteristic function thus has modulus \((\sin(\lambda V/2)/(\lambda V/2))^2\le\min(1,4/(V^2\lambda^2))\), interpreted as 1 at zero. Define
\[
 M_m(z)=\sum_{r\le m}\mu(r)r^{-z},\qquad F_m(z)=\zeta(z)M_m(z).
\]
At the center \(2+iy\), the absolutely convergent inverse series implies
\[
 |F_m(2+iy)|\ge 1-\zeta(2)\sum_{r>m}r^{-2}\ge1-1.65/m>0.
\]

**Lemma 16 (uniform Euler-Maclaurin truncation).** Write \(z=\sigma+i\tau\) with \(a\le\sigma\le3.35\), \(.65\le a\le.99\), \(\tau=y+h\), \(|h|\le1.35\). Then
\[
 \left|\zeta(z)-\sum_{n\le N}n^{-z}\right|\le20N^{-a}.
\]

*Proof.* Uniformly, \(V/2-1.35>.49V\), \(2.5V+1.35<3V\), and \(\sqrt{3.35^2+(2.5V+1.35)^2}<3V\). These checks at \(H\) persist after division by \(V\). Thus \(|z-1|>.49V,\ |\Im z|<3V,\ |z|<3V\). Euler summation for \(\sigma>0\), \(z\ne1\), gives the difference as
\[
 \frac{N^{1-z}}{z-1}-\frac12N^{-z}
 -z\int_N^\infty(\{t\}-1/2)t^{-z-1}\,dt .
\]
The first two costs are at most \((1/.49+1/2)N^{-\sigma}\). Replace the sawtooth by its Fejer sums, bounded by \(1/2\) by positivity and unit mass of the Fejer kernel. They converge almost everywhere, and \(t^{-\sigma-1}\) is integrable. Each nonzero Fourier coefficient has modulus at most \(1/(2\pi|k|)\). For phase \(\phi=2\pi k t-\tau\log t\), the quotient of the amplitude by \(|\phi'|\) is \(t^{-\sigma}/|2\pi kt-\tau|\), decreasing to zero for either sign of \(k\). A single integration by parts against \(d(e^{i\phi})\) costs its initial value plus its total variation, at most \(2N^{-\sigma}/(2\pi|k|N-|\tau|)\). Sum both signs and use \(6<2\pi\), hence \(3/(2\pi k-3)<1/k\) for all positive integers \(k\). The integral cost in units \(N^{-\sigma}\) is bounded by
\[
 \frac6\pi\sum_{k\ge1}\frac1{k(2\pi k-3)}
 <\frac{2\zeta(2)}{\pi}.
\]
Dominated convergence now returns the original sawtooth. The full constant is bounded by \(100/49+1/2+\pi/3=3.58801387772721\ldots<3.588014<20\). The rounded value 3.5880 is descriptive only. \(\square\)

**Lemma 17 (divisor convolution).** If \(d_k(n)\) counts ordered factorizations into \(k\) positive factors, then \(d_2(n)^2\le d_4(n)\) and
\[
 S_4(X)=\sum_{n\le X}d_4(n)\le XP(\log X),\quad
 P(z)=1+3z+3z^2/2+z^3/6\qquad(X\ge1).
\]

*Proof.* At \(p^e\) the inequality is \((e+1)^2\le(e+1)(e+2)(e+3)/6\), equivalent to \(e(e-1)\ge0\). Multiply over primes. Starting with \(S_1(X)\le X\), convolve with 1. If the previous polynomial is \(P_k\), the function \(P_k(\log(X/t))/t\) decreases on \([1,X]\). Its integer sum is at most its first value plus its integral. Therefore \(P_{k+1}(z)=P_k(z)+\int_0^z P_k(v)\,dv\). From \(1,1+z,1+2z+z^2/2\) this yields the displayed cubic. \(\square\)

**Lemma 18 (mean square).** For \(q=2a-1\), \(0<q<1\), put
\[
\begin{aligned}
 D_{\rm diag}&=2a m^{-q}\left(\frac{P(l)}q+\frac{P'(l)}{q^2}
 +\frac{P''(l)}{q^3}+\frac1{q^4}\right),\qquad l=\log m,\\
 D_{\rm near}&=\frac{12}{V}\frac{P(\log Y)Y^{1-q}}{1-q},\\
 D_{\rm far}&=\frac9{V^2}\left(\frac{Y^{1-a}}{(1-a)^2}\right)^2,\qquad
 D_{\rm rem}=20N^{-a}\frac{m^{1-a}}{1-a}.
\end{aligned}
\]
Then for fixed displacement \((\sigma,h)\) as in Lemma 16,
\[
 \|F_m(\sigma+i(y+h))\|_{L^2(w_V)}
 \le\sqrt{1+D_{\rm diag}+D_{\rm near}+D_{\rm far}}+D_{\rm rem}.
\]

*Proof.* The polynomial \((\sum_{n\le N}n^{-z})M_m(z)=\sum_{n\le Y}c_n n^{-z}\) has \(c_1=1\), \(c_n=0\) for \(2\le n\le m\) by Mobius inversion since \(m\le N\), and \(|c_n|\le d_2(n)\). The diagonal beyond 1 is at most
\[
 \sum_{n>m}d_4(n)n^{-2a}
 \le 2a\int_m^\infty S_4(t)t^{-2a-1}\,dt
 \le 2am^{-q}\int_0^\infty P(l+w)e^{-qw}\,dw.
\]
The negative lower endpoint was discarded. Integrating the cubic gives \(D_{\rm diag}\).

For ordered pairs \(n/2\le r\le2n,\ r\ne n\), symmetrize with \(2AB\le A^2+B^2\), taking \(A=|c_n|n^{-\sigma}\), \(B=|c_r|r^{-\sigma}\). The kernel sum at fixed \(n\) uses \(|\log(r/n)|\ge |r-n|/\max(r,n)\). Since \(\sum_{k\ge1}\min(1,(c/k)^2)\le\int_0^\infty\min(1,(c/t)^2)\,dt=2c\), the smaller and larger neighbors cost at most \(4n/V\) and \(8n/V\) respectively. Partial summation gives
\[
 \sum_{n\le Y}n^{-q}d_4(n)
 \le P(\log Y)\left[Y^{1-q}+q\int_1^Y t^{-q}\,dt\right]
 \le P(\log Y)Y^{1-q}/(1-q).
\]
This proves the near bound. The other pairs have kernel at most \(4/(V^2(\log 2)^2)<9/V^2\). Bounding absolute coefficients through the original two factors and integrating \(t^{-a}\) from 0 gives \(\sum |c_n| n^{-\sigma}\le Y^{1-a}/(1-a)^2\), proving the far bound. Lemma 16 times \(|M_m(z)|\le m^{1-a}/(1-a)\) gives the remainder. Apply the \(L^2\) triangle inequality. \(\square\)

**Lemma 19 (uniformity in height).** Each term in Lemma 18 is bounded above by its value at \(V=H\).

*Proof.* The diagonal is constant, the far and remainder terms scale as \(V^{-2a}\) and \(V^{-a}\). The logarithmic derivative of the near term with respect to \(\log V\) is \(P'(\log Y)/P(\log Y)-q\). Since \(3P(z)-zP'(z)=3+6z+3z^2/2>0\) for \(z>0\),
\[
 P'(\log Y)/P(\log Y)\le 3/\log Y\le3/\log(Hm)<q .
\]
Both inequalities are checked in Arb for each \(i=650,\ldots,990\), \(a=i/1000\), \(j=6,\ldots,11\). \(\square\)

**Lemma 20 (averaged Jensen inequality).** Fix \(b=k/1000\), \(800\le k\le999\), \(650\le i\le990\), \(i<k\), and \(j\) as above. Put \(R=2-i/1000\), \(w=\sqrt{R^2-(2-b)^2}\), \(\mu=.49\cdot 2w^3/(3R^2)\). With the four terms evaluated at \(H\) and \(a=i/1000\) define
\[
 L(i,j)=\tfrac12(\sqrt{1+D_{\rm diag}+D_{\rm near}+D_{\rm far}}+D_{\rm rem})^2
 -\tfrac12-\log(1-1.65/m),\qquad
 L_*(i,j)=\min_{650\le i'\le i}L(i',j).
\]
Let \(s_0=0\) and for \(1\le r<128\) round \(1000(1-\cos(\pi r/128))\) downward to an integer \(s_r\), using the lower endpoint of its Arb enclosure. Set
\[
 C(i,j)=\frac1{128}\sum_{r=0}^{127} L_*(\min(990,i+s_r),j).
\]
Then
\[
 \sum_{\substack{|\gamma|>H\\ \beta\ge b}}\gamma^{-2}
 \le \frac{4C(i,j)}{\mu H}. \tag{10}
\]

*Proof.* The disk centered at \(2+iy\) of radius \(1.01\le R\le1.35\) avoids the zeta pole, by the ordinate estimates in Lemma 16. Jensen's formula equates the sum of \(\log(R/\text{distance})\) over interior zeros of \(F_m\) to its mean log modulus on the circle minus the center log modulus. Boundary zeros have contribution zero, by the limiting form of Jensen's formula. The center is nonzero by the inverse series. For fixed \(V\) take a finite upper bound \(K_V\) for \(\log |F_m|\) on the compact set of all these circles. Tonelli applies to \(K_V-\log|F_m|\), a nonnegative measurable function, allowing the two averages in either order. The center lower bound and Jensen inequality bound its double integral from above, so there is no infinite subtraction.

The displacement on the circle, measured from its leftmost point, has real part \(\sigma=i/1000+R(1-\cos\theta)\) and imaginary offset of magnitude at most \(R\). On each of the 128 equal subintervals of either semicircle, in order from the left, \(\sigma\ge(i+s_r)/1000\), using \(R\ge1\). Each weaker lower bound is also legitimate. The inequality \(\log t\le(t^2-1)/2\), Lemmas 18-19 and the center estimate give exactly the upper bound \(C(i,j)\) on averaged Jensen mass. The two semicircles each have half the normalized measure.

A zero with \(\beta\ge b,\ V<\gamma\le2V\) contributes whenever \(|y-\gamma|<w\). Here \(0<w<2\) and the density is at least \((1/2-w/V)/V\ge .49/V\). Its log weight is at least
\[
 \frac{w^2-(y-\gamma)^2}{2R^2}
\]
by \(-\log t\ge1-t\) applied to squared relative distance. Integrating the parabola from \(-w\) to \(w\) yields at least \(\mu/V\). Multiplicities count, and any extra mollifier zeros contribute nonnegatively. There are therefore at most \(VC(i,j)/\mu\) such zeros. Divide by \(V^2\), sum \(1/(2^\nu H)\) over \(\nu\ge0\), then include conjugates. This gives \(2\cdot2=4\) in (10). \(\square\)

**Lemma 21 (upper Darboux sum).** Let \(D_k\) be the minimum of \(D_{\rm all}\) and the values (10) tested at \(k\). With \(w_k=\exp(-(1000-k)a/1000)\),
\[
 W(u)\le W(a)\le
 \mathcal W(a)=w_{800}D_{\rm all}+\sum_{k=800}^{999}(w_{k+1}-w_k)D_k
 \quad(u\ge a).
\]

*Proof.* The function of \(\beta\) is increasing. Majorize it by \(w_{800}+\sum_{k=800}^{999}(w_{k+1}-w_k)\mathbf1_{\{\beta\ge k/1000\}}\). Below .800 the first term suffices. Else telescoping gives the right endpoint of the corresponding interval, including 1 in the last interval. Sum against the positive weights \(\gamma^{-2}\). The first inequality follows from monotonicity in \(u\) before any discretization. The verifier tests \(i=\max(650,k-125),\max(650,k-125)+3,\ldots<\min(k,991)\) and all six \(j\). Each test is valid independently, so there is no assumption of optimality in this search. \(\square\)

At \(u=64.4\) and \(u=72\), the ratios of the certified symmetry upper bound to the Jensen upper bound are \(196.5\times\) and \(275.8\times\), respectively. Each pair bounds the same unknown \(W(u)\). The ratios describe the estimates alone.

## 8. Tier 3 and conclusion

**Theorem 22 (Jensen row).** The last row of Theorem 1 holds.

*Proof.* Substitute Lemma 21 into Lemma 14. The support cells have consecutive endpoints
\[
 u_0,\ 40,\ 48,\ 54,\ 58,\ 61,\ 62,\ 63,\ 64,\ 64.3,\ 64.38,\ 64.4.
\]
Use the same \(d,K,r_0,b_{\rm mesh}\) as in Theorem 15. The verifier computes
\[
 \min_{\rm support\ cells}\{L_*-B(a,b)-bS(b)R(a)\}>0.0040001891 .
\]
For \(64.4<u\le72\) the 76 intervals of length .1 satisfy \(L_*>B(a,b)\) and the maximum parenthesis of (8) is below \(7.844667\cdot10^{-17}\). At \(72\) the parenthesis of (9) lies in
\[
 [8.213001442133268795520,\ 8.213001442133268795522]\cdot10^{-17}.
\]
The reciprocal of the larger cost exceeds \(12175816685845571.96\). The integer \(M=12175816685845571\) satisfies both strict inequalities with \(2^{53}<M<e^{64.4}\). Thus Lemmas 2-5 give both desired inequalities. The absolute range follows from
\[
 \log_{10}\log_{10} N(c)
 =\frac{\log\theta(e^c)-\log\log 10}{\log10}
 \ \ge\frac{c+\log(1-\epsilon(c))-\log\log10}{\log10}
 >27.60634894585762
\]
at \(c=64.4\). For the frozen rows take \(1.95/S(c)\) at the single endpoint instead. This completes Theorem 1. \(\square\)

### Arithmetic of the certificates

The verifier stores the 202 decimal rows as strings, sets 384-bit Arb precision, and refuses optimized Python. The 202 decimal rows are transcribed directly from Tables 2 and 3 of Fiori, Kadiri, and Swidinsky (2023) and independently cross-checked against the published paper text. Each cell endpoint other than the symbolic initial \(u_0\), each mesh endpoint, and every coefficient are integers or rational pairs. The fine frozen generator rounds the crossing and inverse-square spacing to decimal rationals. In the extended certificates integer 128th roots give the geometric positions rounded down to 20 decimal places. Specifically the scaled integer at step \(i\) is the largest \(n\) with \(n^{128}\le(10^{20}\cdot1.395)^{128-i}(10^{20}\cdot1000)^i\). The terminal position is exactly 1000. A coefficient is the lesser of the rounded-down \(.999999/g_a(e_i)\) and \(d r_0^2-i/10^{20}\). The generator's proposals have no authority in verification. The verifier reconstructs each rational, checks adjacent endpoints for exact equality, and tests both branch inequalities and monotonicity in Arb, including the first bin. No approximate equality of balls is used to connect cells. In the Jensen search the minima are interval minima. The angular floor starts from a binary floating-point candidate. The verifier decreases it as needed and proves the resulting lower bound in Arb.

The two extended certificates contain 188 and 87 cells respectively, with 128 bins per cell. The six negative controls in `verification/verify_all.py` require these specific failures, with zero-based indices. Increasing the Jensen cutoff by one fails (9) at 72. Increasing the symmetry cutoff by one fails (8) in cell 74. The fine frozen test rejects \(2^{35}\) at the tail threshold. A symmetry height of \(3\cdot10^{11}\) fails the support margin in cell 2. Adding .01 to the first Jensen coefficient violates monotonicity in bin 0. Starting at 1423 fails the upper bound just before 1427. The regression at 1426.9 is a separate positive check of the counterexample.

## 9. Scope and independent formal route for 34-free

The Lean project uses a second analytic bound for the same compact mesh. This avoids formalizing the FKS table quadrature in (5). The only hypothesis of the two 34-free results beyond the integer and free-class restrictions is the proposition **Robin.Published**. It collects published estimates and two derived inputs, the repaired Büthe bound of Lemma 6 and unconditional convergence for the integrated identity. They are not Lean axioms and the project does not reprove the cited literature or its large computations.

The finite assertion in Lemma 2, Rosser-Schoenfeld (4.20) with the Mertens constant expanded, their Theorem 12, the repaired Buthe bounds, Platt-Trudgian Corollary 1 and FKS row 58 are used explicitly. The common zero index in **Published.zeros** includes both signs and multiplicities. Its fields give the strip, the verified height, a weakened Hadamard bound .05 for any finite on-line subset, the HSW count weakened to \(V\log V\) for any finite subset of height at most \(V\ge3\cdot10^{12}\), and a classical integrated identity. For the count, twice the HSW main term is at most \(V\log V/\pi\) and twice the error is below \(2\log V\) in this range. For the identity compare Nicolas (1983), equations (13), (17) and (18). Lemmas 9 and 12 replace the RH-dependent step (14) unconditionally. Lemma 9 supplies the integrated explicit formula and Lemma 12 justifies passage to the limit by a summable inverse-square majorant. Explicitly, with \(v=\log t\) and \(g(v)=1/v+1/v^2\),
\[
 \int_x^\infty(t-\psi(t))f(t)\,dt
 =J_1(x)+\sum_\rho\int_u^\infty g(v)\Re(e^{(\rho-1)v}/\rho)\,dv,
 \qquad J_1(x)\le 2/(xu).
\]
Absolute integrability of the oscillating integral follows from FKS for the theta error and the positive prime-power majorant below. The individual transformed terms form an absolutely convergent series by Lemma 12. Thus the sum can be taken over arbitrary finite subsets tending to the full index set. The **Nicolas** field uses this identity and convergence, without a hypothesis on the size of the zero sum.

For clarity, these are the estimates carried out in Lean.

1. The boundary comparison follows twice from \(\log b-\log a\ge b-a\) when \(0<a\le b,\ a+b\le2\), obtained from the first term of the logarithmic ratio series. Apply it first to \(1-\epsilon,1+\delta\), then to the two positive arguments of the outer logarithm. The inequality \(\log z\ge1-1/z\) gives the numerical envelope \(10^{-13}\) for \(\epsilon=10^{-6},u\ge31\).
2. Mathlib's Costa-Pereira bound gives \(\psi(t)-\theta(t)\le\psi(t^{1/2})+\psi(t^{1/3})+\psi(t^{1/5})\). Rosser-Schoenfeld \(\psi(y)\le1.03883y\) and \(t^{1/6}\ge167\) give \(1.07\sqrt t\) as an upper bound. The derivative of \(-2.14/(\sqrt t\log t)\) dominates \(1.07\sqrt t f(t)\), proving an integral allowance \(2.14/(su)\).
3. Integrate each transformed zero term by parts on a finite interval, using primitive \(\Re(e^{(\rho-1)v}/(\rho(\rho-1)))\) for the wave. Since \(g\) decreases, both endpoints plus its total variation cost \(2g(u)e^{-(1-\beta)u}/(|\rho||1-\rho|)\). The bound passes to the infinite interval. The dyadic count in \((V,2V]\) costs at most \(2\log(2V)/V\) in inverse-square mass. Induction gives \(4(\log V+2)/V\) for every finite union starting at \(V\), by \(\log2<1\). Starting at \(3\cdot10^{12}\) gives at most \(5\cdot10^{-11}\). The total oscillation allowance including \(J_1\) is \(0.11/(su)+4\cdot10^{-12}\).
4. The concrete envelope is therefore \(2.25/(su)+41/10^{13}\). Its normalized value below 41.8 is less than 2.68 using \(s\le1.4\cdot10^9\). Above 41.8 use \(s\ge1.1\cdot10^9\) and the cost \(\ell(x_0)\) to compare with \(\ell(2^{34})\). The same six coefficients in Section 5 work uniformly over all three compact intervals. One universally quantified mesh proof covers their union. The compact cover is explicitly recorded by **compactRanges**, **compact_cover** and **compact_row**. A Lucas certificate proves primality of \(x_0\). This proves the numerical structure independently of the JSON parser.

The formal statements **theorem_34free_robin** and **theorem_34free_lagarias** have no remaining numerical parameter. The formal **theorem_45free_simultaneous** and **theorem_53free_simultaneous** require both `Robin.Published` and `Robin.JointChecks` at their stated parameters. The latter includes the cap order, the bound on `M`, the support cells, the adjusted cells with \(E\) replaced by \(E-1/M+\ell(x)+1/x\) up to 72, and the pure far comparison. Sections 6-8 justify the estimates analytically and the Arb verifier checks the finite inequalities. The Lean project proves the bijection, the distinguished loss in both cases, the withheld minimum, the joint budget and its consequences. It also proves the paired-sum inequality given the reflected sums. The extended numerical estimates and the Jensen analysis remain outside Lean.

### Reproduction

Use Python with `python-flint >= 0.9.0` and the pinned Lean and Mathlib `v4.36.0`. The pinned Lean toolchain was unavailable for v1.0.1, so the build and kernel replay below remain unverified for this revision. Run from the repository root.

~~~sh
python3 -B verification/verify_all.py
python3 -B verification/verify_frozen_optimum.py
lake build
lake env lean Robin.lean
for mod in Robin.Base Robin.Factors Robin.Reduction Robin.Bins Robin.Tail \
           Robin.Main Robin.Analytic Robin.Prime Robin.Mesh Robin.Bridge \
           Robin.Kernel Robin.Powers Robin.Oscillation Robin.Zeros Robin.Compact \
           Robin.Published Robin.Simultaneous; do
  lake env leanchecker -v "$mod" || exit 1
done
shasum -a 256 -c SHA256SUMS
~~~

The standalone verifier checks all four JSON certificates in `certificates/` (including their SHA-256 digests), certifies primality of \(x_0\) via a deterministic Lucas chain, verifies the repaired Buthe range \([1427, 10^{19}]\), computes the explicit mollified Jensen zero-density bounds (Lemmas 16-21), and confirms rejection of all six hostile negative controls. The second script checks the numerical inequalities of Theorem 11. The file `Robin.lean` requests 42 dependency reports and prints the four principal theorem types.

## References

1. G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann*, J. Math. Pures Appl. 63, 187-213.
2. J. C. Lagarias (2002), *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly 109(6), 534-543.
3. J. B. Rosser and L. Schoenfeld (1962), *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6, 64-94.
4. J.-L. Nicolas (1983), *Petites valeurs de la fonction d'Euler*, J. Number Theory 17, 375-388.
5. J. Buthe (2018), *An analytic method for bounding \(\psi(x)\)*, Math. Comp. 87(312), 1991-2009 (`arXiv:1511.02032`).
6. T. Morrill and D. J. Platt (2021), *Robin's inequality for 20-free integers*, Integers 21, #A28.
7. D. J. Platt and T. S. Trudgian (2021), *The Riemann hypothesis is true up to \(3\cdot 10^{12}\)*, Bull. Lond. Math. Soc. 53(3), 792-797 (`arXiv:2004.09765`).
8. E. Hasanalizade, Q. Shen, and P.-J. Wong (2022), *Counting zeros of the Riemann zeta function*, J. Number Theory 235, 219-241 (`arXiv:2107.06506`).
9. Fiori, Kadiri, and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, *Research in Number Theory* 9, 63 (2023), [doi:10.1007/s40993-023-00454-w](https://doi.org/10.1007/s40993-023-00454-w).
10. Axler, *On Robin's inequality*, *The Ramanujan Journal* 61, 909-919 (2023), [doi:10.1007/s11139-022-00683-0](https://doi.org/10.1007/s11139-022-00683-0).
11. Assani, Chester, and Paschal, [*On Robin's Inequality and the Kaneko-Lagarias Inequality*](https://math.colgate.edu/~integers/aa86/aa86.pdf), *Integers* 26, A86 (2026).
12. W. Lyle (2026), *Unconditional 32-Free Robin and Lagarias Bounds*, v1.0.0, `https://github.com/waydelyle/robin-lagarias-32free-bounds`, Zenodo DOI `10.5281/zenodo.25766347` (superseded by the present work).
