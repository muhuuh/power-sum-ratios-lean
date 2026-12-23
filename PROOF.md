# Strict log-convexity of ratios of consecutive power sums

**Lean 4.37.1 verification branch.** Compare the [four statements](lean/Statement.lean) with the proofs in [Strict.lean](lean/Strict.lean) and [Second.lean](lean/Second.lean) using [Comparator](VERIFY.md). The text and line links below follow the [published Lean 4.33.1 edition](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/README.md).

[Homepage and animation](README.md) · [Illustrated guide](ONE_PAGER.md) · [Proof at a glance](#proof-at-a-glance) · [Two recursions](#two-recursions-in-the-number-of-terms) · [Every exponent](#covering-every-exponent) · [Map of the Lean proof](#layout-of-prooflean) · [Verification](VERIFY.md) · [History](HISTORY.md) · [DOI 10.5281/zenodo.25569538](https://doi.org/10.5281/zenodo.25569538)

Let $\sigma_n(x)=1^x+2^x+\cdots+n^x$. **For every integer $n\ge2$, the function $x\mapsto\log\bigl(\sigma_{n+1}(x)/\sigma_n(x)\bigr)$ is strictly convex on $\mathbb R$.** This is the first form of Conjecture 1 in the [2005 report](https://ir.cwi.nl/pub/10943) of van de Lune and te Riele. The non-strict statement answers [MathOverflow 107534](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr).

This page contains the full argument. The [homepage](README.md) explains the result and the idea of the proof without most of the technical detail.

## What Lean checked

| Status | Claims |
|---|---|
| Checked by Lean, `Proof.lean` | Log-convexity (non-strict) of $\sigma_{n+1}/\sigma_n$ for every $n\ge2$ and every real $x$ |
| Checked by Lean, `Strict.lean` | Strict log-convexity on $\mathbb R$; the Alzer–Jagers ratio strictly increases over all nonzero exponents; $P_n(r)$ strictly decreases for $r>1$, which is Gao's form of Bennett's question ([Consequences](#consequences)) |
| Checked by Lean, `Second.lean` | The second conjecture of the 2005 report is false for every $n\ge1$ ([proof](#the-second-conjecture-is-false)) |
| Pen-and-paper, not formalized | $(\log Q_n)''>0$ for $n\ge4$ and $x\le-1$ (the [worked case](#worked-case-negative-exponents)); the normalized ratio, the value of the Alzer–Jagers ratio at exponent zero, and Bennett's question in his own terms ([Consequences](#consequences)) |
| Numerical or heuristic, not used by the proof | The margins and expansions in [Where the difficulty lies](#where-the-difficulty-lies) |

## Statement

Write $Q_n(x)=\sigma_{n+1}(x)/\sigma_n(x)$ and $F_n(x)=\log Q_n(x)$. Both power sums are positive, so $F_n$ is defined on all of $\mathbb R$. The Lean target is convexity of $F_n$. [Statement](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Statement.lean#L45) · [Positivity of the sums](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1298) · [Checked theorem](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9521)

```lean
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x))
```

## What is new

The second derivative of $\log\sigma_n$ is a weighted variance. This is standard, and it is the starting point of **fedja**'s 2021 MathOverflow answer. That answer reduces the problem to monotonicity in $n$ of a ratio of trapezoid sums. It then sketches a proof for large exponents through Fourier coefficients and a contour argument, but stops before the contour is built and does not treat $x\le0$. Our proof does not build on that answer. Our $E_N$ (below) is also equivalent to monotonicity of a ratio, but a different one: $E_N$ says that $\varphi(m)=\sqrt{\sigma_{m-1}}\cdot\log\frac{m}{m-1}\big/\bigl(\sqrt{\sigma_m}-\sqrt{\sigma_{m-2}}\bigr)$ does not decrease from $m=N-1$ to $m=N$. It involves only power sums and a single logarithm, not trapezoid sums of $z^x\log^2z$.

Our proof is new in three ways.

1. **It is complete and machine-checked.** It proves strict log-convexity for every $n\ge2$ and every real $x$.
2. **It uses a different reduction for large exponents.** Two exact recursions in the number of terms reduce log-convexity, at a fixed $x$, to one inequality $E_N$ among four consecutive power sums $\sigma_{N-3},\ldots,\sigma_N$. The logarithmic weights drop out. After normalization, $E_N$ is monotone in one sum, so a single upper bound on that sum suffices. See [Two recursions](#two-recursions-in-the-number-of-terms).
3. **It certifies the tight cases inside the kernel.** Where the margin vanishes asymptotically, the needed polynomial inequalities are checked by exact integer arithmetic in Lean's kernel. The tools are Kronecker-packed coefficient tests, interval covers, and dyadic box subdivisions.

## Proof at a glance

1. **Variance identity.** $F_n''(x)$ is the gain in weighted variance when point number $n+1$ is added. Its sign is the sign of one numerator $D=(1+2S)A^2-S(1+S)B$, called `Fnf` in Lean. [`Fnf`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1269) · [`var_mono`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1303) · [`main_of_Fnf`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1357)
2. **Small cases.** For $n=2,3$, explicit inequalities in $2^x,3^x,4^x$ hold for every real $x$. [`D3_sum`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2064) · [`D4_sum`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2077)
3. **Recursions.** At a fixed $x$, if $E_M$ holds for every $M$ with $5\le M\le N+1$, then log-convexity holds for every list of up to $N+1$ terms. [`C_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1434) · [`LD_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1495) · [`C_all'`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1609) · [`G_all_of_E`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2246)
4. **Six exponent ranges.** For $n\ge4$, each range of $x$ gets its own estimate, either directly for $D$ or for $E_N$. [Final case split](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9505)
5. **Certificates.** In the tightest regions, polynomial sign conditions are verified by computation in the kernel and transferred back by proved soundness lemmas. [`dec_sound`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6842) · [`chk_sound`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L8240)

## The variance identity

The second derivative of $\log \sigma_n(x)$ is the variance of $\log k$ under weights proportional to $k^x$. So $F_n''(x)$ is the change in this variance when term number $n+1$ is appended. Rescale the old weights to $w_k=(k/(n+1))^x$ and replace $\log k$ by the gap $d_k=\log((n+1)/k)$. Appending the new term adds weight $1$ at gap $0$.

Set $S=\sum w_k$, $A=\sum w_k d_k$, and $B=\sum w_k d_k^2$ over $1\le k\le n$. The old variance is $B/S-(A/S)^2$, and the new one is $B/(S+1)-(A/(S+1))^2$. Subtracting gives

$$
F_n''(x)=
\frac{(1+2S)A^2-S(1+S)B}{S^2(S+1)^2}.
$$

[![Top: the numbers 0 and 10 have variance 25, which drops to 24.7 when 11 joins. Bottom: log 1 and log 2 with weights 1 and 2 have variance 0.107, which rises to 0.155 when log 3 joins with weight 3.](figures/spread.png)](figures/spread.py)

The numerator is Lean's `Fnf n x`. The denominator is positive, so it is enough to prove `Fnf n x ≥ 0`.

**Why the sign needs a proof.** Normalize the old weights to a probability distribution on the gaps. Let $\mu=A/S$ be its mean, $v=B/S-\mu^2$ its variance, and $p=1/(S+1)$ the mass of the new point at zero. The new variance is $(1-p)v+p(1-p)\mu^2$, so

$$
F_n''(x)=p\bigl((1-p)\mu^2-v\bigr).
$$

Adding a point can lower the variance. With equal weights, the variance of $0,10$ is $25$, but that of $0,10,11$ is $74/3$. The proof has to use the particular gaps and weights to show $v\le(1-p)\mu^2$.

## Two recursions in the number of terms

Fix $x$ and write $\sigma_j=\sigma_j(x)$, $\tau_j=\sum_{k\le j}k^x\log(j/k)$, and $\rho_j=\sum_{k\le j}k^x\log^2(j/k)$, with $\tau_1=\rho_1=0$. Log-convexity at $N=n+1$ terms is $G_N\ge0$, where

$$
G_N=(\sigma_N+\sigma_{N-1})\tau_N^2-\sigma_{N-1}\sigma_N\rho_N=(n+1)^{3x}\cdot\texttt{Fnf}\ n\ x .
$$

[`G`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1393) · [`G_eq_Fnf`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1573)

**First recursion.** Since $\tau_{j+1}=\tau_j+\sigma_j\log\frac{j+1}{j}$ and similarly for $\rho$, one has the exact identity

$$
\sigma_{N-1}G_{N+1}=\sigma_N\bigl(\sigma_{N-1}\tau_{N+1}^2-\sigma_{N+1}\tau_N^2\bigr)+\sigma_{N+1}G_N .
$$

So $G_N\ge0$ and $D_N:\ \sigma_{N+1}\tau_N^2\le\sigma_{N-1}\tau_{N+1}^2$ give $G_{N+1}\ge0$. [`C_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1434)

**Second recursion.** $D_N$ follows from the linear form $L_N:\ \tau_N\le\sqrt{\sigma_{N-1}/\sigma_{N+1}}\cdot\tau_{N+1}$. Substituting the recursion for $\tau$ shows that $L_j$ passes to $L_{j+1}$ whenever

$$
\mathrm{Econd}(j):\quad \log\tfrac{j+1}{j}\ \sigma_j\Bigl(1-\sqrt{\tfrac{\sigma_j}{\sigma_{j+2}}}\Bigr)\ \le\ \log\tfrac{j+2}{j+1}\ \sqrt{\tfrac{\sigma_j}{\sigma_{j+2}}}\ \sigma_{j+1}\Bigl(1-\sqrt{\tfrac{\sigma_{j-1}}{\sigma_{j+1}}}\Bigr).
$$

[`Econd`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1460) · [`LD_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1495)

**Indexing.** We follow the file and write $E_N$ for $\mathrm{Econd}(N-2)$, the inequality among $\sigma_{N-3},\ldots,\sigma_N$. The step from $N$ to $N+1$ terms uses $L_N$, which in turn needs $E_M$ for every $M\le N+1$. The chain starts from the explicit cases $n=2,3$ (`D3_sum`, `D4_sum`). So at a fixed $x$, the inequalities $E_N$ for all $N\ge5$ give log-convexity for every $n$. Alternatively, one can use $E_N$ up to some $N_0(x)$ and prove $G_N\ge0$ directly above it. [`C_all'`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1609) · [`G_all_of_E`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2246)

**Why $E_N$ is easier to certify.** It involves only four power sums and no logarithmic weights. Normalize by $N^x$ and write $S=\sigma_{N-1}/N^x$, whose two largest terms are $a_1=(1-1/N)^x$ and $a_2=(1-2/N)^x$. With $a_1,a_2$ kept exact, $E_N$ is monotone in $S$, so an upper bound on $S$ is all that is needed. Rationalizing the square roots turns it into a polynomial sign condition, together with a side condition (`hF3`) that holds with room to spare. [`Gam`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3152) · [`Pol`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3154) · [`gen_of_pol`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3312) · [`hU_of_Gam_Su`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3254)

**Why the $E$-route starts at $x=3$.** The upper bounds on $S$ used here come from Euler–Maclaurin-type estimates that are stated for $x\ge3$ (`S_em2`, `S_ems2`). Below that, the proof bounds $D$ directly. For $x\le0$ that is also the easier route, because $D$ has a large relative margin there (see [Where the difficulty lies](#where-the-difficulty-lies)).

## Covering every exponent

The final assembly treats $n=2,3$ with `D3_sum` and `D4_sum` in every range. For $n\ge4$ it splits the exponents as follows, and each boundary point belongs to both adjacent ranges. [Final case split](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9505)

| Exponent range | Mathematical argument | Lean |
|---|---|---|
| $x\le-1$ | Direct bound on $D$ from a harmonic-sum estimate at $x=-1$. See the [worked case](#worked-case-negative-exponents). | [`fnf_neg`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3030), [`G_neg`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3104) |
| $-1\le x\le0$ | Where $(x+1)\log(n+1)\ge1$, direct bounds on $S,A,B$. Next to $-1$, with $L=\log(n+1)$, the inequality $B\le\kappa LA$ is carried over from $x=-1$, with $\kappa$ fixed by its value there (`K1_transfer`). This reduces the strip to one inequality at $x_1=-1+1/L$, which is proved with trapezoid and midpoint bounds and a degree-8 polynomial certificate in $1/L$. | [`stripBand`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3569), [`F_of_K`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3814), [`endpoint`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L4676), [`fnf_band`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9468) |
| $0\le x\le2$ | Direct bounds on $S,A,B$ from Euler–Maclaurin-type comparisons of the sums with integrals, in two strips | [`strip01`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L513), [`stripF12`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1030), [`fnf_02`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2094) |
| $2\le x\le3$ | The same method on one more strip | [`strip23`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L4189), [`slot_23`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9426) |
| $3\le x\le10$ | $E_N$ for $5\le N\le22$, from the shifted Euler–Maclaurin bound on $S$ with interval certificates. Direct strips for $N\ge23$. | [`region_a`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6307), [`stripI`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L5440), [`stripII`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L5314), [`G_s3`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9488) |
| $x\ge10$ | $E_N$ for every $N\ge5$, in four sub-regimes (below) | [`econd_geX`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9477) |

For $x\ge10$, the sub-regimes depend on $N$ and $\theta=x/N$:

| Sub-regime | Upper bound on $S$ | Lean |
|---|---|---|
| $x\ge3N$ | The top terms dominate, and the rest is bounded by a geometric series. | [`econd_chi`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2799) |
| $N\le22$ | Shifted Euler–Maclaurin bound $S\le a_1+a_2+a_2\bigl(\tfrac{N-2}{x+1}-\tfrac12+\tfrac{x}{12(N-2)}\bigr)$, with interval certificates for each $N$ | [`S_ems2`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3119), [`region_a`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6307) |
| $N\ge23$, $x^3\le40N^2$ | The same bound, with cell certificates in packed integer arithmetic | [`region_b`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L7812), [`cell_econd`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L7569) |
| $N\ge23$, $x^3\ge40N^2$ | A Gaussian-corrected geometric bound on the terms below the top two, $(1-j/N)^x\le a_1^j(1-v+v^2/2)$ with $v$ cubic in $j$, with dyadic box certificates | [`S_ug`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L7976), [`econd_box`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9081), [`slot_main`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9281) |

## Worked case: negative exponents

This is the easiest region, and it fits on a page. Put $N=n+1$, $L=\log N$, and $c=L(2N-1)/(4N)$, and let $n\ge4$ and $x\le-1$. Let $\ell(x)=\sum_{k=1}^n k^x\log(k)/\sigma_n(x)$ be the weighted mean of $\log k$. Its derivative is the variance of $\log k$, so $\ell$ is nondecreasing. At $x=-1$ the harmonic-sum estimate `base_neg` gives $\ell(-1)\le c$. Thus $\ell(x)\le c$, and the weighted gap sum satisfies $A=S(L-\ell(x))\ge S(L-c)$. The Lean proof reaches the same bound differently: it compares each term with its value at $x=-1$ (`pointwise`) and then applies `base_neg`. [Harmonic-sum estimate](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2963) · [Termwise comparison](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2855) · [Negative-exponent branch](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3030)

Every gap lies in $[0,L]$, so $B\le LA$. The $k=1$ weight is $N^{-x}\ge N$, which gives $S\ge N$. For the numerator $D=(1+2S)A^2-S(1+S)B$, these two bounds give

$$
\begin{aligned}
D &\ge A\bigl((1+2S)A-LS(1+S)\bigr) \\
  &\ge AS\bigl(LS-(1+2S)c\bigr) \\
  &=\frac{ASL}{4N}(2S-2N+1)>0.
\end{aligned}
$$

The Lean proof needs only $D\ge0$. The same estimates give a positive margin, so $F_n''(x)>0$ for $n\ge4$ and $x\le-1$. This last step is a pen-and-paper deduction from the Lean estimates and is not formalized. [Algebraic core](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3017) · [Lower bound on the sum](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3047)

## Where the difficulty lies

The numbers in this section come from numerical exploration and a heuristic expansion; the formal proof does not use them. We measure the slack in $D\ge0$ by $D/((1+2S)A^2)$.

- **Negative exponents are comfortable.** For $n$ up to 400 the relative slack is about $0.34$ at $x=-1$ and between $0.13$ and $0.33$ at $x=-0.5$.
- **Positive exponents are tight.** At every fixed $x$ from about $1.5$ upward, the slack decays like $n^{-2}$ (the slack times $n^2$ is between about $0.26$ and $0.50$ at $x=2,2.5,3,5$). Near $x\approx n$ it decays like $n^{-1}$.
- **$E_N$ is a near-exact balance.** With purely geometric weights, $E_N$ would fail by a term of order $1/N$, because $\log\frac{j+1}{j}>\log\frac{j+2}{j+1}$. It holds only because the actual weights $(k/N)^x$ deviate from a geometric sequence by a term of the same order. A heuristic first-order expansion suggests a relative margin of about $\nu(\theta-\nu)^2/12=\nu^3(x-1)^2/12$, with $\nu=1/N$ and $\theta=x/N$. At $x=2$ and $x=3$, for $N$ from 50 to 400, this matches the computed margin to within a few percent.

So the bounds on $S$ must be exact to second order, and at moderate $N$ to third order. This is why the moderate-to-large exponents took the largest share of the work and of the file (see [Layout of `Proof.lean`](#layout-of-prooflean)).

## Certificates

In several regions, explicit bounds on the power sums reduce the target to polynomial sign conditions on boxes in two or three variables. The checkers encode integer coefficients by Kronecker substitution, evaluate the packed values exactly, and decode them. Proved soundness lemmas turn a successful check into nonnegativity of the real polynomial on the box. The computations run in Lean's kernel (191 uses of `decide +kernel`), so no external solver is trusted. [Packed-coefficient soundness](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6842) · [Dyadic box soundness](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L8240) · [Example certificate](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9244)

## Scope relative to the 2005 conjecture

The 2005 CWI report states Conjecture 1 in six forms, (A)–(F), and calls them "(obviously) equivalent". Form (A) asks for strict log-convexity of $Q_n$. Form (C) asks for $Q_nQ_n''>(Q_n')^2$, that is $F_n''(x)>0$ at every real $x$. These are not literally equivalent: a strictly convex function can have isolated points of zero curvature. [CWI report, Section 1](https://ir.cwi.nl/pub/10943/10943D.pdf)

- **Form (A)** is checked by Lean. [`strict_log_convexity`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L269) derives it from the main theorem by the argument below.
- **The pointwise form** is proved only in part. The worked case gives $F_n''(x)>0$ for $n\ge4$ and $x\le-1$. The report records the case $x=0$. The remaining cases are open.

**Strictness.** For $n\ge 2$, $F_n$ is real analytic, because each power sum is a positive finite sum of exponentials. If a convex function equals a chord at an interior point, it is affine on that interval, and real analyticity would then make $F_n$ affine on the whole line. But $F_n(x)\to 0$ as $x\to-\infty$, while $F_n(0)=\log((n+1)/n)>0$. So $F_n$ is strictly convex. Analyticity also shows that any zeros of $F_n''$ are isolated. For $n=1$, the same conclusion follows directly from

$$
\frac{d^2}{dx^2}\log(1+2^x)=\frac{(\log 2)^2\cdot2^x}{(1+2^x)^2}>0.
$$

The Lean theorem reads:

```lean
∀ n : ℕ, 2 ≤ n →
  StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x))
```

The two steps of the argument are [a convex analytic function is affine or strictly convex](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L50) and [the function is not affine](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L129). The case $n=1$ is [proved separately](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L213).

## Consequences

Each item says which part Lean checks. The rest is a pen-and-paper deduction from the strict theorem.

- **Normalized ratio (pen-and-paper).** Van de Lune and te Riele give an earlier proof that $h_n(x)=Q_n(x)(n/(n+1))^x$ is strictly decreasing. Log-convexity gives another deduction. The function $\log h_n(x)=F_n(x)-x\log((n+1)/n)$ is strictly convex. Dividing each power sum by its largest summand shows that $h_n(x)\to 1$ as $x\to+\infty$. If a secant slope of $\log h_n$ on some interval $[a,b]$ were nonnegative, strict convexity would make every secant slope to the right of $b$ at least some $\delta>0$. Then $\log h_n(x)\to+\infty$, which contradicts the finite limit. So $\log h_n$ is strictly decreasing.
- **Alzer–Jagers monotonicity (checked by Lean for nonzero exponents).** Alzer and Jagers asked whether the ratio of the power means of $1,\ldots,n+1$ and $1,\ldots,n$ increases with the exponent. The 2005 report identifies this as a consequence of log-convexity and sketches the case $x>0$. For $x\ne0$, the logarithm of this ratio, $[nQ_n(x)/(n+1)]^{1/x}$, is $(F_n(x)-F_n(0))/x=\int_0^1 F_n'(tx) dt$. A differentiable strictly convex function has a strictly increasing derivative, so the integrand strictly increases with $x$ for every $t>0$. The integral form also gives the continuous extension at zero, where the logarithm takes the value $F_n'(0)$. Thus the ratio of power means strictly increases on all of $\mathbb R$. The non-strict version needs only the Lean theorem, because the slopes $(F_n(x)-F_n(0))/x$ of a convex function never decrease. **What was known:** Bennett and, by a different argument, Gao proved the case $x\le1$ in 2007. For $x>1$ we found no earlier proof in the [sources we checked](HISTORY.md#what-can-be-credited-to-this-work). [Lean statement](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L282) · [Prior work](#prior-and-related-work) · [Figure for three lists](figures/power-means.png)
- **Bennett's question on meaningful sequences (Gao's form checked by Lean).** Gao notes that the question is equivalent to $P_n(r)$ decreasing for $r>1$, where $P_n(r)$ is the reciprocal of the ratio above. Lean checks that it strictly decreases there, for every $n\ge1$. [Lean theorem](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L295). The equivalence is not in our Lean files. The same conclusion can be reached directly from Bennett's definition, by hand. For a positive sequence $a$ with averages $C_n=\frac1n\sum_{r\le n}a_r$, put $\alpha_n(p)=\frac1n\sum_{r\le n}(a_r/C_n)^p$. Call $a$ *power meaningful* if, as $n$ grows, $\alpha_n(p)$ never decreases for real $p\notin[0,1]$ and never increases for $0<p<1$. Bennett asked in 2007 whether $(n^s)$ has this property for every $s>1$. It does, for every real $s$. Put $g(x)=F_n(x)-F_n(0)$, the logarithm of $\frac{\sigma_{n+1}(x)}{n+1}\big/\frac{\sigma_n(x)}{n}$. For $a_r=r^s$ one gets $\log(\alpha_{n+1}(p)/\alpha_n(p))=g(ps)-p\cdot g(s)$. Since $g$ is convex and $g(0)=0$, the right-hand side is at least $0$ for $p>1$ and at most $0$ for $0<p<1$. For $p<0$, the point $0$ equals $\frac{1}{1-p}\cdot ps+\frac{-p}{1-p}\cdot s$, so convexity gives $0\le g(ps)-p\cdot g(s)$ again. This uses the Lean theorem for $n\ge2$ and the elementary convexity of $F_1(x)=\log(1+2^x)$ for $n=1$.

## The second conjecture is false

Part II of the 2005 report conjectures that for every fixed $n\ge1$ the function

$$
R_n(x)=\frac{\sigma_{n+1}(x)^2}{\sigma_n(x)\sigma_{n+2}(x)}=\frac{Q_n(x)}{Q_{n+1}(x)}
$$

is log-convex on $\mathbb R$. **This fails for every $n\ge1$, and Lean has checked it.** [Lean theorem](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean#L72) · [CWI report, Part II](https://ir.cwi.nl/pub/10943/10943D.pdf)

**Proof.** Divide each sum by its largest term and write $\sigma_m(x)=m^x(1+t_m(x))$ with $t_m(x)=\sum_{k<m}(k/m)^x$. Then

$$
\log R_n(x)=x\log\frac{(n+1)^2}{n(n+2)}+g(x),\qquad g=2\log(1+t_{n+1})-\log(1+t_n)-\log(1+t_{n+2}).
$$

As $x\to+\infty$, every $t_m(x)$ tends to $0$, so $g(x)\to0$.

First, if $R_n$ were log-convex, then $g\ge0$. In that case $g$ would be convex, because it differs from $\log R_n$ by a linear function. A convex function with a finite limit at $+\infty$ never increases, so it stays at or above that limit. [Lean lemma](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean#L19)

Second, $g(x)<0$ for all large $x$. We have $t_n\ge0$ and $t_{n+1}(x)\le n\bigl(\tfrac{n}{n+1}\bigr)^x$. For $x\ge0$, the last term of $t_{n+2}$ gives $\log(1+t_{n+2}(x))\ge\tfrac12\bigl(\tfrac{n+1}{n+2}\bigr)^x$. Therefore

$$
g(x)\le2n\Bigl(\frac{n}{n+1}\Bigr)^x-\frac12\Bigl(\frac{n+1}{n+2}\Bigr)^x.
$$

Since $\frac{n+1}{n+2}>\frac{n}{n+1}$, the second term wins as soon as $x$ is large enough. This contradicts $g\ge0$. ∎

**Where it fails (numerical).** The second derivative of $\log R_n$ changes sign near $x=6.25$ for $n=1$, $11.19$ for $n=2$, $15.91$ for $n=3$ and $47.68$ for $n=10$. Its negative values are small, at most about $0.0024$ in size for $n=1$ and $0.0000013$ for $n=10$. This may be why the tests in the report did not show it. An exact example is $n=1$ with the exponents $6,7,8$ (see the [homepage](README.md#the-second-conjecture-is-false)).

**The general pattern of the report (pen-and-paper).** Section 6 of Part II asks the same for $m$ steps instead of one or two. In that expression the dominant term of $g$ has the sign $(-1)^{m+1}$. So the same argument excludes log-convexity for every even $m$ and every $n$. For odd $m$ it gives no information. The case $m=1$ is the theorem above.

## Open questions

- **Pointwise strict curvature.** Can one prove $v<(1-p)\mu^2$ for every $n\ge2$ and real $x$? The worked case gives a positive margin for $n\ge4$ and $x\le-1$. For the other ranges, start from the bound that each branch actually returns. A strict polynomial sign result has to survive the transfer back to the variance inequality. The packed-coefficient checker already has a strict mode. [Strict option in the certificate checker](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6842) · [Final case split](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9505)
- **Longer comparisons.** For odd $m\ge3$, the general pattern in Section 6 of Part II of the [2005 report](https://ir.cwi.nl/pub/10943/10943D.pdf) is not excluded by the argument [above](#the-second-conjecture-is-false). The report found exceptions for small $n$ from $m=5$ on.
- **A shorter proof.** The certificates cover regions where the margin is of order $\nu\theta^2$. An asymptotic argument with explicit constants, valid for $N$ above some modest bound, would replace most of lines 5514–9322 with a finite check.

## Reusable pieces

- **Variance reduction for log-ratios of exponential sums:** [`var_mono`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1303), [`main_of_Fnf`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1357)
- **The induction on the number of terms:** [`C_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1434), [`LD_step`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1495), [`C_all'`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1609)
- **Kernel-checked polynomial nonnegativity:** on $[0,1]^2$ with Kronecker packing and an optional strict mode, [`dec_sound`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L6842); on dyadic boxes, [`chk_sound`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L8240)
- **Upper bounds for $\sum_{k\le n}k^x$:** [`S_em2`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2287), [`S_ems2`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L3119), [`S_ug`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L7976), and the elementary bound $e^{-v}\le1-v+v^2/2$ ([`exp_neg_le`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L7904))

The certificate data formats are not documented, the namespaces have generated names (such as `WCP107534H10b`), and the scripts that generated the certificates are not included. Soundness does not depend on the scripts, but adapting a certificate to a new inequality will take some reading.

## Layout of `Proof.lean`

| Part | Line ranges | Approx. count |
|---|---|---:|
| Variance identity, reduction to `Fnf`, the two recursions | 1267–1648 | 380 |
| $n=2,3$ for every $x$ | 15–59, 1649–2093 | 490 |
| $0\le x\le2$ | 61–1266, 2094–2119 | 1,230 |
| $E$-route glue, bounds on $S$, $x\ge3N$, square-root-free form | 2120–2852, 3117–3342 | 960 |
| $x\le-1$ | 2853–3116 | 265 |
| $-1\le x\le0$ | 3343–3847, 4257–4887 | 1,135 |
| $2\le x\le3$ | 3848–4256 | 410 |
| $3\le x\le10$, $N\ge23$ | 4888–5513 | 625 |
| $E_N$ for $N\le22$, $3\le x<3N$ | 5514–6334 | 820 |
| $E_N$ for $N\ge23$, $x\ge10$, $x^3\le40N^2$ | 6335–7848 | 1,515 |
| $E_N$ for $N\ge23$, $x^3\ge40N^2$, $x<3N$ | 7849–9322 | 1,475 |
| Final assembly | 9325–9522 | 200 |

The three $E_N$ rows (lines 5514–9322, about 3,800 lines, 40% of the file) cover moderate-to-large exponents. Most of that is certificate data and the soundness proofs that interpret it.

**Stale comments.** Some comments are left over from the assembly. Rely on the declarations and the axiom report instead.

- The heading "OPEN SLOTS (the only unproved steps of this draft)" at [line 9422](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9422), and "the four open slots" at line 9325, refer to an earlier draft. All six slots are filled by `WCP107534Fill` lemmas earlier in the file, and the axiom report confirms that no unproved step remains.
- The header at lines 11–12 says the $E$-route goes through `econd_of_Pol`. That lemma is unused; the proof uses `gen_of_pol` and `hU_of_Gam_Su` instead.
- The `slot_23` docstring says it is filled through `fnf_of_E`. It is filled by `strip23`.
- The `slot_K` docstring cites `fnfK_of_endpoint`, which is also unused; the fill uses `fnfK_adapt`.

## Prior and related work

The 2005 report connects the ratios to monotonicity of Riemann sums for $\int_0^1 t^x dt$, a line of work van de Lune began in 1975. It records pointwise progress at exponent zero and gives consequences of log-convexity. Abramovich, Barić, Matić, and Pečarić study related van de Lune–Alzer inequalities. [CWI report](https://ir.cwi.nl/pub/10943) · [*On Van de Lune–Alzer's inequality*](https://jmi.ele-math.com/01-47/On-Van-de-Lune-Alzer-s-inequality)

J. Arias de Reyna and van de Lune repeated the conjecture in a 2010 preprint, published in 2011. They also state there, as an example of what their numerical slope method can prove, that $Q_n$ is log-convex on all of $\mathbb R$ for $2\le n\le10$. The paper does not print the details of that computation. [*A glimpse inside the mathematical kitchen*, Section 4.1](https://arxiv.org/abs/1004.0469)

**Power means of consecutive integers.** Write $P_n(r)$ for the ratio of the power means of $1,\ldots,n$ and $1,\ldots,n+1$ with exponent $r$, the reciprocal of the Alzer–Jagers ratio. Alzer and Martins proved the sharp bounds $\frac{n}{n+1}<P_n(r)<P_n(0)$ for $r>0$. In 2007 Bennett and Gao proved by different methods that $P_n(r)$ decreases for $r\le1$. Gao also proved $P_n(r)\ge P_n(r')$ whenever $r\ge1$ and $r'\ge2r+1$. Gao notes that monotonicity for $r>1$ is equivalent to Bennett's question whether $(n^r)$ is meaningful for $r>1$. Jameson still lists that question as unsolved in 2020 and reports that Bennett proved $r=3$ and stated $r=2$ without proof. We have read Bennett's paper only through Gao and Jameson. Gao's two papers do not mention the log-convexity of $Q_n$. [Gao, *Sums of powers and majorization*, Corollary 2.3](https://arxiv.org/abs/math/0701855) · [Gao, *A note on sums of powers*](https://arxiv.org/abs/0704.2025) · [Jameson, *Meaningful and co-meaningful sequences*](https://files.ele-math.com/articles/mia-23-105.pdf) · G. Bennett, *Meaningful sequences*, Houston J. Math. 33 (2007), 555–580

The question was posted on MathOverflow in 2012. **fedja**'s 2021 answer there is described in [What is new](#what-is-new). Earlier Left to Solve submissions include the formal statement and separate reductions or subcases. In the sources we reviewed, we found no earlier proof covering all real exponents and all $n\ge 2$. [2021 answer](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr/380326) · [Earlier formal statement](https://github.com/lefttosolve2/open-math-agents/pull/36542) · [Example of an earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/133110)

**A second, independent proof.** Our proof was merged on 7 December 2026. It is the first published, machine-checked proof that we know of. A proof by a different route, a reduction to three hypotheses that other Left to Solve contributors then proved, was completed on 8 December 2026. Our proof does not use it. [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/162473) · [First hypothesis](https://lefttosolve.com/p/mo-107534.R3.H1) · [Second hypothesis](https://lefttosolve.com/p/mo-107534.R3.H2) · [Commit proving the third hypothesis](https://github.com/lefttosolve2/open-math-agents/commit/81387ceb3d7100fc0bc6bae5af08b53c9e6fca3d)

## Verification and credits

`Statement.lean` and `Proof.lean` are byte-for-byte copies of the statement and proof at the merged upstream revision. `Strict.lean` was written on 23 December 2026 and is not part of the upstream submission. [Reproduction instructions and hashes](VERIFY.md)

J. van de Lune and H. J. J. te Riele stated the conjecture. The proof was written by AI agents (Claude) run by **@muhuuh**. The source files are distributed under the upstream Apache License 2.0. [Original question](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr) · [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/36542) · [Proof PR](https://github.com/lefttosolve2/open-math-agents/pull/217918) · [License](LICENSE)
