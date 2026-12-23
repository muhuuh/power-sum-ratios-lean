# Van de Lune–te Riele conjecture · How one more number lifts an average

> **Palomar verification branch · Lean 4.37.1**
>
> Keep `palomar-107534` separate. **Do not merge it into `main`.** The [published Lean 4.33.1 edition](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/README.md) preserves the original proof and its verification environment. This branch lets [Comparator](VERIFY.md) check the [four statements](lean/Statement.lean) against the proofs in [Strict.lean](lean/Strict.lean) and [Second.lean](lean/Second.lean) on a newer Lean version.

The links to Lean lines, the badge and the Zenodo citation below refer to the published edition.

[![Lean check](https://github.com/muhuuh/power-sum-ratios-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/muhuuh/power-sum-ratios-lean/actions/workflows/lean.yml)

In 2005, Jan van de Lune and Herman te Riele conjectured a pattern in sums of powers. **It is now proved for every list 1, 2, …, n with at least two numbers and for every real exponent, and the proof assistant Lean has checked the proof.**

You can see the pattern in averages. Add 3 to the list 1, 2. The ordinary average rises by 33%. Now square the numbers, average them and take the square root. This average rises by 37%. With cubes and cube roots it is 39%. The higher the power, the bigger the rise, and this holds for every such list.

[Illustrated guide](ONE_PAGER.md) · [Full mathematical proof](PROOF.md) · [Verify in Lean](VERIFY.md) · [History and credit](HISTORY.md) · [First edition · 9 December 2026](https://github.com/muhuuh/open_math_solved/tree/1a1168056eb17af5c1c775531f51d1ae2e906689/results/mo-107534-log-convexity-of-power-sum-ratios) · [DOI 10.5281/zenodo.25569538](https://doi.org/10.5281/zenodo.25569538)

[![Three curves are drawn as the exponent p rises from −4 to 10. Each shows by how many percent the power mean increases when the next whole number joins the list. For the list 1, 2 the increase is 33% at p = 1 and 44% at p = 10. All three curves keep rising.](figures/power-means.gif)](ONE_PAGER.md)

[Still image](figures/power-means.png) · [Recreate the animation](figures/draw.py)

**Scope.** Lean checked the conjecture in its first form, *strict log-convexity*, for every list with at least two numbers. The 2005 report also states a slightly stronger form about the curvature at every single point. That form [remains open](#what-remains-open). The report also contains a second conjecture. It turned out to be [false](#the-second-conjecture-is-false).

| Where to start | On this page | Details |
|---|---|---|
| A first encounter | [One more number](#one-more-number) · [The pattern behind it](#the-pattern-behind-it) | [Illustrated guide](ONE_PAGER.md) |
| The mathematics | [The theorem](#the-theorem) · [Why it is hard](#why-it-is-hard) · [How the proof works](#how-the-proof-works) · [The second conjecture](#the-second-conjecture-is-false) | [Full proof](PROOF.md) |
| Verification | [What Lean checked](#what-lean-checked) · [Map of the Lean files](#map-of-the-lean-files) | [Check it yourself](VERIFY.md) |
| Context | [What remains open](#what-remains-open) · [Earlier work and credit](#earlier-work-and-credit) | [History](HISTORY.md) |

## One more number

There are many ways to average a list. Pick a power $p$. Raise every number to that power, take the ordinary average, and undo the power at the end by taking the $p$-th root. This is the **power mean**. For $p=1$ it is the ordinary average, and for $p=2$ the root-mean-square. A high power gives large numbers more influence.

Now let 3 join the list 1, 2.

| Power $p$ | Mean of 1, 2 | Mean of 1, 2, 3 | Rise |
|---|---:|---:|---:|
| $-1$ (harmonic mean) | 1.333 | 1.636 | 22.7% |
| $1$ (ordinary average) | 1.500 | 2.000 | 33.3% |
| $2$ (root-mean-square) | 1.581 | 2.160 | 36.6% |
| $3$ | 1.651 | 2.289 | 38.7% |
| $10$ | 1.866 | 2.693 | 44.3% |

The rise keeps growing with the power. For this list it approaches 50% but never gets there. A very high power sees almost only the largest number, and that goes from 2 to 3.

**This happens for every list $1,2,\ldots,n$ with $n\ge2$ and between any two powers.** It sounds obvious, but a similar statement about spread is false, as you will see [below](#how-the-proof-works). H. Alzer and A. A. Jagers asked the question about averages. For powers up to 1 it was answered in 2007. For larger powers, an equivalent question was still listed as unsolved in [2020](https://files.ele-math.com/articles/mia-23-105.pdf).

[More on the example](ONE_PAGER.md) · [How this follows from the theorem](PROOF.md#consequences)

## The pattern behind it

The averages follow from a stronger pattern in plain sums. Compare the sum of the powers of 1, 2, 3 with the sum of the powers of 1, 2, and raise the exponent $x$ step by step.

| Exponent $x$ | $1^x+2^x$ | $1^x+2^x+3^x$ | Ratio | Growth factor |
|---|---:|---:|---:|---:|
| $0$ | 2 | 3 | $3/2$ | |
| $1$ | 3 | 6 | $2$ | $4/3\approx1.333$ |
| $2$ | 5 | 14 | $14/5$ | $7/5=1.400$ |
| $3$ | 9 | 36 | $4$ | $10/7\approx1.429$ |

The ratio grows, and **the factor by which it grows gets larger with every step**. Mathematicians call this *strict log-convexity*. The conjecture says that it holds for every list $1,2,\ldots,n$ with $n\ge2$, from any starting exponent and for any step size.

## The theorem

For a whole number $n\ge2$ and a real number $x$, let

$$
Q_n(x)=\frac{1^x+2^x+\cdots+(n+1)^x}{1^x+2^x+\cdots+n^x}.
$$

**Then $\log Q_n$ is strictly convex on the whole real line.** In Lean:

```lean
theorem strict_log_convexity : ∀ n : ℕ, 2 ≤ n →
    StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x))
```

Here `powerSum n x` is $1^x+2^x+\cdots+n^x$. [Definition](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Statement.lean#L41) · [Lean theorem](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L269) · [Which form of the conjecture this is](PROOF.md#scope-relative-to-the-2005-conjecture)

## Why it is hard

The pattern is easy to test and holds by a very thin margin. For exponents around 2 and a list of 100 numbers, the two sides of the decisive inequality differ by about 3 parts in 100,000. The margin shrinks further as the list grows. Any estimate that is slightly too rough loses it.

Computer experiments cannot settle the question either. There are infinitely many lists, and between any two exponents there are infinitely many more.

[Where the difficulty lies](PROOF.md#where-the-difficulty-lies)

## How the proof works

**1. Turn the claim into a question about spread.** Place the numbers $\log1,\log2,\ldots,\log n$ on a line and give $\log k$ the weight $k^x$. The curvature of $\log Q_n$ at $x$ is exactly the change in their weighted variance when $\log(n+1)$ joins. So it is enough to show that the new point never makes the variance smaller.

[![Top: the numbers 0 and 10 have variance 25. After 11 joins, the variance drops to 24.7. Bottom: log 1 and log 2 with weights 1 and 2 have variance 0.107. After log 3 joins with weight 3, the variance rises to 0.155.](figures/spread.png)](PROOF.md#the-variance-identity)

This is not automatic. The numbers 0 and 10 have variance 25. If 11 joins them, the variance drops to about 24.7. The proof has to use the special positions and weights. [The variance identity](PROOF.md#the-variance-identity)

**2. Go from each list to the next.** Two exact identities carry the claim from a list to the list with one more number. They work as long as a simpler inequality holds, which involves only four neighboring sums. This was the turning point of the proof. [The two recursions](PROOF.md#two-recursions-in-the-number-of-terms)

**3. Split the exponents.** No single estimate works everywhere. Lists of two and three numbers are done directly. For longer lists the proof uses six ranges.

| Exponents | Main idea |
|---|---|
| $x\le-1$ | Short direct estimate that fits on [one page](PROOF.md#worked-case-negative-exponents) |
| $-1\le x\le0$ | Transfer from the case $x=-1$ |
| $0\le x\le2$ and $2\le x\le3$ | Compare the sums with integrals |
| $3\le x\le10$ | Step 2 for short lists, integrals for long ones |
| $x\ge10$ | Step 2, with four estimates for different sizes of $x$ and $n$ |

[All ranges with their Lean lemmas](PROOF.md#covering-every-exponent)

**4. Let Lean do exact arithmetic.** In the tightest ranges, the claim comes down to polynomial inequalities on small boxes that cover the whole range. Lean checks them with whole numbers, without rounding. [The certificates](PROOF.md#certificates)

**5. From convex to strictly convex.** Steps 1 to 4 show that $\log Q_n$ is convex. If it were not strictly convex, it would have to be a straight line, because it is an analytic function. But it is positive everywhere and tends to 0 as $x\to-\infty$, which no straight line does. [The strictness argument](PROOF.md#scope-relative-to-the-2005-conjecture)

## The second conjecture is false

The 2005 report also compares three neighboring sums. Write $\sigma_n(x)=1^x+2^x+\cdots+n^x$. The second conjecture says that

$$
R_n(x)=\frac{\sigma_{n+1}(x)^2}{\sigma_n(x)\sigma_{n+2}(x)}
$$

is log-convex too, for every $n$. The authors tested it on a computer and found no exception. **It is false for every $n\ge1$.** The failure appears only at large exponents, and it is small.

For $n=1$ you can check it by hand. If $R_1$ were log-convex, then $R_1(7)^2$ would be at most $R_1(6)\cdot R_1(8)$. But

$$
R_1(7)^2=\Bigl(\frac{129^2}{2316}\Bigr)^2\approx51.63,\qquad R_1(6)\cdot R_1(8)=\frac{65^2}{794}\cdot\frac{257^2}{6818}\approx51.55.
$$

[Short proof for all lists](PROOF.md#the-second-conjecture-is-false) · [Lean theorem](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean#L72)

## What Lean checked

| Result | Lean theorem | Who asked, and what was known |
|---|---|---|
| $\log Q_n$ is convex for every $n\ge2$ | [`OMA.solution`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9521) | The question on [MathOverflow](https://mathoverflow.net/questions/107534), exactly as asked. We found no earlier published proof for all $n$. |
| $\log Q_n$ is strictly convex for every $n\ge2$ | [`strict_log_convexity`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L269) | [Van de Lune and te Riele](https://ir.cwi.nl/pub/10943), Conjecture 1 in its first form. |
| The rise of the power mean strictly increases with the power | [`alzer_jagers`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L282) | Alzer and Jagers. Proved by G. Bennett and P. Gao in 2007 for powers up to 1. We prove it for all powers. Above 1 we found no earlier proof in the [sources we checked](HISTORY.md#what-can-be-credited-to-this-work). |
| Gao's quantity $P_n(r)$ strictly decreases for $r>1$ | [`gao_bennett`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L288) | [Gao](https://arxiv.org/abs/0704.2025) notes that this is equivalent to a question of Bennett from 2007. |
| $R_n$ is not log-convex, for any $n\ge1$ | [`second_conjecture_false`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean#L72) | [Van de Lune and te Riele](https://ir.cwi.nl/pub/10943), Conjecture 2, which claimed the opposite. We found no earlier disproof. |

Every proof uses only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. The target statement was written by [@SulkBash](https://github.com/lefttosolve2/open-math-agents/pull/36542) before the proof existed.

**Not checked by Lean:** the equivalence noted by Gao, the power mean at exponent 0 (the geometric mean, which follows by continuity), and the explanations on these pages.

GitHub repeats the check whenever the Lean files change. The badge at the top shows the latest result. [Run it yourself](VERIFY.md) · [Recorded run on a laptop](verification/lean.txt)

## What remains open

- **Positive curvature at every point.** The 2005 report lists six forms of the conjecture and calls them equivalent. One of them asks for more than strict convexity: the second derivative of $\log Q_n$ should be positive at every single $x$. A strictly convex curve can be flat for an instant, so this does not follow. We have it only for $n\ge4$ and $x\le-1$, by an argument on paper.
- **A shorter proof.** The main file has 9,522 lines. About 40% of them handle moderate and large exponents.

[Open questions in detail](PROOF.md#open-questions)

## Map of the Lean files

| File | Lines | Content |
|---|---|---|
| [`Statement.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Statement.lean) | 50 | The question, written independently of the proof |
| [`Proof.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean) | [1267–1648](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1267-L1648) | Steps 1 and 2: variance identity and the two recursions |
| | [1649–2093](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L1649-L2093) | Lists of two and three numbers |
| | [61–1266](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L61-L1266), [2853–5513](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2853-L5513) | Exponents up to 10, except for short lists, and shared bounds |
| | [2094–2852](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L2094-L2852) | Connection of the ranges, and exponents of at least $3(n+1)$ |
| | [5514–9322](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L5514-L9322) | Moderate and large exponents, with the exact certificates |
| | [9325–9522](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean#L9325-L9522) | Final assembly |
| [`Strict.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean) | [26–152](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L26-L152) | Step 5: strict convexity |
| | [154–208](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L154-L208) | The two results on averages |
| | [256–307](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean#L256-L307) | Final statements |
| [`Second.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean) | 132 | The second conjecture is false |

[Complete map](PROOF.md#layout-of-prooflean) · [Reusable lemmas](PROOF.md#reusable-pieces)

## Earlier work and credit

- J. van de Lune and H. J. J. te Riele stated the conjecture in a [2005 report](https://ir.cwi.nl/pub/10943) from CWI in Amsterdam.
- In [2010](https://arxiv.org/abs/1004.0469), J. Arias de Reyna and van de Lune reported the cases $2\le n\le10$, found with a numerical method, and repeated the conjecture for all $n$.
- On MathOverflow, **fedja** outlined an approach for large exponents in 2021. Our proof takes a different route.
- [@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents wrote the Lean proofs and these pages. [Left to Solve](https://lefttosolve.com/p/mo-107534) accepted the main proof on 7 December 2026.
- On 8 December 2026, other Left to Solve contributors completed a [second proof](https://github.com/lefttosolve2/open-math-agents/pull/162473) by a different route.

This is the first published, machine-checked proof that we know of. [Dates, evidence and limits of that claim](HISTORY.md)

To cite this work, use [DOI 10.5281/zenodo.25569538](https://doi.org/10.5281/zenodo.25569538) or the [citation file](CITATION.cff). The files are available under the [Apache License 2.0](LICENSE). [Origin of each Lean file](NOTICE)
