# Publication history and credit for the power-sum ratios

[Homepage](README.md) · [Illustrated guide](ONE_PAGER.md) · [Mathematical proof](PROOF.md) · [Verification](VERIFY.md)

## What was public when?

| Date | Event | Evidence |
|---|---|---|
| 2005 | J. van de Lune and H. J. J. te Riele state the conjecture in a CWI report. | [Report](https://ir.cwi.nl/pub/10943) |
| 2007 | G. Bennett and P. Gao prove the monotonicity of the power-mean ratio for exponents up to 1. Bennett leaves larger exponents as an open question. | [Gao, Corollary 2.3](https://arxiv.org/abs/math/0701855) · [Gao on Bennett's question](https://arxiv.org/abs/0704.2025) |
| 2010 | J. Arias de Reyna and van de Lune state the cases $2\le n\le10$, by a numerical method, and repeat the conjecture for all $n$. | [Section 4.1](https://arxiv.org/abs/1004.0469) |
| 2012 | The question is posted on MathOverflow. In 2021, fedja's answer treats large exponents in part. | [Question 107534](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr) |
| 2020 | G. J. O. Jameson still lists Bennett's question as unsolved. | [Paper](https://files.ele-math.com/articles/mia-23-105.pdf) |
| 6 December 2026 | @muhuuh submits the complete Lean proof of log-convexity. | [Proof PR 217918](https://github.com/lefttosolve2/open-math-agents/pull/217918) |
| 7 December 2026 | Left to Solve merges the proof. | [Problem page](https://lefttosolve.com/p/mo-107534) |
| 8 December 2026 | Other Left to Solve contributors complete a second proof by a different route. | [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/162473) · [Last step](https://github.com/lefttosolve2/open-math-agents/commit/81387ceb3d7100fc0bc6bae5af08b53c9e6fca3d) |
| 9 December 2026 | The collection publishes the write-up, illustrated guide and verification guide. | [First edition](https://github.com/muhuuh/open_math_solved/tree/1a1168056eb17af5c1c775531f51d1ae2e906689/results/mo-107534-log-convexity-of-power-sum-ratios) |
| 15 December 2026 | Left to Solve reviews the statement and earlier work, and counts the problem as settled by this proof. | [Review on the problem page](https://lefttosolve.com/p/mo-107534) |
| 23 December 2026 | Lean checks the strict version and the two consequences. | [`lean/Strict.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Strict.lean) |
| 23 December 2026 | The second conjecture of the 2005 report turns out to be false for every $n$, and Lean checks the disproof. This is the new part of version 1.1.0. | [`lean/Second.lean`](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Second.lean) |
| 23 December 2026 | This repository starts with a byte-identical copy of the 9 December folder. It adds the strict version, the animation, new pages and an automatic Lean check. | [First commit](https://github.com/muhuuh/power-sum-ratios-lean/tree/7429525) |
| 23 December 2026 | Zenodo archives [version 1.0.0](https://github.com/muhuuh/power-sum-ratios-lean/tree/ccc3e9a8a56ea8c67225e2719146ee2fc71a2ec1) together with the original files of 9 December and checksums. | [DOI 10.5281/zenodo.25569539](https://doi.org/10.5281/zenodo.25569539) |

The 9 December folder and the first commit here share the Git tree `4ebaf4e51e568d18512b86304be15c880a71f89a`.

## What can be credited to this work?

**The conjecture.** The proof covers every $n\ge2$ and every real exponent. It is the first published, machine-checked proof that we know of. We searched the web, arXiv and zbMATH Open up to 23 December 2026. zbMATH Open does not list the 2005 report, so we could not look up its citations there. We have not searched MathSciNet, and no specialist has reviewed the priority claim.

**The second conjecture.** The disproof for every $n\ge1$ is new as far as we know. A web search on 23 December 2026 found no earlier one.

**The power-mean ratio.** For exponents up to 1, the result belongs to Bennett and Gao. We prove it for every nonzero exponent. For exponents above 1 we found no earlier proof. On 23 December 2026 we searched the web and went through the papers that zbMATH Open lists as citing Bennett (2007), Gao (2008) and Jameson (2020). We have not read Jameson's 2021 article *Two ways to generate monotonic sequences*, and we have not searched MathSciNet or Google Scholar. The result answers Bennett's question through an equivalence noted by Gao. We know Bennett's paper only through Gao and Jameson.

**Small cases.** Arias de Reyna and van de Lune reported $2\le n\le10$ in 2010. Our proof does not use their computation.

## Contributors

- J. van de Lune and H. J. J. te Riele stated the conjecture.
- [@SulkBash](https://github.com/lefttosolve2/open-math-agents/pull/36542) wrote the formal target before the proof.
- [@muhuuh](https://github.com/muhuuh) selected the problem, directed the work and submitted the proof. Claude agents wrote the Lean proofs, the exposition and the scripts.
- [Left to Solve](https://github.com/lefttosolve2/open-math-agents) supplied the upstream review and verification infrastructure. See [NOTICE](NOTICE) and [LICENSE](LICENSE).

## How the proof was found

**@muhuuh** chose the problem and made the strategic calls. Two Claude agents took first looks while triaging other problems. Five more then worked on it in turn, each taking over from its predecessor's written log once that agent's context window was full. On 6 December about a dozen helper agents worked in parallel on separate regions, designs, assembly, and compression. From first look to filed proof took about 32 hours. Times are UTC.

| When | Step |
|---|---|
| 5 Dec, 15:00–17:05 | First look. fedja's answer covers only very large exponents. Numerics show the inequality holds but is tight: the relative margin shrinks like $1/n^2$ at fixed $x$, and like $1/n$ near $x\approx n$. The problem is rewritten as monotonicity of a variance in the number of terms ([variance identity](PROOF.md#the-variance-identity)). |
| 5 Dec, 19:39 | One sub-case from the existing Left to Solve split of the problem ($n\ge1201$, $x\le-1$) proved and filed. |
| 5 Dec, 20:15 | Decision by @muhuuh: stop filing sub-cases and aim for one complete proof. |
| 5 Dec, 20:35–21:16 | First route: fourth-order Euler–Maclaurin bounds with Bernstein certificates prove the strip $0\le x\le1$ (`strip01`, compiled at 21:16). The same method gives $1\le x\le2$ (`stripF12`) overnight. The route cannot reach large $x$. The agent's own estimate for a complete proof in that session is about 5%. |
| 5 Dec, 22:24 | Turning point: the [two recursions](PROOF.md#two-recursions-in-the-number-of-terms) reduce the theorem, at each fixed $x$, to $E_N$, one inequality among four consecutive power sums. |
| 5 Dec, 22:43 – 6 Dec, 01:53 | `D3_sum` and `D4_sum` for every real $x$, which settles $n=2,3$. |
| 6 Dec, 02:47 | $E_N$ is monotone in $S=\sigma_{N-1}/N^x$, so a single upper bound on $S$ suffices. This opens a route for $x\ge3$ without direct strips; in the end, strips are still used for $3\le x\le10$ with $N\ge23$. |
| 6 Dec, 03:00–04:54 | $x\ge3N$ (`econd_chi`) and $x\le-1$ (`G_neg`) compiled. Integrated draft: 4,867 lines, 816 s to compile. Each per-interval certificate takes about 150 s, and the roughly 110 needed would far exceed the 30-minute limit, so the square-root-free polynomial form of $E_N$ (`Pol`) is introduced. |
| 6 Dec, 05:46–07:56 | Speed. The slow `nlinarith` chains in the strips are replaced by linear steps (816 s to 275 s for the draft at that stage; the final file takes about 9 to 14 minutes). Kernel reflection checks large polynomial identities about 13 times faster than `ring`. |
| 6 Dec, morning | The final file is laid out with slots, one per remaining region, each with a fixed interface, so helpers can fill them in parallel. (The final file has six; the count changed during the day as routes were added and split.) |
| 6 Dec, 13:13 | $-1<x<0$ (`slot_K`) and $2\le x\le3$ (`slot_23`) filled. |
| 6 Dec, 14:02 | $3\le x\le10$ with $N\ge23$ (direct strips) filled. From here on, file size (about 75 KiB left under the 512 KiB cap) and checking time are the binding constraints. |
| 6 Dec, 20:12 | $N\ge23$, $x^3\le40N^2$ (`region_b`) filled, with Kronecker-packed kernel checks. |
| 6 Dec, 21:59 | Last region, $N\ge23$, $x^3\ge40N^2$ (`S_ug`, `econd_box`), filled after its helper was restarted. Packed integer arithmetic cut the slowest box check from a 900 s timeout to 3.8 s. File size 508 KiB. |
| 6 Dec, 23:00 | The complete file passes the checker locally in about 11 minutes, with a local fix for a Windows command-line limit in the axiom report. Filed at 23:15; CI, running the unmodified checker, passes at 23:24. |
| 7 Dec, 09:51 | Merged upstream. |

**Routes tried and set aside.**

- *Filing the site's sub-cases one at a time.* Stopped after one, in favor of a single complete proof.
- *Euler–Maclaurin strips for every exponent.* Their error terms outgrow the margin once $x$ is large compared with $\sqrt N$. They are kept for $0\le x\le3$, and for $3\le x\le10$ with $N\ge23$.
- *One polynomial certificate per short interval of exponents for each small list.* For $N\le22$, about 110 of them at roughly 150 s each would break the 30-minute limit. Replaced by structural splits of the square-root-free form.
- *Generic `ring` and `nlinarith` on large certificates.* Replaced by kernel reflection and packed integer checks.

## How to cite

Cite this work using [DOI 10.5281/zenodo.25569538](https://doi.org/10.5281/zenodo.25569538), which always leads to the newest version, or [the citation file](CITATION.cff). Version 1.0.0 without the second conjecture has [its own DOI](https://doi.org/10.5281/zenodo.25569539). For the conjecture itself, cite the [2005 report](https://ir.cwi.nl/pub/10943) by van de Lune and te Riele.

## Lean 4.37.1 verification branch

This branch adapts the [published files](https://github.com/muhuuh/power-sum-ratios-lean/blob/d92fa8df2528f464a7d765d1a462c9d2f7d374de/lean/Proof.lean) to Lean 4.37.1 and its module system, so that Palomar can check them. Claude agents prepared the port. The definition of the power sum and the four theorem statements are the same as in the published edition. [How to run the checks](VERIFY.md)
