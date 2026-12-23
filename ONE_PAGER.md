# Ratios of consecutive power sums are log-convex, as van de Lune and te Riele conjectured in 2005

**Theorem.** For every whole number $n\ge 2$ and every real exponent $x$, the ratio

$$Q_n(x)=\frac{1^x+2^x+\cdots+(n+1)^x}{1^x+2^x+\cdots+n^x}$$

is log-convex in $x$: when $x$ goes up in equal steps, the factor by which the ratio grows never gets smaller.

Jan van de Lune and Herman te Riele conjectured this in a 2005 report. The question was later asked on MathOverflow, the question-and-answer site for research mathematicians, and stayed open there. It is easy to test on examples but hard to prove, because it holds by a very thin margin. In December 2026, AI agents (Claude) run by **@muhuuh** proved it. The proof is about 9,500 lines of code for the Lean proof assistant, which checked every step.[^lean] [Original question](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr) · [Technical write-up](README.md)

## The pattern

Pick an exponent $x$ and add up the $x$-th powers of the first few whole numbers. Then add the next term and compare the two sums.

| Exponent $x$ | $1^x+2^x$ | $1^x+2^x+3^x$ | Ratio | Ratio grew by |
|---|---:|---:|---:|---:|
| 0 | 2 | 3 | $3/2$ | |
| 1 | 3 | 6 | $2$ | $\times 4/3\ (\approx 1.33)$ |
| 2 | 5 | 14 | $14/5$ | $\times 7/5\ (=1.4)$ |

Raising the exponent from 0 to 1 multiplies the ratio by $4/3\approx1.33$. Raising it from 1 to 2 multiplies it by $7/5=1.4$, which is larger. **Each step multiplies the ratio by at least as large a factor as the step before.** Mathematicians call this *log-convexity*. The theorem says the pattern never fails. Lean checks that each factor is at least as large as the one before, and a short pen-and-paper argument, not checked in Lean, shows that it is always strictly larger. The pattern holds for every list $1,2,\ldots,n$ of at least two numbers, from any starting exponent (including negative and fractional ones), and for any fixed step: 1, 0.1, or anything else.

## Why it matters

**Averages.** Add 3 to the list 1, 2. The ordinary average rises from 1.5 to 2, an increase of about 33%. The root-mean-square, which squares the numbers, averages them, and takes the square root, rises by about 37%. Both are *power means*: raise each number to a power $p$ (an exponent, as above), average, and take the $p$-th root. By a short pen-and-paper argument, the theorem implies that for every list, the percentage increase from adding the next whole number grows with $p$. In plain terms, the more an average favors large values, the more one new, larger value pulls it up. That may sound obvious, but it is not: a similar-sounding statement about spread is false, as the next section shows. The same argument settles a conjecture of H. Alzer and A. A. Jagers about these averages, which the 2005 report connects to this problem.

![Curves for three lists showing that the percentage increase of the power mean, when the next whole number is added, rises steadily with the exponent p. For the list 1, 2 it is 33% at p = 1 and 37% at p = 2.](figures/power-mean-growth.svg)

The figure shows this consequence for averages, not the ratio itself: each curve keeps rising. For the list 1, 2 the increase approaches 50% as $p$ grows, because a high-power mean is close to the largest number, which goes from 2 to 3.

**A method for hard inequalities.** No single estimate works for every exponent. The proof handles ranges of exponents separately. In the hardest ranges, the sums are replaced by simple bounds, which leaves polynomial inequalities. Lean itself checks these in exact whole-number arithmetic, without rounding, on small boxes that cover each whole range, so no exponent is skipped. The same recipe (reduce the problem, split it, and certify each piece inside a proof checker) could help with other inequalities that have resisted a clean proof.

## How the proof works

Put the numbers $\log 1, \log 2, \ldots, \log n$ on a line, and give each $\log k$ the weight $k^x$. Negative exponents give small numbers more weight; positive exponents favor large ones. Log-convexity turns out to mean exactly this: **adding the next point, $\log(n+1)$, never makes the weighted spread (the variance) smaller.**

That is not automatic. With equal weights, the numbers 0 and 10 have a variance of 25, but 0, 10, and 11 have a variance of only about 24.7. So the proof has to use the particular positions and weights. The margin is also very thin. For exponents around 2 it is roughly $1/n^2$ of the quantities involved, about 3 parts in 100,000 for a list of 100 numbers, so rough estimates are useless there.

Lists of two and three numbers are handled with explicit inequalities. For longer lists, the proof splits the exponents into six ranges, with a different estimate in each. For most exponents of 3 and above, it goes one list length at a time: two exact identities carry the result from each list to the next longer one, as long as a simpler inequality holds that involves only four sums $1^x+\cdots+k^x$ for consecutive $k$. Lean checks that inequality too, with exact arithmetic in the tightest cases.

## How the proof came together

**@muhuuh** chose the problem and made the strategic calls. Two Claude agents took a first look; five more then worked on it one after another, each taking over from the previous one's notes when that agent's working memory was full. On the second day, about a dozen helper agents worked in parallel on separate parts, from single ranges of exponents to assembling and compressing the file. From first look to submitted proof took about 32 hours. The main steps:

- **5 December, afternoon.** A first look. Numerical experiments show that the pattern holds, but by a margin that shrinks as the list grows, so rough estimates cannot work. The agents restate the problem as the statement about spread described above.
- **5 December, evening.** @muhuuh decides to aim for one complete proof instead of submitting partial results, and to keep going overnight. A first method, comparing the sums with integrals, handles exponents from 0 to 2 but cannot reach large ones. The agent puts its own chance of a complete proof in that session at about 5%.
- **5 December, late evening.** The turning point: an agent finds two exact identities that pass the result from each list to the next longer one, as long as one simpler inequality, involving only four consecutive sums, holds.
- **Night of 5 to 6 December.** Lists of two and three numbers are done for every exponent. The simpler inequality turns out to need just one upper bound on a single sum, which opens a route for exponents of 3 and above. Very large exponents and exponents of $-1$ or below are proved in Lean.
- **6 December, day.** Much of the work now goes into fitting the proof within the submission limits: one file of at most 512 KiB (about half a megabyte), checked in under 30 minutes. Reworking the slowest steps cuts the build time of the draft at that stage from about 14 minutes to under 5. The remaining cases are divided into parts that helpers fill in parallel; the last is done late in the evening.
- **6–7 December.** The complete file passes the checker late on 6 December and is accepted on [Left to Solve](https://lefttosolve.com/p/mo-107534) the next morning.

## What is still open

The question as asked on MathOverflow is now fully answered: Lean checks that the growth factor never gets smaller. A short pen-and-paper argument, not checked in Lean, shows that it always strictly grows, which is how the 2005 report states the conjecture. The report also lists a slightly stronger form: that the curvature behind the pattern is strictly positive at every single exponent. A curve can bend upward everywhere and still be momentarily flat at one point, so this does not follow automatically. A separate pen-and-paper step, building on the Lean estimates, proves it for lists of at least four numbers at exponents of $-1$ or below. The rest of the stronger form, and the report's second conjecture about three consecutive sums, remain open. [Open questions in the technical write-up](README.md#open-questions)

## Credits

J. van de Lune and H. J. J. te Riele stated the conjecture in a 2005 report from CWI, the national research institute for mathematics and computer science in the Netherlands. The proof was written by AI agents (Claude) run by **@muhuuh**. [How to check the proof yourself](VERIFY.md)

[^lean]: Lean accepts a proof only if each step follows from the rules of logic and from mathematics it has already checked. So you need to trust only two things: the checker itself, and that the formal statement says what the question asks. That statement was written independently, before our work, on [Left to Solve](https://lefttosolve.com/p/mo-107534), a site that collects open problems with exact Lean statements and accepts machine-checked solutions.
