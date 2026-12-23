# Why does one more number lift some averages more than others?

[Homepage and animation](README.md) · [Full mathematical proof](PROOF.md) · [Verification](VERIFY.md) · [History and credit](HISTORY.md)

**The more an average favors large numbers, the more the next whole number lifts it.** This is true for every list 1, 2, …, n with at least two numbers. It follows from a conjecture that Jan van de Lune and Herman te Riele stated in 2005 and that is now proved. This page follows one small example and does the arithmetic by hand.

## Add 3 to the list 1, 2

Start with the ordinary average. For 1 and 2 it is $1.5$. For 1, 2 and 3 it is $2$. That is a rise of one third, about 33%.

Now use squares. Square the numbers, average them, and take the square root.

$$
\sqrt{\frac{1+4}{2}}\approx1.581,\qquad \sqrt{\frac{1+4+9}{3}}\approx2.160.
$$

This average rises by about 37%. Squaring gives large numbers more influence, so the new number 3 counts for more.

![Three curves show by how many percent the power mean rises when the next whole number joins the list, for exponents from −4 to 10. When 3 joins 1, 2, the rise is 33% at p = 1 and 44% at p = 10. The curves for the two longer lists rise too.](figures/power-means.png)

The figure shows the same comparison for other powers and two longer lists. Every curve goes up. Could a curve ever come down again, perhaps for a very long list or an unusual power? The theorem says no.

## The same pattern in plain sums

Forget the averages for a moment and look at the sums. Divide the sum for 1, 2, 3 by the sum for 1, 2.

$$
\begin{aligned}
\text{exponent }0:&\quad\frac{1+1+1}{1+1}=\frac32\\
\text{exponent }1:&\quad\frac{1+2+3}{1+2}=2\\
\text{exponent }2:&\quad\frac{1+4+9}{1+4}=\frac{14}{5}
\end{aligned}
$$

From the first ratio to the second, multiply by $\frac43\approx1.33$. From the second to the third, multiply by $\frac75=1.4$. The next factor is $\frac{10}7\approx1.43$. **Each factor is larger than the one before.** That is the conjecture. It covers every list with at least two numbers, every starting exponent and every step size.

## A check you can do by hand

"The second factor is larger than the first" can be written without the factors. For the exponents 0, 1 and 2 it says

$$
\frac32\cdot\frac{14}5>2\cdot2 .
$$

The left side is $4.2$ and the right side is $4$. The product of the outer ratios beats the square of the middle one. For longer lists the two sides come much closer. For the list 1 to 100 and the same exponents they are about $1.04045$ and $1.04040$.

## Why checking examples is not enough

There are infinitely many lists, and between any two exponents there are infinitely many more. A computer can confirm a million cases and still miss one. The margin also gets thinner as the list grows, so rounding could hide a failure. Only a proof covers everything.

## The idea that makes a proof possible

Put $\log1$, $\log2$ and $\log3$ on a line. Give $\log k$ the weight $k^x$. The claim turns into a question about spread: **does the spread of the weighted points ever shrink when the next point joins?**

![Top: the numbers 0 and 10 have variance 25. After 11 joins, the variance drops to 24.7. Bottom: log 1 and log 2 with weights 1 and 2 have variance 0.107. After log 3 joins with weight 3, the variance rises to 0.155.](figures/spread.png)

*A larger dot has more weight. [Recreate the figure](figures/spread.py).*

In general it can. When 11 joins 0 and 10, the variance drops from 25 to about 24.7. For the points $\log k$ with weights $k^x$ it never does. The proof shows this by going from each list to the next, and by checking the closest cases with exact whole-number arithmetic inside Lean. [How the proof works](README.md#how-the-proof-works)

## What remains open?

The curve behind the pattern bends upward. A curve can do that and still be flat for a single instant. The 2005 report also asks whether that never happens. We can rule it out only for part of the exponents. [Open questions](PROOF.md#open-questions)

## How we checked it

Lean is a proof assistant. It accepts a proof only if every step follows from the rules of logic and from mathematics it has already checked. You need to trust two things: Lean itself, and that the formal statement says what the question asks. Someone else wrote that statement before our proof existed. [Check it yourself](VERIFY.md)
