# Common divisors of three deleted repunits

For an integer base $b\ge 2$ write $R_j=1+b+\cdots+b^{j-1}$ and $F(j,i)=R_j-b^i$. The effect of changing a digit from 1 to 0 is measured here by a bound on a divisor shared by three such numbers. The bound depends on the differences of the lengths and digit positions. The starting length and starting digit position can be arbitrarily large.

## 1. Three rows

Let $n,d,e,k$ be positive integers. Choose three offsets $u,v,w$ from $[0,W]$, with $W\ge 1$. Assume $k+u<n$, $k+v<n+d$ and $k+w<n+d+e$. Suppose a positive integer $M$ divides all three numbers

$$
F(n,k+u),\qquad F(n+d,k+v),\qquad F(n+d+e,k+w).
$$

If $g$ divides both $d$ and $e$, and $1\le L\le W$ divides each of $u,v,w$, then

$$
\boxed{\operatorname{lcm}\bigl(M,R_g\cdot(b^L-1)\bigr)
 \le R_{d+e}\cdot(b^W-1).}
$$

Each repunit has base $b$. See [three_deletions_bound](Solution.lean#L259). Its Lean statement also allows $M=0$, in which case the left side vanishes. The usual positive-modulus bound, with no spacing assumptions, is [common_divisor_bound](Solution.lean#L291),

$$
M\le R_{d+e}\cdot(b^W-1).
$$

For example, take $b=2$, $d=e=2$, and offsets in $\{0,2\}$. The ordinary bound gives $M\le45$. Taking $g=L=W=2$ gives $\operatorname{lcm}(M,9)\le45$, hence $M\le5$ when $3\nmid M$.

If the offsets are all zero, [one_column](Solution.lean#L279) gives $M\mid R_d$ and $M\mid R_e$. A common nonzero offset can be absorbed into $k$. This assertion also holds in Lean for natural bases and nonnegative row gaps.

## 2. Proof

Write $D=d+e$. Every divisor $M$ under consideration is coprime to $b$, since the units digit of the first deletion is 1. The identity $R_{i+j}=R_i+b^i R_j$ gives

$$
R_D R_{n+d}=b^d R_e R_n+R_d R_{n+D}.
$$

Substitute the three congruences and cancel $b^k$. It follows that $M$ divides

$$
T=R_D b^v-b^d R_e b^u-R_d b^w.
$$

The identity $R_D=R_d+b^dR_e$ also writes $T$ as a sum of multiples of $b^v-1$, $b^u-1$ and $b^w-1$. Each coefficient is divisible by $R_g$ and each difference is divisible by $b^L-1$. Thus $R_g\cdot(b^L-1)$ divides $T$ without a coprimality requirement. Both $R_D b^v$ and $b^d R_e b^u+R_d b^w$ belong to $[R_D,R_D b^W]$. When $T\ne 0$, the desired lcm is at most $|T|\le R_D\cdot(b^W-1)$.

It remains to classify the zero determinant. Its equation is

$$
R_D b^v=R_e b^{d+u}+R_d b^w.
$$

All three repunits are coprime to $b$. If $d+u\ne w$, the largest exponent of a power of $b$ dividing the right side is $\min(d+u,w)$. This follows by factoring out the smaller power and reducing modulo $b$. Hence $v=d+u$ or $v=w$. If the exponents coincide, divisibility gives $v\ge w$, contradicting $R_D>R_e+R_d$.

In the first case substitution gives $w=e+v$. Now $R_{n+d}=R_d+b^dR_n$ implies $M\mid R_d$, and the next two rows give $M\mid R_e$. In the second case $u=v=w$, and subtracting adjacent rows gives the same divisibilities after cancelling powers of $b$. This also proves the assertion for a single column. Finally the lcm divides $R_d\cdot(b^L-1)$, which is positive and at most $R_D\cdot(b^W-1)$.

## 3. Consequence for a rectangle

Suppose the lengths lie in a window of width $H\ge 1$, and the digit indices lie in a window of width $W\ge 1$ starting at a positive index. A fixed $M>R_H\cdot(b^W-1)$ divides at most two deletions in this rectangle. Three distinct rows violate the ordinary bound. Two deletions in a single row force $M\mid b^t-1$ for some $1\le t\le W$ by subtraction and coprimality, also impossible. The theorem [rectangle_card](Solution.lean#L376) uses a finite set of pairs $(r,t)$ with $A\le r\le A+H$ and $0\le t\le W$. Each pair records the deletion at index $k+t$ in row $r$, with $k>0$ and $k+t<r$. The theorem says that any such set of hits has cardinality at most two.

## 4. Scope and sources

[何沛轩's MathOverflow question 516812](https://mathoverflow.net/questions/516812/composite-repunits-and-near-repunit-primes-across-arbitrary-bases) asks for an internal deletion producing a prime from a composite repunit in every base. The theorems here allow the leading position, require no compositeness condition, and control simultaneous divisibility. They give no existence theorem for prime values. Restricting to internal positions and even lengths at least four is permitted, and the original repunits at those lengths are composite.

The [Lean statement in PR 69385](https://github.com/lefttosolve2/open-math-agents/blob/b27a061b5dc432a246195d88d9cb028f3af72df5/statements/mo-516812.lean) expresses the motivating question. [PR 113816](https://github.com/lefttosolve2/open-math-agents/blob/ecbd1439661041f20cafe283cae79eefe236a006/reductions/mo-516812.R1.lean) separates the two primality conditions. [PR 244375](https://github.com/lefttosolve2/open-math-agents/blob/fe8473bffcf3631c86ce652cc39060e5de425ec4/reductions/mo-516812.R2.lean) restricts to even lengths and splits the bases by parity. [PR 292929](https://github.com/lefttosolve2/open-math-agents/blob/c932f83236882b551aaa9b49f17318252a2bcf9d/reductions/mo-516812.R1.H1.R1.lean) distinguishes the boundary base 19 from larger bases in one branch. [PR 280540](https://github.com/lefttosolve2/open-math-agents/blob/4adaf44a0c9d323b6766f7f2655269c9e4fae6ea/reductions/mo-516812.R2.H1.R1.lean) studies finite length obstructions, presieving and perfect powers within an even row. [PR 286905](https://github.com/lefttosolve2/open-math-agents/blob/23d0a7a82e6e1b641bd4ab8a793f6380272e9b56/reductions/mo-516812.R1.H2.R1.lean) restricts the position of a prime deletion by coprimality and powers of two. This project imports only Mathlib. The present proof develops a short-interval determinant argument into an explicit bound with both row and column spacings. No priority claim is made for the determinant method.

The [bibliography for OEIS A105992](https://oeis.org/A105992) lists C. K. Caldwell and H. Dubner's 1995 paper on decimal near-repunit primes. We located its bibliographic record only and do not claim priority over that paper.

## 5. Verification

The project pins Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Run the following from the project directory.

~~~sh
lake build Solution Challenge
~~~

Solution.lean contains the proofs. Challenge.lean specifies the four targets with intentional proof holes for comparison. The comparator configuration lists the target names and the permitted Lean axioms. Ranbaixin maintains the project. OpenAI Codex with GPT-6.3 Astra developed the argument, formalization and exposition.
