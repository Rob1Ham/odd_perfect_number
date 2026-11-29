# Which factorizations can still contain the Euler component 293⁵?

Let $N=293^5m^2$, with $m$ odd and $293\nmid m$. Write $e=v_3(N)$ and $H(a)=\sigma(a)/a$. The full exclusion remains open in this project. A contradiction using the actual factors of three components excludes the infinite family $253\mid e+1$.

## The contradiction for multiples of 253

The length $e+1$ is a multiple of both 11 and 23. The identities $\sigma(3^{10})=23\cdot3851$ and $47\mid\sigma(3^{22})$ force all three primes into $N$. Every ordinary exponent is even. The Euler component contributes $3^2 7^2 19^2\cdot79\cdot86143$ to the odd part of its divisor sum. Hence the following $D$ divides $N$:

$$D=293^5\,3^{16}(7\cdot19\cdot79\cdot86143\cdot23\cdot47\cdot3851)^2.$$

| Divisor tested | Abundancy, rounded | Consequence |
| --- | ---: | --- |
| $D$ | 1.999527194 | The initial factors fit. |
| $D\cdot7^2$ | 2.005254447 | $7^2$ is the exact 7-component. |
| $D\cdot37$ | 2.053568469 | $37\nmid N$. |
| $D\cdot19^2 23^2$ | 1.999982014 | These two exponent increases still fit. |
| $D\cdot19^2 23^2 47^2$ | 2.000001269 | This divisor is impossible. |

The exact 7-component supplies another 19 through $\sigma(7^2)=3\cdot19$, forcing $19^4\mid N$. With $23^2$ exact, $\sigma(23^2)=7\cdot79$ would supply a third 7, so $23^4\mid N$. With $47^2$ exact, $\sigma(47^2)=37\cdot61$ would force the excluded prime 37, so $47^4\mid N$. These implications force the last divisor in the table. Lean checks the underlying integer inequalities.

## The exact exponents 2 and 6

In the [original two examples](GALLARDO_HIRAKAWA_COHEN.md), the prime 8597 gives a concrete missing factor of $\sigma(7^{306})$. To test the same argument after absorbing its outputs, take $v_7(N)=306$ or 4. At $e=2$ choose $19^4$; at $e=6$ choose $19^{80}$. In the latter case, the length 81 supplies exactly the four copies of 3 still needed after $\sigma(293^5)$. The checker certifies the complete factorizations at 19.

For each $j=0,\ldots,5$, choose the length $293^j$ at 86143 when $j>0$, and the length $73\cdot293^{4-j}$ at 1229 when $j<5$. A base designated this way supplies $j$ or $5-j$ copies of 293 respectively. If $j=0$, 86143 remains a forced divisor with a freely chosen nonsupplying length. The tests check exact valuations by modular exponentiation. They bound all the primes in the large cyclotomic factors by multiplicative order, without assuming those factors prime. The 24 combinations give the following upper bounds after absorbing **all** output factors from the fixed sources.

| $e$ | Exact 19-component | Largest certified upper bound on $H$ | Configurations |
| --- | --- | ---: | ---: |
| 2 | $19^4$ | 1.990847 | 12 |
| 6 | $19^{80}$ | 1.917755 | 12 |

Actual factors also restrict the case where 86143 supplies any of the five copies. Both 587 and 3517 divide $\sigma(86143^{292})$, so both must occur in $N$. The prime 587 cannot supply 86143 in return at an even exponent. At $e=2$, a return from 3517 would require a length divisible by 3 and would supply a third copy of 3. Longer paths through other primes remain possible. [Exact arithmetic checks](tools/euler293_frontier_check.py)

For an arbitrary set of suppliers, write $n_p=v_p(N)+1$. Put in $A$ the actual suppliers congruent to 1 modulo 293 and in $B$ the suppliers of order 73. These exhaust the possibilities. Lifting the exponent at each supplier gives the exact constraint

$$\sum_{p\in A\cup B}v_{293}(n_p)+\sum_{p\in B}v_{293}(p^{73}-1)=5.$$

In particular, the contribution of an order-73 supplier need not equal one even when its length is coprime to 293. A proof that enumerates only ordinary primes below a fixed bound, or assumes all the values in the second sum are one, leaves additional cases.

## Two further primes when 17 divides the number

For $N$ odd perfect with exact Euler component $293^5$, the factorization $\sigma(293^5)/2=(3\cdot7\cdot19)^2\cdot79\cdot86143$ forces $3,7,19,79,86143$. If $v_3(N)=2$, then $\sigma(3^2)=13$ also forces 13. If $v_3(N)=6$, then $\sigma(3^6)=1093$ also forces 1093. The following published condition applies as soon as $17\mid N$. [Pomerance, §§1.13 and 5.17](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf)

There must be **two distinct prime divisors $1\bmod17$**. Indeed $17\nmid293+1$, so Pomerance’s §1.13 applies, also recorded as (34) by Hagis. Equivalently, $17\nmid\sigma(293^5)$, so an ordinary component supplies 17. Its base is $1\bmod17$ and its exponent length is divisible by 17. A prime of order 17 for that base supplies the second distinct divisor. Neither belongs to $\{3,7,17,19,79,293,1093,86143\}$, as none of the eight is $1\bmod17$. Thus $17\mid N$ requires **two primes outside these eight** at every exponent of 3. At $v_3(N)=6$, a further theorem requires a prime outside the eight whose divisor sum supplies 3. That prime could be one of the two. [Hagis, (34), p. 1028](https://doi.org/10.1090/S0025-5718-1980-0572873-9) · [Nielsen, Lemmas 5–6](https://mathdept.byu.edu/~pace/NotEight_web.pdf#page=7) · [Lean proof of the two outside primes](../OddPerfect/Euler293Seventeen.lean) · [Audited outside supplier of 3](../OddPerfect/Euler293OutsideThree.lean)

## Extending a finite chain

The following is a written argument about finite deficient integers. It explains why identifying a missing factor in one test integer does not ensure that the same rule works at a fixed depth for every multiplier.

1. Suppose unassigned output prime $p$ must absorb $b$ copies. Choose a prime length $L$ larger than $b+1$, $p$, and every prime already reserved. Every prime factor of $\sigma(p^{L-1})$ has order $L$ for base $p$. Indeed, the only possible exception is $L$, which would require $p\equiv1\bmod L$. Thus all these output primes are new and are $1\bmod 2L$. Listed in order, the $i$th is at least $2Li+1$. Their number is at most $L\log(p)/\log(2L+1)$. For fixed $p$, their reciprocal sum tends to zero as $L$ increases. Charging each new prime $r$ its limiting abundancy $r/(r-1)$ thus costs arbitrarily little. This absorbs every incoming multiplicity and processes the whole outgoing factorization.
2. To make incoming counts exact on any finite set of old sources, let $h$ be the product of the prime powers still missing there. Omit the step if $h=1$. The deficit at 2 is already zero and $h$ is odd. Take $T$ above every reserved prime and every factor of $h$. By Linnik's theorem there is a prime $s\equiv1\bmod\prod_{p\le T}p$ with $\log s=O(T)$, using the Chebyshev bound for the primorial. Give $s$ exponent $h-1$. For every odd prime $r\le T$, lifting the exponent gives $v_r(\sigma(s^{h-1}))=v_r(h)$. Any other prime factor exceeds $T$. The sum of reciprocals of those other distinct primes is at most $\log(\sigma(s^{h-1}))/(T\log T)=O_h(1/\log T)$. For this fixed $h$, the remaining positive abundancy margin suffices for $s$ and all its outputs. [Linnik's bound as stated by Xylouris, p. 65](https://www.impan.pl/shop/publication/transaction/download/product/83078)
3. These two steps can be repeated any prescribed finite number of times. When stopping, assign sufficiently large even exponents to all unassigned boundary primes as in step 1, with lengths exceeding every prime then present. Their outgoing sums cannot change an incoming count at a protected vertex. The resulting finite integer is deficient and has exactly the prescribed valuations at the protected vertices. The newest correction prime and boundary outputs can still fail the global equation. There is no bound here on the number of steps needed to reach such a failure as a function of a complete candidate.

This construction also applies to many of the remaining prime **and composite** lengths. Suppose $n=e+1>1$ has at most four distinct prime divisors, each greater than 100,000, with arbitrary multiplicities. A prime $r\mid(3^n-1)/2$ has odd order $d>1$ dividing $n$. Thus $r>200{,}000$. For each such $d$, the product of distinct primes of order $d$ is at most $3^d-1$, so there are at most $d$ of them. Their reciprocal sum is at most $(1+1/2+\dots+1/d)/(2d)\le 1/\sqrt d$. Summing over divisors gives

$$\sum_{r\mid(3^n-1)/2,\ r\ {\rm prime}}\frac1r
\le \prod_{\ell\mid n,\ \ell\ {\rm prime}}(1-\ell^{-1/2})^{-1}-1
< (300/299)^4-1 < 0.02.$$

Use the same choices for supplying 293, leaving the exponents at 7 and 19 free. The bound $H(293^5)(3/2)\prod_{p\in\{7,19,79,86143,1229\}}p/(p-1)<1.89$ covers the fixed bases. The reciprocal sum for the remaining supplier outputs is below 0.01, as certified using both complete lists of orders. Their combined contribution gives an upper bound $1.89/(1-0.03)<2$. No prime from the 3-component hits a capped base. The correction in step 2 can supply the remaining $e-2$ copies of 3. This proves survival of the finite tests over these unbounded families; it makes no assertion of perfection.

## Inverse abundancy at the two exact exponents

Peel off both $293^5$ and $3^e$, writing $N=293^5 3^e u^2$ with $\gcd(u,3\cdot293)=1$. The required index of $u^2$ is $R_e=2/(H(293^5)H(3^e))$. For $e=2,6$ the reduced values are $2159424884693/1564925682229$ and $174913415660133/131574136205869$, respectively. Even allowing all prime exponents in the reduced denominator to tend to infinity gives only $129300643/95691456<R_2$ and $141325602799/113202992448<R_6$. Thus no divisor $D$ of either denominator and $p\mid D$ can meet the requirement $R_e<H(pD)$ in Stanton–Holdener's criteria. Artjuhov's finiteness result as presented by Pollack requires an upper bound on the number of distinct primes. Fixing these two prime powers supplies no such bound in this argument. [Stanton–Holdener, Theorems 3.2 and 4.2 and Lemma 4.1](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf) · [Pollack, Theorem 5](https://www.pollack-math.net/dickson-fixed.pdf)

## How many copies of 293 must come from other primes?

Suppose $293^5$ is the Euler component and $v_3(N)=2$. If $53\mid N$, the component at 86143 cannot supply 293. A length at 53 divisible by 293 would force 587 and 1759, exceeding the available abundancy together with the fixed components. The length and order tests then cap the contribution from 53 at one. Exact valuation of the divisor-sum equation gives at least four copies from primes outside $\{53,86143\}$. A single outside component could contribute several copies. The case $53\nmid N$ remains open. [Prime-by-prime proof](../OddPerfect/Euler293SupplierBudget.lean)

When $v_3(N)=6$, $17\mid N$ and 86143 supplies 293, the length $v_7(N)+1$ is coprime to five. At every $v_3(N)\ge4$, the presence of 17 also excludes $7\mid v_7(N)+1$. The global case still allows other suppliers and arbitrarily large exponents. [Length restrictions at seven](../OddPerfect/Euler293SupplierBudget.lean)

At exact $3^6$ with $17\mid N$, some prime outside $\{3,7,17,19,79,293,1093,86143\}$ must supply three. The known components force an abundancy too large if any of 31, 37, 43, 109 or 127 is added. The corresponding forbidden geometric sums leave the known components with at most five copies of 3. Perfection requires six. This identifies a necessary outside supplier for every choice of the exponents at the other primes. [Formal supplier theorem](../OddPerfect/Euler293OutsideThree.lean)

## The remaining mathematical question

After the exponent exclusions, the cases are $e=2$, $e=6$, and even $e>6$ with $\gcd(e+1,15)=1$ and $253\nmid e+1$. On each, any candidate must satisfy the full equation below, including every input and output prime. The [initial restrictions](GALLARDO_HIRAKAWA_COHEN.md#testing-the-exact-exponents-2-and-6) still apply to $t$. In particular at $e=2$, $13^2\cdot7\cdot19\cdot79\cdot86143\mid t$, and at $e=6$, $1093^2\mid N$. In either case 86143 supplies all five copies of 293 or some outside prime supplies at least one. The tests using 1229 cover concrete instances of the second possibility. Other outside suppliers remain unrestricted except by the actual equation and the proven order constraints.

Put $K=79\cdot86143$ and $M_0=399K$. The exact missing lemma is that for **every** admissible odd $t$ coprime to 293 there exists a prime $p$ with

$$v_p\!\left(\sigma((M_0t)^2)\right)>v_p\!\left(293^5 Kt^2\right).$$

The equivalence with the requested exclusion is a Lean theorem. Indeed $\sigma(N)>N$ for $N>1$, so $\sigma(N)\mid2N$ already forces equality. The normalized version follows by cancelling the known Euler divisor sum. A proof could use the whole finite support and its actual exponents. The existing [strong connectivity theorem](CUTS.md) gives a path back to the Euler component, but provides no bound on the lengths of such paths or a strictly decreasing quantity. Neither the factor chains nor the divisor-sum equality currently supply such a descent.
