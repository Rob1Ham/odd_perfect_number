# Reading notes on the Euler component 293⁵

28 November 2026. The initial reading was checked against local checkpoint 2e194c2. The [subsequent factor-chain investigation](EULER_293_FACTOR_CHAINS.md) gives the Lean proofs of the length exclusions, an additional excluded family, and the remaining cases. No literature priority is claimed.

## What the two papers give

Write a hypothetical odd perfect number as $N=q^a m^2$, with $q\nmid m$, and let $I=\sigma(m^2)/q^a$. For $d=(a+1)/2$ the two coprime factors of $\sigma(q^a)/2$ are $R=(q^d-1)/(q-1)$ and $S=(q^d+1)/2$. The two exact equations are $m^2=IRS$ and $\sigma(m^2)=q^a I$.

Hirakawa's Theorem 1.1 excludes square and prime-times-square indices when $a>1$. His Theorem 2.3 excludes square geometric sums at prime bases $q\equiv1\pmod4$. Lemma 2.5 handles the unweighted square equation $q^d+1=2y^2$ when $d\ge3$ and $3\nmid d$. In the local Lean library the more general Fermat premise remains explicit. For nonsquare $S$ and exactly two primes of odd multiplicity in $I$, the repo already proves that $d$ is prime. [Hirakawa, §§1–2](https://arxiv.org/pdf/2309.17084v3) · [Local Lean statements](../OddPerfect/HighEulerHalfSumReduction.lean)

Gallardo's Proposition 5 would exclude a further two-prime case. The inference from (31) to (32), p. 8, drops the prime $p_1$ from the squarefree part of $SR$. Equation (31) forces the valuation of $SR$ at $p_1$ to be odd, whereas (32) makes it even. At $q=293,d=3$, $R=86143$ is prime and $S=79\cdot399^2$. Thus $p_1p_2SR$ is a square with $(p_1,p_2)=(86143,79)$, while $SR/79$ is nonsquare. This checks the failed algebraic implication. The example supplies no odd perfect number and leaves the proposition's conclusion undecided here. [Gallardo, pp. 2 and 8–9](https://math.colgate.edu/~integers/w58/w58.pdf)

## Two exponent restrictions from perfection

Let $K=79\cdot86143$. Since $RS=399^2K$, the two equations give $I=Kt^2$, $m=399Kt$, and $\sigma((399Kt)^2)=293^5Kt^2$ for a positive odd $t$ coprime to 293. Its prime factors may overlap $399K$. In particular $3,7,19,79$ all divide $N$, and with $k=v_3(t)$ we have $e=v_3(N)=2+2k$.

For a divisor $D$ of $N$, its abundancy $\sigma(D)/D$ is at most 2. This follows prime by prime from the increasing partial sums $1+1/p+\cdots+1/p^j$. For the exact prime power $3^e$ in $N$, every odd prime power dividing $\sigma(3^e)$ divides $N$, by multiplicativity and perfection.

1. **If 3, 7 and 19 divide an odd perfect number, then $5\nmid(e+1)$.** Otherwise $e\ge4$ and $121=\sigma(3^4)$ divides $\sigma(3^e)$ by geometric-series divisibility. The primes 7 and 19 are both 3 modulo 4, so they occur to even exponents. The resulting divisor $3^4 7^2 11^2 19^2$ has abundancy $127/63>2$.
2. **If $3^4$, 7, 19 and 79 divide an odd perfect number, then $3\nmid(e+1)$.** Otherwise $13=\sigma(3^2)$ divides $\sigma(3^e)$. The divisor $3^4 7^2 13\,19^2 79^2$ has abundancy $9250934/4624581=2+1772/4624581$. This uses only one factor of 13.

For the 293⁵ candidate this excludes every $k\equiv1\pmod5$ and every **positive** $k\equiv0\pmod3$. The restrictions cover unbounded sets of exponents and leave infinitely many possibilities, including $k=2$.

When $k=0$, 3 does not divide the right side of the exact divisor-sum equation. Every prime $p\in\{7,19,79,86143\}$ is 1 modulo 3 and occurs once in $399K$. If $p\nmid t$, its contribution $\sigma(p^2)$ is divisible by 3, a contradiction. Also $3^2$ occurs exactly in $N$, forcing $13\mid t$. If 13 occurs just once in $t$, then $3\mid\sigma(13^2)$, again impossible. Hence $13^2\cdot7\cdot19\cdot79\cdot86143\mid t$. The same $13^2\mid t$ argument applies to the repo's second example $(q,a)=(17,13)$ when $3\nmid t$. There $R=25646167$, $S=22796593\cdot3^2$ and $m=3\cdot25646167\cdot22796593\cdot t$. [Repository examples](NO_GO.md)

## What Cohen's elliptic-curve test decides

For $d=3$, a second block of the form $S=\ell y^2$ gives $q^3+1=2\ell y^2$. With $D=2\ell$, it yields the rational point $P=(Dq,D^2y)$ on $Y^2=X^3+D^3$. The doubling formula simplifies to

$$
x(2P)=\frac{Dq(q^3-8)}{4(q^3+1)}=\frac{q(q^3-8)}{4y^2}.
$$

For odd positive $q$ the numerator is odd, so $2P$ has a nonintegral coordinate. Cohen, Theorem 8.1.10 and Corollary 8.1.11 (printed pp. 524–525), imply that $P$ has infinite order. For $q=293,\ell=79,y=399$, exact doubling gives $x(2P)=818894273/70756$. A rank-zero proof can exclude other fixed twists, but it cannot exclude this one. Positive rank concerns rational points. The divisor-sum condition on $m$ remains necessary for an odd perfect number. [Cohen, Volume I](https://doi.org/10.1007/978-0-387-49923-9)

## Testing the exact exponents 2 and 6

Write $H(n)=\sigma(n)/n$. At $e=2$, the lower divisor from the forced factors of $t$ gives

$$
H(N)\ \ge\ H(293^5)H(3^2)\prod_{p\in\{7,13,19,79,86143\}}H(p^4).
$$

Multiplying the right side by $H(47^2)$ gives a rational number greater than 2 (approximately 2.00088344). Thus every additional prime through 47 is excluded: 5, 11, 17, 23, 29, 31, 37, 41, 43 and 47. An additional prime would occur at least squared because the Euler prime is already fixed. The bound with 53 in place of 47 is below 2. Two consequences at unbounded exponents are $7\nmid(v_7(N)+1)$ and $11\nmid(v_{13}(N)+1)$, since $29\mid\sigma(7^6)$ and $23\mid\sigma(13^{10})$.

At $e=6$, $\sigma(3^6)=1093$ is prime, so $1093^2\mid N$. The corresponding lower divisor uses exponent 2 for 7, 19, 79, 86143 and 1093. Multiplying its abundancy by $H(13^2)$ exceeds 2. This excludes 5, 11 and 13. Consequently $\gcd(v_{1093}(N)+1,65)=1$: a multiple of 5 in that length forces 11, and a multiple of 13 forces 13. These are exclusions within both cases. Neither exact exponent has been eliminated.

There is a restriction involving the whole support. Since $293\mid\sigma(m^2)$, some prime $p\mid m$ supplies 293. Write $f=v_p(N)$. If $p\equiv1\bmod293$, reducing the geometric sum gives $293\mid f+1$. Otherwise the order of $p$ modulo 293 divides $f+1$ and $292=4\cdot73$. Since $f$ is even, the only nontrivial possible order is 73. Thus $73\mid f+1$ or $293\mid f+1$, and $f\ge72$. This applies to every candidate with the specified Euler component. The prime 3 cannot supply 293 at any even exponent, since $3^{146}\equiv-1\pmod{293}$. [Standalone Lean proof and exclusion corollary](Euler293Supplier.lean)

**If only the already forced primes can supply 293.** On either exact-exponent branch, every forced ordinary prime other than 86143 has $p^{146}\equiv-1\bmod293$ (check 3, 7, 13, 19, 79 and 1093). Its order is even, so its even-exponent divisor sum cannot supply 293. The prime $P=86143$ is 1 modulo 293. Therefore either a prime outside the forced list supplies 293, or, writing $f=v_P(N)$, one has $293^5\mid f+1$. Indeed $\sigma(m^2)=293^5Kt^2$ with $293\nmid Kt$, and lifting the exponent gives $v_{293}(\sigma(P^f))=v_{293}(f+1)$.

In the latter case at least five distinct further primes divide $N$. For $i=1,\ldots,5$, the integer $\Phi_{293^i}(P)$ divides $\sigma(P^f)$, exceeds 293, and contains 293 exactly once by the same valuation identity. Any other prime divisor $r_i$ has $\operatorname{ord}_{r_i}(P)=293^i$: its order divides $293^i$, and if it divided $293^{i-1}$ the cyclotomic factor would be 293 modulo $r_i$. These orders distinguish all five primes. In particular $r_5\equiv1\bmod 2\cdot293^5$ and $r_5\ge4318849769387$. Neither the Euler prime nor any forced ordinary prime can be one of these $r_i$: 86143 divides none of its own geometric sums and all the others on either forced list are 3, 7, 13, 19, 79 or 1093, none 1 modulo 293. This alternative is compatible with unbounded support.

## Why any fixed modulus can survive both cases

**Claim.** Fix $e=2$ or $6$. For every positive modulus $M$, every $\varepsilon>0$ and any prescribed minimum number of distinct prime factors, there exists an odd integer $N=293^5(399Kt)^2$, with $293\nmid t$ and $v_3(N)=e$, such that

$$
\sigma((399Kt)^2)\equiv293^5Kt^2\pmod M,\qquad 2-\varepsilon<H(N)<2.
$$

These integers are deficient. Their factorizations can vary with $M$ and $\varepsilon$.

1. Enlarge $M$ to an even multiple if necessary. Put $A=\sigma(3^e)$, and let $F$ consist of 7, 19, 79, 86143 and the prime divisors of $A$. All differ from 3 and 293. Pick an odd prime $b$ larger than every prime divisor of $M$. Write $B=(b-1)/2$, $m_0=3^{e/2}\prod_{p\in F}p^B$ and $t_0=m_0/(399K)$. Choose $b$ sufficiently large that $t_0$ is integral and $A\mid t_0^2$.
2. Every $\sigma(p^{b-1})$ for $p\in F$ is coprime to $M$. For a prime $r\mid M$, a residue $p=0$ gives a sum of 1 modulo $r$, and $p=1$ gives $b\not\equiv0$. At any other residue a vanishing sum would require order $b>r-1$. Therefore for $C=\sigma(m_0^2)$ and $T=293^5Kt_0^2$ we have $\gcd(C,M)=\gcd(A,M)\mid T$. Choose a positive $h$ with $Ch\equiv T\pmod M$. Both $C,T$ are odd and $M$ is even, so $h$ is odd.
3. Pick an arbitrarily large fresh prime $s\equiv1\bmod M$ and set $m=m_0s^{(h-1)/2}$. Such primes exist by the elementary cyclotomic argument. Choose a large integer $u$ divisible by $M$ and by every prime up to the desired bound. Any prime factor $s$ of $\Phi_M(u)$ is coprime to $uM$, and $u$ has order $M$ modulo $s$. Now $\sigma(s^{h-1})\equiv h$ and $s^{h-1}\equiv1\pmod M$, giving the normalized congruence. The core upper bound for abundancy is $H(293^5)H(3^e)\prod_{p\in F}p/(p-1)$. This is below 1.959 for $e=2$ and 1.879 for $e=6$. Multiplication by $s/(s-1)$ preserves strict deficiency for large $s$.
4. Let $L=2M\varphi(M)$. Appending $p^L$ to $N$ for any fresh prime $p\nmid M$ preserves the congruence and the Euler form. Indeed $p^L\equiv1$ and $\sigma(p^L)\equiv1\bmod M$: the first $L$ terms form $2M$ identical blocks of length $\varphi(M)$ modulo $M$, followed by the final 1. First append any required finite number of sufficiently large primes while retaining $H(N)<2$. To approach 2, use further primes larger than a chosen threshold. The product of their abundancies diverges since each is at least $1+1/p$ and the reciprocal-prime sum diverges. Stop just before first reaching or passing 2. Each factor is at most $p/(p-1)$, which can be made arbitrarily close to 1, so this last deficient value exceeds $2-\varepsilon$.

**Exact valuation tests.** A prescribed finite list of primes can also be asked to have equal valuations on the two sides of the normalized equation. First use a modulus divisible by all those primes when choosing $b$. With $t_0$ fixed, enlarge the powers of those same primes to at least $1+v_r(T)$ and recompute $h$. No new prime divisor is introduced in this enlargement. Choose the correction and padding primes outside the list. The right-side valuations remain fixed and the congruences now ensure exact equality of the monitored valuations. The assertion permits these common values to depend on the construction.

**Concrete replay.** Take $M=3^5\cdot293^6=153748892365256907$, $b=307$, and $s=40M+1$. The choices $h=73569446396605817$ for $e=2$ and $h=161794909485623025$ for $e=6$ work. The Python checker verifies the two modular identities, a Lucas primality certificate for $s$, both deficiency bounds, and the preceding divisor computations without expanding either enormous $N$. [Exact checker](tools/euler293_check.py)

**What actually rejects these two integers.** In both explicit replays the exact 7-component is $7^{306}$. The checker finds

$$
\gcd\big(\sigma(7^{306}),\,293\cdot3\cdot s\cdot{\textstyle\prod_{p\in F}}p\big)=1 .
$$

Thus every prime of this particular output is missing from the candidate. This gives a concrete witness to failure of the integer equation even though the whole preselected congruence passes. For an arbitrary $t$, its support can contain these output primes and its exponent of 7 can differ.

### Extension to unbounded exponents

The construction works for every odd prime length $\ell=e+1$ other than 5. For $\ell=5$ the earlier abundancy contradiction excludes the candidate. For the other lengths take $A=(3^\ell-1)/2$ and include **all** its prime factors in $F$. As above $293\nmid A$. It remains to bound the abundancy of the core.

For $\ell=3,7,11,13,17,19$ the respective factorizations of $A$ are $13$, $1093$, $23\cdot3851$, $797161$, $1871\cdot34511$, $1597\cdot363889$. Direct substitution gives a bound below 2 in each instance. For $\ell\ge23$, every prime $r\mid A$ has order $\ell$ for the base 3, so $r\equiv1\bmod 2\ell$. List the distinct primes as $r_1<\cdots<r_j$. Then $r_i\ge2i\ell+1$, and $27^j<A<3^\ell$ gives $j<\ell/3$. If $H_j^{*}=\sum_{i=1}^j1/i$, then

$$
\sum_{r\mid A,\ r\ \mathrm{prime}}\frac1r < \frac{H_j^{*}}{2\ell}<0.06 .
$$

For $j\le7$ use $H_7^{*}/46<0.06$. For $j\ge8$, use the decrease of $H_j^{*}/j$ and $H_8^{*}/48<0.06$. Hence the additional factor $\prod_{r\mid A,\ r\ \mathrm{prime}}r/(r-1)$ is less than $1/(1-0.06)$, by $\prod(1-1/r)\ge1-\sum 1/r$. The limiting core before these factors, $H(293^5)(3/2)\prod_{p\in\{7,19,79,86143\}}p/(p-1)$, is strictly below 1.88. Their product is therefore strictly below 2. This proves the stated approximation result without any assumption about primality of the repunits.

### What remains for an exclusion

A single multiplier $t$ would have to satisfy the equation over the integers. In particular it would have to absorb every output prime outside the fixed factors on the right at the multiplicity the equation requires. Our construction checks any preselected finite set and allows fresh, unchecked output primes. It leaves room for an argument that locates an unmatched output prime after seeing $t$, or for a well-founded descent that works for every possible support. No such argument was found here. Both $e=2$ and $e=6$, and the full $293^5$ case, remain open in this analysis.

Pomerance §5.17 already uses the factor 86143 at base 293 under a six-component hypothesis. The present problem permits arbitrarily many prime factors. [Pomerance's paper](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf)

The standalone supplier theorem and exclusion corollary were replayed with the pinned Lean environment. Both reported only the three permitted foundations. The public project build and audit also passed at 2e194c2 (10,125 named theorems, 61,380 declarations). The modular construction and the prime exclusions above are written proofs with independent exact-arithmetic checks; they are outside that Lean audit.
