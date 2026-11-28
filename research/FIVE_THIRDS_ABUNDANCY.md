# Can a positive integer have abundancy 5/3?

**First target.** Rule out a solution with exactly two distinct prime factors congruent to 1 modulo 3. This is the smallest possible case and allows arbitrarily many prime factors congruent to 2 modulo 3. Lean gives an equivalence with the equation $61\sigma(v)=65v$ for positive $v$ whose only possible prime divisor congruent to 1 modulo 3 is 61. The equation forces $v$ to be an odd square. The first case under investigation has $v_{61}(v)=4$. [Lean equivalences](../OddPerfect/FiveThirdsReduction.lean) · [Registered results](CLAIMS.md) · [Arithmetic checker](tools/five_thirds_check.py)

**Prior art.** Cohen (1978), p. 525, already analyzes the fixed components $5^1,3^2,13^2$, forces $61^4\mid N$ and prints the residual fraction for the case of equality. Pomerance (1974) gives the factors 131 and 21491. Chein's lemma in Hagis (1980) already forces $3^2\parallel d$ for at most **three** prime divisors $1\bmod3$. The question pursued here is whether all the remaining prime powers can meet both the 13- and 61-adic requirements while keeping just two primes in that residue class. [Claim-by-claim prior-art audit](FIVE_THIRDS_PRIOR_ART.md) · [Cohen's calculation](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3)

## What a solution would give

Write $H(d)=\sigma(d)/d$, where $\sigma$ sums the positive divisors. We want $3\sigma(d)=5d$ with $d>0$. It follows that $3\mid d$. If $d$ were even, $6\mid d$ would give $H(d)\ge H(6)=2$. Thus $d$ and $\sigma(d)$ are odd, and pairing divisors gives that $d$ is a square. If $5\mid d$, then $3^2 5^2\mid d$ and $H(3^2 5^2)>5/3$. Likewise $H(3^2 7^2)>5/3$ excludes 7. Multiplicativity now gives $\sigma(5d)=6\sigma(d)=10d$. Conversely an odd perfect number with $5$ to exponent exactly one gives $H(N/5)=5/3$. A witness would therefore be an odd perfect number after multiplication by five. Exclusion would settle the Euler-component $5^1$ case. [Holdener & Holdener, p. 2](https://cs.uwaterloo.ca/journals/JIS/VOL23/Holdener/holdener4.pdf#page=2)

Put $f_p=v_p(d)$ for $p\mid d$. Call $p$ a supplier of a prime $t$ if $t\mid\sigma(p^{f_p})$. There is exactly one supplier of 5 since $v_5(\sigma(d))=1$. Its base is $1\bmod5$ and its length $f_p+1$ is divisible by 5 but not by 25. Indeed a nontrivial order modulo 5 cannot divide the odd length, and at residue one the valuation is $v_5(f_p+1)$. A primitive divisor of $p^5-1$ gives a second prime $1\bmod5$ dividing $d$. Similarly there are at least two distinct prime factors $1\bmod3$, since $v_3(\sigma(d))=v_3(d)-1\ge1$. A supplier and its primitive divisor of order three are distinct. [Project proof of the two-prime implication](../OddPerfect/DeficientThirdSource.lean)

## Reduce the case of exactly two primes congruent to 1 modulo 3

1. **Fix the power of 3.** The project's theorem gives $3^2\parallel d$ and $13\mid d$. In brief, a supplier contributing two copies of 3 would require length divisible by 9. Its primitive targets of orders 3 and 9, together with the supplier, would be three different primes $1\bmod3$. Thus two possible suppliers contribute at most two copies in total. The positive even value $v_3(d)=1+v_3(\sigma(d))$ must be two. Then $\sigma(3^2)=13$. [Lean theorem](../OddPerfect/DeficientThreeExponent.lean) · [Proof background](DEFICIENT_FERMAT.md)
2. **Identify the supplier of 3.** Now $v_3(\sigma(d))=1$. Write $u$ for its unique supplier and $G(x)=x^2+x+1$. We have $u\equiv1\bmod3$, $3\mid f_u+1$ and $G(u)\mid\sigma(u^{f_u})$. The factor 3 occurs once in $G(u)$. Every other prime divisor has order three for $u$, so it divides $d$, differs from $u$, and is $1\bmod3$. If $u\ne13$, the only possible other prime is 13 and $G(u)=3\cdot13^j$. The complete calculation below gives only $u=1,22$ among nonnegative integers. Hence $u=13$ and $G(13)=3\cdot61$ fixes the second prime as 61.
3. **Fix the power of 13.** Its odd length $L=f_{13}+1$ is divisible by 3. If $L>3$, Bang–Zsigmondy supplies a prime of order exactly $L$ for 13. It divides $\sigma(13^{f_{13}})$ and is $1\bmod3$. It cannot be 13, and 13 has order exactly three modulo 61. This would require a third prime $1\bmod3$. Thus $13^2\parallel d$. [Primitive divisor theorem, §1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0998-3.pdf)

We have obtained

$$
d=3^2\,13^2\,m^2,\qquad 61\sigma(m^2)=65m^2 .
$$

Here $m$ is positive and odd, $\gcd(m,3\cdot5\cdot13)=1$, and 61 is its only prime factor $1\bmod3$. In particular $61\mid m$. Conversely, any such $m$ satisfying the displayed equation would give a solution in the two-prime case by multiplicativity. The problem with three or more primes $1\bmod3$ remains a separate branch. Stanton and Holdener's table also recorded the unrestricted ratio $65/61$ as undetermined in 2007. [Table, pp. 13–15](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf#page=15)

## Which exponents can remain?

Write $f_p=v_p(m^2)$ from here on. Reducing the equation modulo 3 gives $f_{61}+1\equiv2\bmod3$, since $m^2\equiv1$ and each other prime power has divisor sum $1\bmod3$. Thus $f_{61}\equiv4\bmod6$. If another base $x$ had $3\mid f_x+1$, then $x\equiv2\bmod3$ and every prime divisor of $G(x)$ would have order three for $x$. The equation allows just 13 and 61 as such outputs. Also $v_{13}(\sigma(m^2))=1$. We would have $G(x)=13^i61^j$ with $i=0$ or $1$ and $j\ge0$. The complete list below gives only $x=0,3$. Consequently **every prime exponent in $m^2$ is 0 or 4 modulo 6, and is at least four**.

### Checking the two divisor-sum equations for all exponents

Set $z=G(x)$, $C=2x+1$. The curve $Y^2=X^3+CX^2+zX$ has $C^2=4z-3$, discriminant $-48z^2$ and $c_4=16(z-3)$. For both families in the table the displayed model is minimal at 2 and 3 because its discriminant valuations are below 12. At 13 or 61, whenever that prime divides $z$, $c_4\equiv-48$ is a unit, giving minimal multiplicative reduction and conductor exponent one. All other primes have good reduction. At 2 and 3 Ogg's formula bounds the conductor exponent by the valuation of the minimal discriminant. This gives the conductor multiples in the table. Cremona lists every curve over $\mathbb Q$ for these conductors and supplies minimal models, so their maximal $c_4$ bounds $z$. [Silverman, Appendix C, Prop. 16.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=461) · [Cremona's description and scope](https://johncremona.github.io/ecdata/)

| Form of $z$ | Conductor divides | Curves at divisors of that conductor | Largest $c_4$ | All $(j,x)$ for $x\ge0$ |
|---|---:|---:|---:|---|
| $3\cdot13^j$ | $16\cdot27\cdot13=5616$ | 328 | 3,264,303,888 | $(0,1),(2,22)$ |
| $61^j$ or $13\cdot61^j$ | $16\cdot3\cdot13\cdot61=38064$ | 318 | 2,682,589,456 | $(0,0)$ for $61^j$, $(0,3)$ for $13\cdot61^j$ |

For each allowed multiplier the checker increases $j$ until $16(z-3)$ exceeds the catalogue maximum and tests whether $4z-3$ is a square. Run `python3 research/tools/five_thirds_check.py` from the repository root. To replay the table bounds as well, pass a directory containing the four original `allcurves` files covering conductors 0–39999. The checker verifies their SHA-256 hashes, counts the relevant curves and recomputes $c_4$ from each model. Both modes were run. Catalogue completeness is an external premise of this argument. [Original data files](https://github.com/JohnCremona/ecdata/tree/master/allcurves) · [Checker](tools/five_thirds_check.py)

## Next proof target

### What Lean establishes

| Step | Proof and dependence |
|---|---|
| Identify the two primes and their fixed components | Lean proves the complete natural solution list for $x^2+x+1=3\cdot 13^j$ using the Pell equation $X^2-3Y^2=1$. The two possibilities are $(x,j)=(1,0),(22,2)$. Primality excludes both possible alternative suppliers. The resulting identification of 13 and 61 requires no curve table. [Two-prime proof](../OddPerfect/FiveThirdsTwoPrimes.lean) |
| Remove $61^4$ and recover the original witness | Existence in this subcase is equivalent to a positive residual integer $u$ satisfying the displayed residual balance below, with every prime factor $2\bmod 3$. A solution of that residual equation with that support reconstructs $d=3^2 13^2 61^4 u$. [Both directions](../OddPerfect/FiveThirdsReduction.lean) |
| Restrict exponents | At exact $61^4$, if $3\mid v_p(u)+1$ then the entire $p^2+p+1$ divides $13\cdot61^3$. This implies $p<1718$. Lean checks every residue-eligible integer below that bound. For arbitrary exponents of 61 the analogous conclusion for other primes takes the published integral-point statement for $Y^2=X^3-8112$ as an explicit parameter. The proof of $v_{61}(v)\equiv4\bmod6$ and the exclusions of lengths divisible by 11 and 17 are independent of that parameter. [Finite proof](../OddPerfect/FiveThirdsLengths.lean) · [Conditional theorem](../OddPerfect/FiveThirdsMordell.lean) · [61-exponents](../OddPerfect/FiveThirdsSixtyOneLengths.lean) · [Authors' row −8112, p. 15](https://personal.math.ubc.ca/~bennett/0-10%5E6.pdf#page=15) |
| Test suppliers | Exactly one component supplies 13, and the components of 131 and 21491 supply neither 13 nor 61. A common supplier forces two additional primes, of respective multiplicative orders 13 and either 65 or 793 for the supplier base. All three primes are $14\bmod39$. This rules out overlap whenever at most two residual primes are in that class, even if the cofactor has arbitrarily many other prime divisors. [Valuations and suppliers](../OddPerfect/FiveThirdsSuppliers.lean) · [Common-supplier proof](../OddPerfect/FiveThirdsJointSupply.lean) |

The prime 12689 at length $13\cdot61^3$ meets both exact valuation requirements. Its geometric sum also contains 6397, which is $1\bmod3$ and cannot occur in this residual cofactor. Lean rules out the entire class $p\equiv12689\pmod{6397}$ whenever $13\mid v_p(u)+1$. This illustrates why valuation totals alone cannot finish the argument. [Lean witness and class exclusion](../OddPerfect/FiveThirdsSupplierResidue.lean)

### Where the proof stops

For disjoint suppliers, take the unique source of 13 and partition the three copies of 61 among its other sources as $3$, $2+1$, or $1+1+1$. For overlapping suppliers, track the two forced targets, allowing either to coincide with an already known prime when permitted. In each case the next result needed is a forbidden prime, excess valuation, or descent valid for every remaining cofactor. The present results give no upper bound on the number of primes $14\bmod39$.

**Start with $f_{61}=4$.** Write $m^2=61^4 w^2$ with $61\nmid w$. Because $\sigma(61^4)=5\cdot131\cdot21491$, the equation becomes

$$
131\cdot21491\,\sigma(w^2)=13\cdot61^3\,w^2 .
$$

The primes 131 and 21491 must divide $w$. Exactly one copy of 13 and exactly three copies of 61 must come from the divisor sums of its prime powers. The following restrictions also hold for larger $f_{61}$ whenever 61 supplies 5, with the required number of copies of 61 then equal to $f_{61}-1$.

| Required prime | Where it can come from |
|---|---|
| 13 | A unique base $s\equiv14\bmod39$ with $13\parallel f_s+1$. The order modulo 13 divides both 12 and the odd length, which is prime to 3, hence equals one. Thus $f_s\ge12$. A primitive prime of order 13 for $s$ forces a second, distinct prime $14\bmod39$ in $m$. The base 61 fails the residue test. The base 21491 also fails. If 131 supplied 13, the factor $79\mid\Phi_{13}(131)$ would force a further prime $1\bmod3$. Here $\Phi_{13}(x)=1+x+\cdots+x^{12}$. |
| 61 | At a contributing base the order modulo 61 is 1 or 5 since it divides 60 and the length is prime to 6. The base 21491 has order outside this pair. The base 131 has order five, but its length cannot be divisible by 5 because $131\equiv1\bmod5$ and 61 already supplies the sole copy of 5. The base 61 cannot supply itself. |

The next question is whether the remaining primes can supply **both** exact valuations in the displayed equation. A common supplier is possible a priori. If its order modulo 61 is one, its length must be divisible by $13\cdot61$. If its order is five, the length must be divisible by $13\cdot5$. Several components may share the three copies of 61. A proof must cover those possibilities and arbitrary further prime factors. Checking $\Phi_{13}(s)$ alone already has a useful counterexample to a simple approach. The admissible base 53 gives $13\cdot3297113\cdot11681692691969$, and both additional primes are $2\bmod3$. This is a local example, with no $m$ known to realize it.

**Then vary $f_{61}$.** Keep both exact valuations $v_{13}(\sigma(m^2))=1$ and $v_{61}(\sigma(m^2))=f_{61}-1$. Split according to whether 61 supplies 5. Some infinite exponent classes already drop out. If $11\mid f_{61}+1$, the prime $199\mid\sigma(61^{10})$ is forced. If $17\mid f_{61}+1$, the prime $103\mid\sigma(61^{16})$ is forced. Each would be a further prime $1\bmod3$, so this also disposes of the individual exponents 10 and 16. The cases $f_{61}=4$ and, for example, $f_{61}=22$ survive these particular length tests. [Exact divisibility checks](tools/five_thirds_check.py)

**To reach the full $5/3$ problem**, a contradiction for all $m$ here would establish that every solution has at least three primes $1\bmod3$. At exactly three, Chein–Hagis already forces $3^2\parallel d$ and $13\mid d$. For four or more, reopen the exact balance $v_3(d)-1=\sum_{p\mid d,\;p\equiv1\bmod3} v_3(v_p(d)+1)$. The next structural question is whether a new prime $1\bmod3$ is forced outside any proposed collection of suppliers and their outputs. The fixed catalogue bounds used above depend on the specific output primes 13 and 61. Extending the argument requires control as those primes vary or a descent that applies to every finite collection. [Project branch map](BRANCH_MAP.md)


## Parked questions

- **Ochem–Zelinsky Question 10.** Resume with $y=29$ and $y^2+y+1=13\cdot67$. Test both assignments of the two output primes against the integral-point data. [Authors’ Question 10](https://arxiv.org/html/2607.19746v1#S4)
- **Euler component $293^5$.** Resume at $v_3(N)=2$ and use the actual sources of 293 to constrain the remaining reciprocal sums. The $v_3(N)=6$ case has a separate list of forced factors. [Existing factor-chain handoff](EULER_293_FACTOR_CHAINS.md)
