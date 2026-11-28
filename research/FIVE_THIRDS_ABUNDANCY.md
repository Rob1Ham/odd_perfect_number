# Can a positive integer have abundancy 5/3?

**First target.** Rule out a solution with exactly two distinct prime factors congruent to 1 modulo 3. This is the smallest possible case and allows arbitrarily many prime factors congruent to 2 modulo 3. Lean gives an equivalence with the equation $61\sigma(v)=65v$ for positive $v$ whose only possible prime divisor congruent to 1 modulo 3 is 61. The equation forces $v$ to be an odd square. The exponent of 61 is four or at least 52. For every such exponent Lean now proves that every prime occurring in $v$ has exponent 0 or 4 modulo 6. [Lean equivalences](../OddPerfect/FiveThirdsReduction.lean) · [Registered results](CLAIMS.md) · [Arithmetic checker](tools/five_thirds_check.py)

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

**Direct proof of the fixed quadratic equation.** For $G(x)=13\cdot61^j$, square tests modulo 7 and 97 give $3\mid j$. Write $j=3k$. For $k>0$, factor $61=(9+4\omega)(5-4\omega)$ in the Eisenstein integers, where $\omega^2+\omega+1=0$. The norm of $x-\omega$ is $G(x)$. Repeated exact division by the factor lying over 61 gives $x-\omega=(u+v\omega)(a+b\omega)^3$, with $u^2-uv+v^2=13$ and $61\mid a^2-ab+b^2$. The coefficient of $\omega$ must be $-1$. Modulo 2 and 3 this forces $v$ to be coprime to six. The norm identity gives $3v^2\le52$, leaving four pairs $(u,v)=(4,1),(-3,1),(3,-1),(-4,-1)$. Each fails the coefficient test modulo 61. Thus $k=0$ and the only natural solution is $(x,j)=(3,0)$. This proves the arithmetic input for every exponent of 61 in the cofactor. [Eisenstein division](../OddPerfect/FiveThirdsEisensteinDescent.lean) · [Local tests](../OddPerfect/FiveThirdsCubeSieve.lean) · [Classification and application](../OddPerfect/FiveThirdsMordell.lean)

**Independent catalogue check.** Set $z=G(x)$, $C=2x+1$. The curve $Y^2=X^3+CX^2+zX$ has $C^2=4z-3$, discriminant $-48z^2$ and $c_4=16(z-3)$. For both families in the table the displayed model is minimal at 2 and 3 because its discriminant valuations are below 12. At 13 or 61, whenever that prime divides $z$, $c_4\equiv-48$ is a unit, giving minimal multiplicative reduction and conductor exponent one. All other primes have good reduction. At 2 and 3 Ogg's formula bounds the conductor exponent by the valuation of the minimal discriminant. This gives the conductor multiples in the table. Cremona lists every curve over $\mathbb Q$ for these conductors and supplies minimal models, so their maximal $c_4$ bounds $z$. [Silverman, Appendix C, Prop. 16.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=461) · [Cremona's description and scope](https://johncremona.github.io/ecdata/)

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
| Restrict exponents | The direct quadratic classification proves the exponent restriction for the entire two-prime case. Forced factors in the geometric sums at 61 exclude lengths divisible by 11, 17, 23, 29, 35, 41 and 47. [Cofactor theorem](../OddPerfect/FiveThirdsMordell.lean) · [Length exclusions](../OddPerfect/FiveThirdsSixtyOneLengths.lean) |
| Test suppliers | Exactly one component supplies 13, and the components of 131 and 21491 supply neither 13 nor 61. A common supplier forces two additional primes, of respective multiplicative orders 13 and either 65 or 793 for the supplier base. All three primes are $14\bmod39$. This rules out overlap whenever at most two residual primes are in that class, even if the cofactor has arbitrarily many other prime divisors. [Valuations and suppliers](../OddPerfect/FiveThirdsSuppliers.lean) · [Common-supplier proof](../OddPerfect/FiveThirdsJointSupply.lean) |

The prime 12689 at length $13\cdot61^3$ meets both exact valuation requirements. Its geometric sum also contains 6397, which is $1\bmod3$ and cannot occur in this residual cofactor. Lean rules out the entire class $p\equiv12689\pmod{6397}$ whenever $13\mid v_p(u)+1$. This illustrates why valuation totals alone cannot finish the argument. [Lean witness and class exclusion](../OddPerfect/FiveThirdsSupplierResidue.lean)

### How many primes can supply 21491?

Assume that exactly two prime divisors of $d$ are $1\bmod 3$ and $61^4\parallel d$. Put $r=21491$ and $d=3^2 13^2 61^4u$. The residual equation is $131r\,\sigma(u)=13\cdot61^3u$. The exponent of $r$ in $u$ exceeds its exponent in $\sigma(u)$ by exactly one. Neither $131$ nor $r$ supplies $r$. The prime $4353510938419$ divides $\sigma(r^{28})$ and is $1\bmod3$, so it cannot divide $u$ or the permitted numerator. This forces at least 29 factors of $r$ from other component divisor sums. Four further forbidden prime divisors show that $v_r(u)$ is 30 or at least 52. [Exact valuation](../OddPerfect/FiveThirdsReturnBudget.lean) · [Length exclusions](../OddPerfect/FiveThirdsReturnLengths.lean)

If $u$ has at most nine distinct primes and all lie below or at $7\cdot10^{12}$, at most seven bases can supply $r$. Let $j$ of them be $1\bmod r$. Lifting the exponent and counting distinct primitive orders bounds their total contribution by $(7-j)(3+\min(2,j))+j\min(2,\max(0,j-1))$, at most 27. The bound on the base contribution checks all 10,744 nonidentity roots of $z^{10745}=1$ modulo $r^4$. A prime above the cutoff is therefore compulsory. Reserving that prime, $131$ and $r$ in the abundancy product also forces some residual prime to be at most 113. [Root calculation](../OddPerfect/FiveThirdsReturnRoots.lean) · [Support bounds](../OddPerfect/FiveThirdsSmallSupport.lean)

At most nine distinct primes also rule out every multiple of 31 as the length $v_r(u)+1$. Such a length forces $311$, $2357$ and $47367629$. After reserving the large prime and the two fixed primes, only three other prime divisors can remain. Exact lower and upper index bounds exclude every ordered choice of those primes, including the full tail of allowed exponents at each base. Hence $v_r(u)\ge52$ and the other component divisor sums must supply at least **51** copies of $r$. [Three-place exclusion and exact demand](../OddPerfect/FiveThirdsLengthThirtyOne.lean)

This also puts a prime above $10^{31}$. Suppose all residual primes lie below or at that cutoff. Write $m\le7$ for the number of bases other than $131,r$, and $j$ for the number of those that are $1\bmod r$. The prime at most 113 contributes at most two copies from the factor $p^{10745}-1$. Each of the other $m-j-1$ bases outside the identity residue contributes at most eight from that factor. Across all the lengths there are at most $j(m-1)$ more copies, since each primitive order requires a separate target and a source cannot target itself. The total is at most $2+8(m-j-1)+j(m-1)\le50$. The equation requires 51. [Proof for all minima](../OddPerfect/FiveThirdsNineLargePrime.lean)

Cohen used these fixed components and this same residual fraction in 1978 to bound the sum of the reciprocals of the prime divisors. Pomerance tabulated the factors $131$ and $21491$ of $\sigma(61^4)/5$. Nielsen later proved a lower bound of ten distinct primes for every odd perfect number. Here the additional information comes from prime-power valuations and the restricted support of $u$. [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Pomerance, Table 2](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf) · [Nielsen (2015)](https://doi.org/10.1090/S0025-5718-2015-02941-X)

### Where the proof stops

For separate suppliers, all three partitions of the required copies of 61 survive testing the **complete divisor sums of the chosen suppliers**. In each row take $53^{12}$ to supply the one copy of 13. The primes in the middle column each have exponent four. Include 131, 21491 and every required residual prime from these chosen sums in the support. The last column bounds the abundancy obtainable on that finite set even with arbitrarily large exponents. The target is $2950753/2815321>1.048$. Thus each configuration needs more primes, and the same three partitions remain possible with additional prime divisors. [Exact factorizations and rational bounds](tools/five_thirds_split_controls.py)

| Copies of 61 | Bases supplying 61 | Upper bound for abundancy on this support |
|---|---|---|
| 3 | 11405129 | 1.028 |
| 2 + 1 | 222659, 1229 | 1.029 |
| 1 + 1 + 1 | 1229, 1667, 2657 | 1.032 |

For a joint supplier $p\equiv1\pmod{61}$ contributing $w$ copies of 61, distinct primitive orders force at least $w+2$ residual primes congruent to 14 modulo 39 and $2w+2$ distinct residual primes overall. In particular, supplying all three this way requires at least five in that class and eight overall. For order five modulo 61 the base itself can contribute a high valuation. The exact weight is $v_{61}(p^5-1)+v_{61}(L)$ for length $L$ divisible by five. Distinct residual primes with weights at least two cannot coexist. Independent length exclusions force $131^{30}$ and $21491^{28}$ to divide the residual cofactor. A remaining target is a restriction on the divisor sums of the extra primes these cases require. [Multiplicity proof](../OddPerfect/FiveThirdsJointMultiplicity.lean) · [Valuation proof](../OddPerfect/FiveThirdsSupplierBudget.lean) · [Forced exponents](../OddPerfect/FiveThirdsForcedLengths.lean)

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

**At the next possible exponent.** At $f_{61}=52$, the complete factorization is $\sigma(61^{52})=107\cdot2333\cdot P$ with $P$ an 88-digit prime. All three factors must divide $m$. For the allowed lengths, none of these three components can supply 5, 13 or 61. The 61-component supplies none either. Consequently the other primes must supply exactly one copy of 5, one of 13 and 51 of 61. There is no bound here on the number or size of those other primes. [Complete factorization and exact outside totals](../OddPerfect/FiveThirdsFiftyTwo.lean) · [Primality certificate](../OddPerfect/FiveThirdsFiftyTwoPrime.lean)

**To reach the full $5/3$ problem**, a contradiction for all $m$ here would establish that every solution has at least three primes $1\bmod3$. At exactly three, Chein–Hagis already forces $3^2\parallel d$ and $13\mid d$. For four or more, reopen the exact balance $v_3(d)-1=\sum_{p\mid d,\;p\equiv1\bmod3} v_3(v_p(d)+1)$. The next structural question is whether a new prime $1\bmod3$ is forced outside any proposed collection of suppliers and their outputs. The fixed catalogue bounds used above depend on the specific output primes 13 and 61. Extending the argument requires control as those primes vary or a descent that applies to every finite collection. [Project branch map](BRANCH_MAP.md)


For a witness with $k$ distinct prime divisors congruent to one modulo three, Lean proves $v_3(d)\le k(k-1)$. More precisely, if $t$ of those primes are also three modulo four, then $2(v_3(d)-1)+t(t-1)\le2k(k-1)$. The proof counts distinct multiplicative orders at each supplier and uses quadratic reciprocity to forbid two-way supply within those $t$ primes. Chein's result remains stronger at $k=3$. [Support bound](../OddPerfect/FiveThirdsThreeAdicSupport.lean) · [Hagis, Proposition 6.6](https://doi.org/10.1090/S0025-5718-1980-0572873-9)

## Companion research questions

**Ochem–Zelinsky Question 10.** Can two primes $x,y$ have $G(x)=p^a r$ and $G(y)=p^b r$ with $a>b>0$? The catalogue calculation covers all 321 unordered pairs of distinct primes $p,r\equiv1\pmod3$ satisfying $48pr<500000$. The curve above has conductor among $3pr\cdot2^i$ for $0\le i\le4$. Across these pairs the 22,074 relevant minimal models give a uniform $c_4$ bound of 8,930,659,254,345,232. A pair-specific replay tests 2,413 discriminants. The eight prime inputs are 11, 23, 29, 47, 53, 83, 521 and 2819. In particular $G(521)=31^2\cdot283$ and $G(2819)=19^4\cdot61$, but neither support has a second prime input. At $y=29$ the 44 relevant curves and the square tests also rule out a larger composite input. The Lean statements take the numerical consequence of the conductor argument and catalogue completeness as an explicit premise. Supports outside the displayed range and hypotheses require a further argument. [Authors’ question](https://arxiv.org/html/2607.19746v1#S5) · [Cremona’s catalogue](https://johncremona.github.io/ecdata/) · [Pinned replay and commands](tools/q10_base29_check.py) · [Catalogue theorem](../OddPerfect/QuestionTenFullCatalogue.lean)

To reproduce the full run, use the `allcurves` directory from the pinned revision and run `python3 research/tools/q10_base29_check.py --full /path/to/ecdata/allcurves`. The checker verifies the full directory against the Git tree, computes the conductor-specific bounds and tests both orders of each pair. [Pinned catalogue revision](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves)

**Euler component $293^5$.** At $v_3(N)=2$ with $53\mid N$, components outside 53 and 86143 must supply at least four copies of 293. The $v_3(N)=6$ case has further restrictions when 17 occurs. [Proof and remaining cases](EULER_293_FACTOR_CHAINS.md#how-many-copies-of-293-must-come-from-other-primes)
