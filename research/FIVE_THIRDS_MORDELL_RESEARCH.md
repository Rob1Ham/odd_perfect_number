# The 5/3 abundancy problem, the Mordell equation and odd perfect numbers

Research review through 28 November 2026.

The existence of an odd perfect number remains unsettled. The fraction $5/3$ gives an exact test. **A positive integer $d$ has divisor sum $5d/3$ if and only if $5d$ is an odd perfect number with exactly one factor of 5.** One example would settle existence. Proving that $5/3$ is unattainable would eliminate the Euler component $5^1$. Other Euler primes and higher admissible exponents would still require an argument. A prime $p$ itself cannot be perfect, since its divisors sum to $p+1<2p$. The prime in this investigation is the distinguished prime *factor* of a hypothetical odd perfect number. [Weiner, Theorem 3](https://doi.org/10.1080/0025570X.2000.11996860) · [Holdener and Holdener, pp. 1–2](https://cs.uwaterloo.ca/journals/JIS/VOL23/Holdener/holdener4.pdf#page=2)

**The Mordell calculation settles one intermediate equation completely.** Its surviving solution has base 3, which cannot occur at the stage where the equation arises. The best first target in the project is a different equation, already visible in G. L. Cohen’s 1978 paper, where the remaining prime powers have to supply exactly one factor of 13 and three of 61. Published factor tables narrow the choice further. When precisely two prime factors of $d$ are $1\bmod 3$, the exponent of 61 is **4 or at least 52**. The proof and a reproducible certificate appear below. [Bennett–Ghadermarzi](https://doi.org/10.1112/S1461157015000182) · [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Brent–Montgomery–te Riele factor tables](https://maths-people.anu.edu.au/~brent/factors.html)

In the case of exactly two such prime factors and exact exponent four at 61, the factor count can be sharpened. Two independent arithmetic implementations give a lower bound of **thirteen distinct prime factors** by excluding the four remaining possibilities for a twelve-prime candidate. The four exclusions still require a Lean proof before the lower bound can serve as a formal case restriction. [Proof and replay](#excluding-the-four-eight-prime-cases)

**Proof status for case selection.** A case restriction can be used in the formal argument when a Lean theorem derives it from that case’s hypotheses. The numerical searches below record evidence and may assume earlier interval estimates. The [recurring-prefix theorem](#the-largest-exponent-in-the-recurring-prefix) gives a direct proof for one ordered support. The [complete interval theorem](#complete-exclusion-of-the-recurring-prefix) excludes all 394 choices for the fourth prime in this ordered support.

## What is equivalent to what

Write $\sigma(n)=\sum_{a\mid n}a$ and $I(n)=\sigma(n)/n$. Write $p^e\parallel n$ for an exact prime power and $v_p(n)=e$ for its exponent. The abundancy index $I$ is multiplicative on coprime inputs and increases strictly when one integer properly divides another. An *abundancy outlaw* is a rational number greater than one that is never equal to $I(n)$. [Stanton–Holdener, §§1–2](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf)

Here is the proof of the equivalence. If $3\sigma(d)=5d$, then $3\mid d$. An even $d$ would be divisible by 6, which has index 2. Thus $d$ and $\sigma(d)$ are odd. Divisors of an odd number pair off, except for the middle divisor when it is a square, so $d$ is a square and $9\mid d$. If $5\mid d$, then $9\cdot25\mid d$, whose index $(13/9)(31/25)$ exceeds $5/3$. Similarly $(13/9)(57/49)>5/3$ excludes 7. Now $\sigma(5d)=6\sigma(d)=10d$. Conversely, if $5\parallel N$ and $N$ is odd perfect, coprimality gives $6\sigma(N/5)=2N$. In particular $d=9a^2$ and $N=45a^2$ for an odd $a$ coprime to $35$. [Weiner](https://doi.org/10.1080/0025570X.2000.11996860) · [Project equivalence](../OddPerfect/FiveThirdsCofactor.lean)

The wider Euler-component test is equally exact. For every prime $q$ and positive $\alpha$ with $q\equiv\alpha\equiv1\bmod4$, an odd square $m^2$ coprime to $q$ yields an odd perfect $q^\alpha m^2$ precisely when
$$
I(m^2)=\frac{2q^\alpha}{\sigma(q^\alpha)}.
$$
At $\alpha=1$ the target is $2q/(q+1)$. Taking $q=5$ gives $10/6=5/3$. A proof excluding *every* target, with these hypotheses, would settle global nonexistence. [Holdener, 2006](https://doi.org/10.2307/27642978) · [Stanton–Holdener, Theorem 1.1](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf)

## Constructing a witness one prime power at a time

Suppose a positive five-thirds witness is $d=st$, where $s$ contains the full prime powers selected so far and $\gcd(s,t)=1$. Reduce $5s/(3\sigma(s))$ to $a/b$. Multiplicativity gives $a/b=\sigma(t)/t$. When $t>1$ this ratio is strictly between one and two. Thus $b>1$, and $b\mid t$ because $a$ and $b$ are coprime. The least prime dividing $b$ is a forced next choice. Moving its actual prime power from $t$ to $s$ decreases $t$ and preserves the balance. The process reaches ratio one exactly when it exhausts a genuine witness. Chen and Luo use the same prime selection by comparing valuations. [Formal step and terminal criterion](../OddPerfect/FiveThirdsWitnessStep.lean) · [Chen and Luo, proof of Lemma 3](https://doi.org/10.1017/S0004972711002462) · [Stanton and Holdener, Property 2.2](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf#page=3)

The search branches over the possible even exponents. For a positive control, the square $2379^2=5{,}659{,}641$ has divisor sum $8{,}999{,}757$ and index $97/61$. The search selects $61^2$, then $3^2$, then $13^2$. Requiring the bases to increase would miss it. The command `python3 research/tools/five_thirds_witness_search.py --index 97/61 --root-limit 9999 --compare` also sums divisors independently for every odd square root up to 9,999. The two methods agreed on all 4,916 attained indices strictly between one and two in that domain. This checks the implementation on known outcomes. Deciding the unrestricted five-thirds question still requires an actual witness or a proof covering all sizes. [Reproducible test](tools/five_thirds_witness_search.py)

The [bounded Lean search](../OddPerfect/FiveThirdsBoundedWitness.lean) returns precisely the positive integers $d≤D$ for which $3σ(d)=5d$, for any supplied natural bound $D$. It carries the divisor sum of the selected prefix and updates it by multiplicativity. Every true step consumes a prime power, so logarithmic recursion depth suffices. A positive answer is equivalent to a genuine odd perfect $5d$ with $d≤D$ and $5∤d$.

## A second constructive target with exact components

The $3^4,11^4$ branch leads to a different target from Cohen’s $3^2,13^2$ branch. **Every positive integer $t$ of abundancy $3267/3221$ would give an odd perfect number $5·3^4·11^4t$.** Conversely every five-thirds witness with these two exact exponents gives such a $t$. The identities $σ(3^4)=121$ and $σ(11^4)=5·3221$ give the fraction. The proof derives the coprimality needed to put the components back. The factor 3221 already occurs in published factor-chain work. [Equivalence and cofactor proof](../OddPerfect/FiveThirdsElevenPrefix.lean) · [Repository factor chain](../OddPerfect/CountChain19.lean) · [Kishore, p. 277](https://doi.org/10.2307/2005799)

The cofactor $t$ is an odd square divisible by 3221. All its prime factors are at least 73. A prime less than 71 already has index too large, and $I(71^2)-3267/3221=26/16237061>0$. The 3221 component supplies neither 3 nor 11. The other components must supply all three copies of 3 and both copies of 11 required in $σ(t)$.

**At least one prime other than 3221 occurs in $t$ to exponent four or higher.** Some component outside 3221 must supply 11, and $p^2+p+1$ has no root modulo 11. This excludes the family where all residual exponents outside 3221 equal two, whatever the size of $t$ or its number of prime factors. A single prime can supply both copies of 11 in a local test. In particular, $σ(269^4)=11^2·43435141$, with 43435141 prime. To exclude the next exponent pattern one must also use the demands on the other components. [Supplier and direct nonperfectness proof](../OddPerfect/FiveThirdsElevenSupplier.lean)

The same exact balance gives $σ(t)≡54$ modulo 81. A prime $p≡1$ modulo 3 at exponent two contributes a factor that is 3 modulo 9. Every prime $p≡2$ modulo 3 at an even exponent contributes a factor that is 1 modulo 3. If all the first kind had exponent two, the product could never be 54 modulo 81. Consequently at least one prime that is 1 modulo 3 has even exponent four or higher. In particular, a prime such as 269 cannot be the only prime with exponent at least four outside 3221. [Proof of the residue and exponent restriction](../OddPerfect/FiveThirdsElevenThreeUnit.lean)

Write $E$ for the exponent of 3221 in $t$. If $3∣E+1$, **at least two distinct primes outside 3221 occur to exponent four or higher**. One supplies 11. The other is either 10378063 or 769. Indeed $r=σ(3221^2)=10378063$ must divide $t$. A contribution of both copies of 11 from $r$ would also force 23, below the prime floor. If $r$ has exponent two, its divisor sum forces 769. The square sum at 769 would in turn force 31, and an even-exponent component at 769 supplies no 11. The proof allows arbitrarily large residual exponents and any number of prime factors. [Proof and direct exclusion of the single-large-exponent family](../OddPerfect/FiveThirdsElevenTwoLarge.lean)

McDaniel used the chain from 3221 through 10378063 to 769 in 1971 under the assumption that every ordinary prime had exponent two or four. The Brent–Cohen–te Riele proof tree also records the complete factorization of the square sum at 10378063. Mathematical priority of the two unrestricted-exponent conclusions above has not been established. [McDaniel, p. 384, Case 2](https://doi.org/10.2307/2004935) · [Brent, Cohen and te Riele, entries 7217–7219](https://maths-people.anu.edu.au/brent/pd/rpb116p.pdf#page=110)

If $11∣E+1$, $σ(3221^{10})$ divides $σ(t)$. It factors as $PQ$, where $P=381510691$ and $Q=315163118203085670683224621$. Both primes must divide $t$. Its prime floor is 73, and the balance forbids 5, 7 and 29 as outputs of any of its components. The square sum at either base contains 7 and the fourth-power sum at either contains 5. The sixth- and eighth-power sums at $Q$ contain 29 and 7 respectively. This proves **$v_P(t)≥6$ and $v_Q(t)≥10$** for every $E$ in this length class. The theorem checks the factorization and the primality of both factors. [Lean theorem](../OddPerfect/FiveThirdsElevenLengthEleven.lean) · [Published factor tree, row 7303](https://maths-people.anu.edu.au/brent/pd/rpb116p.pdf#page=112)

### Which two components can supply the remaining primes?

Suppose every prime of $t$ outside 3221 and a second prime $h$ has exponent two. Write $E=v_{3221}(t)$ and $e=v_h(t)$. For any prime $r≡2$ modulo 3, the square sum $p^2+p+1$ has no root modulo $r$. Thus every copy of $r$ in $σ(t)$ comes from $C=σ(3221^E)σ(h^e)$. The residual balance makes $v_r(C)$ even for every such $r$ except 3221. In particular $σ(h^e)$ must contain exactly two copies of 11 and exactly $E-1$ copies of 3221. [Proof for all residue-two primes](../OddPerfect/FiveThirdsElevenJointSupply.lean)

The two required valuations alone are locally compatible. For the prime $h=3489864759834680150915460285997666148476339$, $σ(h^4)$ contains exactly two factors of 11 and eleven factors of 3221. It also contains exactly one factor of 761. The residue of $h$ modulo $761^2$ is 567874. Every prime in that class has the same defect at exponent four. The 3221 component cannot add a factor of 761 at any even exponent, since its order modulo 761 is even. The parity requirement therefore excludes the whole class of quartic suppliers, for every allowed $E$. [Residue-class exclusion](../OddPerfect/FiveThirdsElevenJointSupply.lean)

If $13∣E+1$, the prime $Q=σ(3221^{12})$ divides $t$. At exponent two its divisor sum forces 538357, whose square sum contains the forbidden prime 19. The even-exponent component at 538357 supplies no 11. At larger exponents $Q$ cannot supply both copies of 11, since doing so would force the forbidden prime 23. Either way there are at least two large exponents outside 3221. Combined with the earlier length exclusions this gives $E≥16$ whenever at most one prime outside 3221 has exponent at least four. [Length-thirteen theorem and exponent floor](../OddPerfect/FiveThirdsElevenLengthThirteen.lean) · [Published factor tree, rows 7314–7316](https://maths-people.anu.edu.au/brent/pd/rpb116p.pdf#page=112)

If $17∣E+1$, **at least four distinct primes outside 3221 have exponent at least four**. The sixteen-power sum at 3221 forces 12547, 22951667 and $B=326287239190608569903995432621749250292597$. The square sums at the three bases contain the forbidden primes 19, 7 and 7. Exponents four, six and eight at $B$ would also force a forbidden prime, so $v_B(t)≥10$. The first two bases have order ten modulo 11, and the third cannot supply 11 without forcing 31. A different prime must supply 11. In particular one large exponent outside 3221 now requires $E≥18$. [Proof and cardinality exclusion](../OddPerfect/FiveThirdsElevenLengthSeventeen.lean) · [Prior factorization, row 7320](https://maths-people.anu.edu.au/brent/pd/rpb116p.pdf#page=112)

Once $E$, $h$ and $v_h(t)$ are fixed in the single-large family, the specified part of the candidate perfect number is $S=5·3^4·11^4·3221^E·h^{v_h(t)}$. A decision for that $S$ checks all coprime products of distinct prime squares that could remain. It applies for any $S>1$ and requires no bound on the size of the perfect number. [Fixed-part construction and known finiteness results](SQUARE_COMPLETIONS.md)

## Characteristics every candidate must satisfy

Here $N$ is the hypothetical perfect number, $\omega(N)$ counts its **distinct** prime factors, and $\Omega(N)$ counts prime factors **with multiplicity**.

| Property | Consequence for the $5/3$ problem |
|---|---|
| Euler’s form is $N=q^\alpha m^2$ with $q\nmid m$ and $q\equiv\alpha\equiv1\bmod4$. Touchard’s congruence gives $N\equiv1\bmod12$ or $9\bmod36$. | Here $q^\alpha=5$. In fact $N=45a^2\equiv45\bmod360$, since $a$ is odd. The smallest prime factor is 3. [Euler form](https://www.lirmm.fr/~ochem/opn/opn.pdf) · [Touchard congruence and proof](https://people.math.harvard.edu/~knill/seminars/perfect/handout.pdf) |
| Ochem–Rao published $N>10^{1500}$, $\Omega(N)\ge101$ and a prime-power component $p^e>10^{62}$. | $d>10^{1500}/5$, $\Omega(d)\ge100$, and the large component belongs to $d$. The authors’ live page reports computations reaching $N>10^{2200}$ and $\Omega(N)\ge121$. These latter figures have a different publication status. [2012 paper](https://www.lirmm.fr/~ochem/opn/opn.pdf) · [Authors’ updates](https://www.lirmm.fr/~ochem/opn/) |
| Nielsen proved $\omega(N)\ge10$. The separate $3\nmid N$ bound is at least 12. | Here $\omega(d)\ge9$. With $s=\omega(N)$ and largest prime $P$, Nielsen gives $10^{12}P^2N<2^{4^s}$. Fixing the total number of primes gives finiteness and an explicit ceiling. Fixing how many are $1\bmod3$ leaves the total unbounded. [Nielsen, 2007](https://arxiv.org/abs/math/0602485) · [Nielsen, 2015](https://mathdept.byu.edu/~pace/BestBound_web.pdf) |
| The three largest prime divisors exceed $10^8$, $10^4$, and $100$, respectively. The published multiplicity inequalities include $\Omega(N)\ge2\omega(N)+51$ and $37\Omega(N)\ge99\omega(N)-187$. | All three large primes divide $d$. For a proposed $d$, substitute $\omega(N)=1+\omega(d)$ and $\Omega(N)=1+\Omega(d)$. [Goto–Ohno](https://www.ams.org/mcom/2008-77-263/S0025-5718-08-02050-4/S0025-5718-08-02050-4.pdf) · [Iannucci](https://doi.org/10.1090/S0025-5718-99-01127-8) · [Ochem–Rao](https://www.lirmm.fr/~ochem/opn/) · [Clayton–Hansen](https://math.colgate.edu/~integers/x79/x79.pdf) |
| For $15\mid N$, Cohen bounds the sum of reciprocals of the distinct prime divisors (the upper bound is about $0.673634$). | Every $5/3$ candidate falls in this case. The exact expression on p. 525 uses $3,5,13,61$ and the same residual fraction that appears below. For tighter estimates conditioned on the smallest prime, see Zelinsky. [Cohen, pp. 523–525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf) · [Zelinsky, 2025](https://math.colgate.edu/~integers/z59/z59.pdf) |
| At least two primes of $d$ are $1\bmod3$, and at least two are $1\bmod5$. One in the latter class is at least 1381. | The two residue classes can overlap. Pomerance’s §1.12 applies with 5 special. The valuation argument below identifies the unique component supplying 5. [Pomerance, §1 and Table 2](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf) · [Voight, §3](https://jvoight.github.io/articles/opn-mass-rev-060211.pdf) |
| Two different primes of $d$ have exponents at least 4, with one at least 6. | Fletcher–Nielsen–Ochem prove that if each ordinary exponent $e$ has $3\mid e+1$ or $5\mid e+1$, the smallest prime exceeds $10^8$. Here it is 3. Some even $e$ therefore has $\gcd(e+1,15)=1$, so $e\ge6$. A different component has $5\mid e+1$ and $e\ge4$ because it supplies 5. [Fletcher–Nielsen–Ochem, main theorem, p. 2](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf#page=2) |

The supplier argument explains how these restrictions actually force primes. Say $p^e\parallel d$ *supplies* $r$ if $r\mid\sigma(p^e)$. For $r=3,5$, the multiplicative group modulo $r$ has power-of-two order, while $e+1$ is odd. Thus a supplier has $p\equiv1\bmod r$, and lifting the exponent gives $v_r(\sigma(p^e))=v_r(e+1)$. The balance says
$$
v_5(\sigma(d))=1,\qquad
v_3(d)-1=\sum_{\substack{p\mid d\\p\equiv1\ (3)}}v_3\bigl(v_p(d)+1\bigr).
$$
Consequently there is exactly one 5-supplier, with $5\parallel e+1$. For either $r$, a supplier forces a second prime of order $r$ from $(p^r-1)/(p-1)$. It is distinct from the supplier and also $1\bmod r$. These order and valuation constraints apply to actual prime powers of the candidate. [Pomerance, §§1.6–1.12](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf) · [Amdeberhan et al., valuation formulas](https://arxiv.org/abs/2007.03088)

## How two residue primes lead to a Mordell equation

Let $k$ count the distinct prime factors of $d$ congruent to 1 modulo 3. It can be much smaller than $\omega(d)$. Chein’s theorem, recorded by Hagis as Proposition 6.6, says that $27\mid\sigma(N/q^\alpha)$ forces at least four primes $1\bmod3$ in $N$. Here $N/q^\alpha=d$. If $k\le3$, then $v_3(d)$ cannot be 4 or more. It is positive and even, so $3^2\parallel d$ and $\sigma(3^2)=13$ forces $13\mid d$. [Hagis, p. 1029](https://doi.org/10.1090/S0025-5718-1980-0572873-9)

At **exactly $k=2$**, there is just one supplier of 3. Write $G(x)=x^2+x+1$. If its base $x$ differed from 13, the prime factors of $G(x)$ other than 3 would all have order three for $x$. Only 13 would be available, so $G(x)=3\cdot13^j$. Its only nonnegative bases are 1 and 22, neither prime. Hence 13 supplies 3 and $G(13)=3\cdot61$ identifies the other residue prime. If $v_{13}(d)+1$ were a larger multiple of three than 3, a primitive divisor of that length would introduce another prime $1\bmod3$, since the order of 13 modulo 61 is exactly 3. Thus $13^2\parallel d$. The project gives an elementary Pell-equation proof of the fixed $3\cdot13^j$ calculation. [Project two-prime proof](../OddPerfect/FiveThirdsTwoPrimes.lean) · [Zsigmondy’s primitive-divisor theorem](https://doi.org/10.1007/BF01692444)

Remove the two exact components. The result is the equivalence
$$
d=3^2\,13^2 v,\qquad I(v)=65/61,\qquad
61\text{ is the only prime divisor of }v\text{ congruent to }1\bmod3.
$$
Indeed $I(3^2)I(13^2)(65/61)=5/3$. Any positive $v$ of index $65/61$ is an odd square divisible by 61 and coprime to $3\cdot5\cdot13$, so reinserting the factors works in reverse. Without the residue restriction, $I(v)=65/61$ still corresponds exactly to the fixed $5^1,3^2,13^2$ components. Cohen studied those components without a restriction on the number of remaining primes. [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Project equivalences](../OddPerfect/FiveThirdsReduction.lean)

Suppose $p\mid v$, $p\ne61$, and $3\mid v_p(v)+1$. Then $p\equiv2\bmod3$ and every prime factor of $G(p)$ is $1\bmod3$. The equality $61\sigma(v)=65v$ permits only 13 or 61 as such outputs, with **at most one** factor of 13. Thus $G(p)=61^j$ or $G(p)=13\cdot61^j$. In the first family, even positive $j$ gives a square strictly between $p^2$ and $(p+1)^2$. Odd $j$ makes $(2p+1)^2\equiv-7\bmod31$, a nonsquare. The second family reduces to a curve in three steps.

1. Complete the square to get $(2p+1)^2=52\cdot61^j-3$. Testing squares modulo 7 gives $j\bmod6\in\{0,2,3\}$ and modulo 97 gives $\{0,1,3,4\}$. Thus $j=3h$.
2. Put $X=52\cdot61^h$ and $Y=52(2p+1)$. Then $Y^2=X^3-8112$.
3. Bennett and Ghadermarzi computed the complete integral points for nonzero $|b|\le10^7$ in $Y^2=X^3+b$. Their negative-$b$ table, page 15, lists exactly $(52,364)$ and $(52,-364)$ at $b=-8112$. Therefore $h=j=0$ and the only nonnegative base is $p=3$. This is incompatible with $p\mid v$. [Published method](https://doi.org/10.1112/S1461157015000182) · [Authors’ complete data index](https://personal.math.ubc.ca/~bennett/BeGa-data.html) · [Table row, p. 15](https://personal.math.ubc.ca/~bennett/0-10%5E6.pdf#page=15)

It follows that **every exponent in $v$ is 0 or 4 modulo 6 and at least four**. At 61, the stronger $E=v_{61}(v)\equiv4\bmod6$ follows directly by reducing the cofactor equation modulo 3. For $E=4$ even the restriction on the other exponents has a short table-free proof. A forbidden $G(p)$ would divide $13\cdot61^3$, whose eight divisors can all be tested for the form $p^2+p+1$. For arbitrary $E$, the Lean theorem `cofactor_exponents_mod_six` now gives the same exponent restriction using a direct classification of $p^2+p+1=13·61^j$ by Eisenstein division and congruences. The module also retains the earlier proof conditional on the published curve row, called `Mordell8112`. [Mordell module](../OddPerfect/FiveThirdsMordell.lean) · [Exact-four proof](../OddPerfect/FiveThirdsLengths.lean) · [Exponent at 61](../OddPerfect/FiveThirdsSixtyOneLengths.lean)

## Which exponents of 61 remain

The two-prime case permits a sharper split than the initial tests at lengths 11 and 17. **If $E=v_{61}(v)$, then $E=4$ or $E\ge52$.** Here is an arithmetic proof using entries of the 2000 Brent–Montgomery–te Riele factor tables. The earlier project note explicitly left $E=22$ after its two tests. [Working note](FIVE_THIRDS_ABUNDANCY.md) · [Original factor tables](https://maths-people.anu.edu.au/~brent/pub/pub200.html) · [Machine-readable edition](https://maths-people.anu.edu.au/~brent/ftp/rpb200t.txt.gz)

Whenever $L\mid E+1$, the geometric sum $(61^L-1)/60$ divides $\sigma(61^E)$, hence divides $\sigma(v)$. A prime $r$ in the second row below would therefore divide $65v$. Each displayed $r$ is $1\bmod3$ and lies outside $\{5,13,61\}$. It would be a prohibited prime of $v$. This excludes **every multiple** of each listed length. The columns exhaust the possibilities for $4<E<52$ because $E\equiv4\bmod6$.

| $L$ | 11 | 17 | 23 | 29 | 35 | 41 | 47 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Forbidden prime $r$ | 199 | 103 | $Q$ | 12703 | 78541 | 5413 | 283 |

At length 23 the exact quotient is
$$
\frac{61^{23}-1}{60}=47Q,\qquad Q=40957844886377442763169709027626155549.
$$
The historical table uses a probabilistic primality convention for large entries. The following self-contained Python certificate supplies a deterministic check for every prime used in this exclusion. In each Pocklington step a completely factored divisor $F$ of $n-1$ exceeds $\sqrt n$. The modular tests force every prime divisor of $n$ to exceed $\sqrt n$. [Factor-table conventions, p. 4](https://maths-people.anu.edu.au/~brent/pd/rpb200.pdf#page=4) · [Pocklington’s criterion, Fact 4.40](https://cacr.uwaterloo.ca/hac/about/chap4.pdf)

```python
from math import gcd, isqrt, prod

def trial_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))

def pocklington_base_two(n, prime_factors):
    # The caller has established primality of these distinct factors.
    F = prod(prime_factors)
    assert (n - 1) % F == 0 and F * F > n
    assert pow(2, n - 1, n) == 1
    for q in prime_factors:
        assert gcd(pow(2, (n - 1) // q, n) - 1, n) == 1

s = 577934605760319281
Q = 40957844886377442763169709027626155549
assert all(trial_prime(q) for q in (29, 997, 6153559))
pocklington_base_two(s, (997, 6153559))
pocklington_base_two(Q, (29, s))
assert (61**23 - 1) // 60 == 47 * Q

for L, r in [(11, 199), (17, 103), (23, Q), (29, 12703),
             (35, 78541), (41, 5413), (47, 283)]:
    assert (r == Q or trial_prime(r)) and r % 3 == 1
    assert r not in (5, 13, 61) and ((61**L - 1) // 60) % r == 0
```

The same test can be applied to every odd prime length $\ell\le71$. For all 19 rows, we reconstructed every cofactor in $61^\ell-1$ by exact division, checked the product and proved primality of each factor using FLINT. **Only $5,43,53,67$ lack a forbidden prime in their individual block** $(61^\ell-1)/60$. This gives a way to organize longer lengths too. Since $E+1\equiv5\bmod6$, it has a prime divisor $5\bmod6$. If neither 5 nor 53 divides $E+1$, one such prime divisor is at least 83. These deductions from the factor tables are independent of the Mordell row. [Base-61 tables](https://maths-people.anu.edu.au/~brent/ftp/rpb200t.txt.gz) · [FLINT primality test](https://flintlib.org/doc/fmpz/fmpz_is_prime.html)

At $E=52$, the length-53 block is $107\cdot2333\cdot P$ with $P$ an 88-digit prime. All three factors are $2\bmod3$, so this particular test permits the length. The forced factor 107 rules out every prime $r\le23$ in $v$, since $I(61)I(107)I(23)-65/61=739/150121>0$. Whether the other components can satisfy the balance remains undecided. The exponent exclusions here are consequences of published factorizations. No priority claim is made.

## What a solution at exponent four would require

Put $v=61^4t$. Since $\sigma(61^4)=5\cdot131\cdot21491$, the two-prime, exact-four case has a solution **if and only if** a positive $t$ with all prime factors $2\bmod3$ satisfies
$$
131\cdot21491\,\sigma(t)=13\cdot61^3\,t,\qquad
I(t)=\frac{2950753}{2815321}\approx1.04810535.
$$
Any such $t$ gives $N=5\cdot3^2\cdot13^2\cdot61^4t$. The cofactor $t$ is an odd square coprime to $3\cdot5\cdot13\cdot61$. The general ten-prime theorem immediately gives six distinct prime factors in $t$. The two calculations below raise this to **nine**, including 131, 21491 and at least seven others. Every further prime is at least 29, since even the three first-power indices for $23,131,21491$ have product greater than the displayed ratio. [Cohen’s fraction, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Project equivalence](../OddPerfect/FiveThirdsReduction.lean) · [Factor-count proof](#excluding-the-four-eight-prime-cases)

| Constraint on $t$ | What the next proof must handle |
|---|---|
| $v_{13}(\sigma(t))=1$ and $v_{61}(\sigma(t))=3$. Neither 131 nor 21491 can supply either target. | Exactly one external prime power supplies 13. The three copies of 61 can be split as $3$, $2+1$, or $1+1+1$. The 13-supplier may also participate in any of those partitions. [Supplier calculations](../OddPerfect/FiveThirdsSuppliers.lean) |
| A 13-supplier $p$ satisfies $p\equiv14\bmod39$ and $13\parallel v_p(t)+1$. A 61-supplier has order 1 or 5 modulo 61. | A common supplier forces two **distinct additional** primes of $t$ congruent to $14\bmod39$, of orders 13 and either 65 or 793 at that base. This rules out common supply when at most two primes lie in this class. Separate supply remains possible. [Joint-supplier theorem](../OddPerfect/FiveThirdsJointSupply.lean) |
| Every residual exponent is 0 or 4 modulo 6. The exponent of 131 is at least 36, and that of 21491 at least 30. | Smaller admissible exponents force forbidden primes from their divisor sums. These floors apply for every residual prime count in the exact-four case. [Short-length checks](tools/five_thirds_fourth_support.py) · [Further exclusions at 131 and 21491](#nine-residual-primes) |

Two tests expose what a successful argument must add. The prime $p=12689$, with length $13\cdot61^3$, supplies exactly the permitted valuations at **both** 13 and 61. Its divisor sum also contains $6397\equiv1\bmod3$, so it cannot occur. Conversely $\Phi_{13}(53)=13\cdot3297113\cdot11681692691969$ has both additional factors $2\bmod3$. Tracking only the requested valuations can miss a contradiction, and examining one cyclotomic factor can also leave a genuine arithmetic possibility. [Reproducible examples](tools/five_thirds_check.py)

One additional test follows from parity. Draw a bipartite graph with a left vertex for each actual $p^e\parallel t$, a right vertex for each prime $r\mid t$, and an edge when $v_r(\sigma(p^e))$ is odd. Each left degree is even because $\sigma(p^e)\equiv1\bmod3$, and its only possible factors outside $t$ are 13 and 61, both $1\bmod3$. The cofactor equation makes every right degree even except those at 131 and 21491. Thus **131 and 21491 must be connected** in this graph. An arithmetic proof that a cut separates them for every completion would eliminate that family. Missing edges in a partly factored graph give no such proof. A single component can already join the two endpoints. Exact factorization gives
$$
\sigma(185952203^4)=131\cdot21491\cdot138071\cdot3075919204968292243031.
$$
The base and all four factors are primes $2\bmod3$. The other two outgoing factors must still receive the right total multiplicities elsewhere. This local example and the parity condition are direct arithmetic checks.

## Excluding up to seven residual primes

In the two-prime, exact-$61^4$ case, **$t$ has at least eight distinct prime divisors, so $N$ has at least twelve**. If $t$ has exactly eight, its least prime factor is **29, 41, 47 or 53** and its largest exceeds **$7\cdot10^{12}$**. These are computer-assisted deductions for this branch. The verification below uses integer arithmetic and rational intervals. A standalone checker replays the calculations in ordinary Python. [Arithmetic certificate](tools/five_thirds_fourth_support.py) · [Nielsen, Lemmas 19–20, for the partial-abundancy method](https://arxiv.org/pdf/math/0602485#page=11)

**1. How many factors of 21491 must come back?** Put $r=21491$ and write $e_p=v_p(t)$. At $r$ the residual equation gives $v_r(\sigma(t))=e_r-1$. In fact $e_r\ge28$. Every even exponent has odd length $L=e_p+1$, and the quadratic-output argument above excludes $3\mid L$. For $\ell=5,7,11,13,17,19,23$, the sum $(r^\ell-1)/(r-1)$ is divisible, respectively, by $5,1009,23,8581,380461,196879,3313$. None can divide $\sigma(t)$. The primes 5 and 23 cannot occur in $t$ by abundancy, and all the others are $1\bmod3$ outside $\{13,61\}$. This rules out every $2\le L\le28$ at $r$. Thus **at least 27 copies of $r$ must be supplied**. At 131, the analogous forbidden factors 5 and 127 at lengths 5 and 7 already give $e_{131}\ge10$, sufficient for the calculation. [Exact component calculations](tools/five_thirds_fourth_support.py)

**2. Why a large prime is necessary.** Let $P$ be the largest prime dividing $t$, $C=7\cdot10^{12}$, and suppose $P\le C$. For a component supplying $r$, the order of its base $p$ modulo $r$ divides both its odd length and $h=(r-1)/2=10745$. Lifting the exponent gives the upper bound
$$
v_r(\sigma(p^{L-1}))\le v_r(p^h-1)+v_r(L).
$$
The first term is at most three. To check this, lift every nonzero quadratic residue $a\bmod r$ to $a^{r^3}\bmod r^4$. Each lift reduces to $a$ and satisfies $x^h=1\bmod r^4$. These exhaust the roots because the derivative $h x^{h-1}$ is a unit at every root modulo $r$. The least positive representative other than 1 is $7{,}499{,}971{,}630{,}159>C$. The second term is at most two. If $r^3\mid L$, a primitive prime divisor of $p^{r^3}-1$ would have order $r^3$ and would divide $\sigma(t)$. Such a prime exceeds $r^3>C$, yet every possible output prime is at most $P$, since $P\ge21491>61$. The primitive-divisor exceptions do not apply to these odd prime-power orders. [Zsigmondy’s theorem](https://doi.org/10.1007/BF01692444) · [Valuation formulas](https://arxiv.org/abs/2007.03088)

If $t$ has at most eight prime factors, at most six can supply $r$. The base $r$ cannot supply itself, and $131^h\equiv-1\bmod r$ rules out 131. If no supplier has $r^2\mid L$, those six contribute at most $6(3+1)=24$. If one has $r^2\mid L$, primitive divisors of orders $r$ and $r^2$ give two distinct primes of $t$ congruent to 1 modulo $r$. Each such base contributes only $v_r(L)\le2$ by lifting the exponent, including zero. Both are different from 131 and $r$. The total is at most $2\cdot2+4\cdot5=24$. Either way the required 27 is impossible. Thus **$P>C$ whenever $\omega(t)\le8$**.

**3. Exhaust the smaller primes when $P>C$.** Reserve 131, $r$ and $P$. With at most seven primes in $t$ there are zero to four other bases, all prime, at least 29 and $5\bmod6$. The contribution of $P$ lies strictly between 1 and $C/(C-1)$. Write $T=2950753/2815321$ and let $a,b$ be lower and upper bounds on the partial index, already accounting for the reserved slots. If the smallest remaining base is $p$ and there are $j$ slots left, a solution requires
$$
a(1+1/p)<T<b\bigl(p/(p-1)\bigr)^j.
$$
These inequalities give a finite increasing list at every visited prefix. The program verifies $b<T$ before computing a cutoff. At one remaining slot the upper endpoint is explicitly $p<T/(T-b)$. For each chosen base, the program tries exact allowed exponents $4,6,10,12,\ldots$ until $p^{e+1}\ge10^{19}$, then includes **every larger allowed exponent** in the interval $[I(p^e),p/(p-1))$. The threshold controls interval width. It places no upper bound on an exponent. Exact components that would supply a factor of 5 are removed. Also, $\sigma(83^4)=48037081$ is a forbidden prime $1\bmod3$. [Runnable interval enumeration](tools/five_thirds_fourth_support.py)

No choices survive with zero, one, two or three free bases. With four, the only surviving list is **$29,251,5231,5792789$**. Among these and the two fixed bases, only 131 is $1\bmod13$, and only 131 satisfies $p^5\equiv1\bmod61$. It can supply neither target. Supplying 13 would force the forbidden prime 79 from $\Phi_{13}(131)$. Supplying 61 would require length divisible by five and hence an extra factor of 5. Therefore the reserved prime $P$ must supply both 13 and 61. The joint-supplier theorem requires **two distinct other primes $1\bmod13$**. Only 131 is available. This eliminates the last list and proves $\omega(t)\ge8$. An independent interval implementation, using a different exponent subdivision, reached the same exclusion. [Joint-supplier theorem](../OddPerfect/FiveThirdsJointSupply.lean)

**4. Locate the next case.** With exactly eight primes, reserve the same three bases and allow five more. If the least prime were at least 59, the intervals would again be exhausted. Before using the $83^4$ restriction the sole surviving list is $59,83,101,9221,8227649$, with $83^4$ exact in every surviving exponent interval. Its forbidden output eliminates the list. This leaves the four least primes examined below. [Eight-prime reduction](tools/five_thirds_fourth_support.py)

## Excluding the four eight-prime cases

Suppose $I(d)=5/3$, exactly two distinct prime divisors of $d$ are $1\bmod3$, and $61^4\parallel d$. For $t=d/(3^2 13^2 61^4)$ and $N=5d$, **$\omega(t)\ge9$ and $\omega(N)\ge13$**. The four additional factors of $N$ outside $t$ are exactly $3,5,13,61$. Here is the computer-assisted proof.

**Bound the smaller primes.** Assume $\omega(t)=8$. Besides 131 and $r=21491$, write the six primes as $a<b<c<u<x<P$. The preceding calculation gives $a\in\{29,41,47,53\}$ and $P>C=7\cdot10^{12}$. Reserve $P$, whose index is strictly between 1 and $C/(C-1)$. If the current partial index has bounds $A,B$ including the reserved factor and $s$ further slots remain, the least available base $p$ must satisfy $A(1+1/p)<T<B(p/(p-1))^s$, with $T=2950753/2815321$. Lower component bounds come from $I(131^{10})$, $I(r^{28})$ and exponent four at the other primes. Upper bounds use $p/(p-1)$. Applying the inequalities successively gives these integer upper bounds. [Arithmetic checker](tools/five_thirds_eight_support.py)

| Least prime $a$ | $b$ at most | $c$ at most | $u$ at most |
|---:|---:|---:|---:|
| 29 | 956 | 15,677 | 11,585,586 |
| 41 | 274 | 7,548 | 879,656 |
| 47 | 225 | 4,451 | 1,492,250 |
| 53 | 198 | 958 | 55,794 |

**Force $P>10^{31}$.** The cofactor equation requires $v_r(\sigma(t))=v_r(t)-1\ge27$. The base $r$ cannot supply itself. All four choices of $a$, and 131, are quadratic nonresidues modulo $r$. Since the lengths $L=e+1$ are odd, these bases cannot supply $r$ either. This leaves five possible sources $b,c,u,x,P$. Write $h=(r-1)/2=10745$. A source of nontrivial odd order modulo $r$ contributes at most $v_r(p^h-1)+v_r(L)$. A source $p\equiv1\bmod r$ contributes exactly $v_r(L)$.

For $m=3,9$, enumerate the roots of $z^h=1\bmod r^m$ by raising each of the $h$ nonzero quadratic residues modulo $r$ to the power $r^{m-1}$ modulo $r^m$. These roots are distinct modulo $r$ and exhaust the lifts since the derivative is a unit. Their least positive representatives other than 1 are respectively $30{,}222{,}405$ and $25{,}425{,}773{,}744{,}579{,}384{,}113{,}367{,}351{,}296{,}764{,}209$. If $P\le10^{31}$, the base terms for $b,c,u,x,P$ are therefore bounded by $2,2,2,8,8$ for bases of nontrivial odd order.

Let $j$ count bases that are $1\bmod r$. Only $u,x,P$ can qualify, since $b,c<r$. For each $r^i\mid L$ with $i\ge1$, a primitive prime divisor of $p^{r^i}-1$ has order $r^i$, divides $\sigma(t)$, and is $1\bmod r$. It lies in $t$ since it exceeds 61. Different orders give distinct targets, and none is $p$. Thus $v_r(L)\le j$, with $v_r(L)\le j-1$ for a base in this residue class. Across five possible sources the length terms total at most $4j$. Starting with $2+2+2+8+8=22$, making $u$ a residue-one base adds at most $4-2=2$ to this bound, and making $x$ or $P$ such a base adds $4-8=-4$. The maximum supply is 24. The demand of 27 proves $P>10^{31}$. [Zsigmondy’s theorem](https://doi.org/10.1007/BF01692444) · [Root and valuation checks](tools/five_thirds_eight_support.py)

**Exhaust the four least-prime choices.** Reserve $P$ again with upper index $10^{31}/(10^{31}-1)$. At 131 the exponent is at least 16 because $\sigma(131^{10})$ is divisible by 23, $\sigma(131^{12})$ by 79, and both are forbidden. Use exponent 28 as a valid lower bound at $r$. Enumerate $b,c,u$ by the partial-index inequalities above. With $x$ still to choose, $A<T$ and $B<T$ imply the finite range
$$
\frac{A}{T-A}<x<\frac{T}{T-B}.
$$
When the upper bound is unavailable or the range is wide, refine a component interval. For an allowed tail starting at exponent $e$, split off $I(p^e)$ and keep the entire tail beginning at the next admissible exponent. A tested divisor $q$ of $\sigma(p^e)$ discards that point if $q<a$ or $q\equiv1\bmod3$, with 13 and 61 excepted. In that case $q$ is excluded both from $t$ and from the two additional outputs permitted by its equation.

The Python replay bounds every product by rounding outwards in units of $10^{-50}$ and compares against the exact rational $T$ by integer multiplication. The finite prime sieve covers $b,c,u$ by the preceding table. At the last slot it also checks integers $5\bmod6$ beyond the sieve, even composites, so it can exclude the entire range without a primality oracle. There is no maximum on $x$, $P$ or the exponents imposed by the program. An unresolved interval raises an error. Each row below completed with zero surviving intervals. An independent implementation using exact FLINT rational numbers, different divisibility filters and a different terminal interval width also returned zero in all four cases.

| $a$ | Visits to the last prime slot in the Python replay | Exponent subdivisions | Survivors |
|---:|---:|---:|---:|
| 29 | 1,881,630 | 25,447 | 0 |
| 41 | 163,309 | 349 | 0 |
| 47 | 97,816 | 459 | 0 |
| 53 | 8,165 | 318 | 0 |

To reproduce the bound, run both commands from the repository root with standard Python 3.10 or later. The first establishes the four possible minima. The second eliminates all four and checks the cutoff below. The factor-count proof is at the written and computational verification stage. Lean formalization remains outstanding. [Reduction checker](tools/five_thirds_fourth_support.py) · [Four-case checker](tools/five_thirds_eight_support.py)

~~~sh
python3 -B research/tools/five_thirds_fourth_support.py
python3 -B research/tools/five_thirds_eight_support.py
~~~

**The first remaining case already has a size bound.** Suppose $\omega(t)=9$. The prime $4{,}353{,}510{,}938{,}419\equiv1\bmod3$ divides $\sigma(r^{28})$ and forces a forbidden output whenever $29\mid v_r(t)+1$. Together with the earlier short-length exclusions this gives $v_r(t)\ge30$, so $\sigma(t)$ needs at least 29 factors of $r$. Assume $P\le7\cdot10^{12}$. The root calculation modulo $r^4$ above caps each nontrivial base term at 3, and $r^3>P$ caps each length term at 2 by the primitive-divisor argument. There are seven possible suppliers after removing $131,r$. If $j$ of them are $1\bmod r$, the same order count gives total supply at most
$$
(7-j)(3+\min(2,j))+j\min(2,\max(0,j-1)).
$$
The maximum over $0\le j\le7$ is 27. Thus **with exactly nine residual primes, $P>7\cdot10^{12}$**. The **least residual prime is at most 113**. Indeed, set aside $131,r,P$. If all six remaining primes exceeded 113, the six smallest eligible bases would be $137,149,167,173,179,191$. Even the product of their limiting indices, times those of $131,r$ and the upper bound $C/(C-1)$ for $P$, is below $T$. The possible minima therefore reduce to $29,41,47,53,59,71,83,89,101,107,113$. Existence in this case remains undecided. [Primality, divisibility, factor-count and index checks](tools/five_thirds_eight_support.py)

**What was already public.** Cohen published the fixed components and this residual fraction in 1978. His conclusion on p. 525 bounds a reciprocal-prime sum. Nielsen’s published twelve-distinct-prime bound assumes $3\nmid N$, while here $3^2\parallel N$. His interval method for missing primes is directly relevant, and his later unconditional bound is ten. A search through 28 November 2026 for the exact fraction, the forced primes, alternate formulations, conditional factor counts and papers citing Cohen or Pomerance located neither the twelve-prime statement under these hypotheses nor a published theorem implying the thirteen-prime bound above. The review took place before this report and its arithmetic checkers were published on the project’s five-thirds research branch. Mathematical priority remains undetermined. [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Nielsen, 2007](https://arxiv.org/abs/math/0602485) · [Nielsen, 2015](https://mathdept.byu.edu/~pace/BestBound_web.pdf) · [Pomerance, Table 2](https://math.dartmouth.edu/~carlp/PDF/paper1.pdf) · [Public project](https://github.com/Rob1Ham/odd_perfect_number)

## Nine residual primes

Assume the exact-four case above and $\omega(t)=9$. Write $r=21491$, let $P$ and $Q$ be the largest and second-largest residual primes, and put $L_p=v_p(t)+1$. There is a large gap between the last two primes:
$$
Q<2\cdot10^{31},\qquad P>10^{151}.
$$
The least prime of $t$ is **29, 41 or 47**. The single prime power at $P$ must supply **at least four factors of 131 and at least 35 factors of $r$**. The third-largest prime is **below 25 billion** at minimum 29, **below 2.5 billion** at minimum 41, and **below 5 billion** at minimum 47. Both $L_{131}$ and $L_r$ have **at most two prime factors counted with multiplicity**. Every prime factor of $L_r$ is at least 53. The following deductions use the exact cofactor equation $131r\,\sigma(t)=13\cdot61^3t$. The proof first derives $P>10^{56}$ for the interval search, then sharpens the size estimate using both required prime factors. For the three remaining minima the nine-prime case is undecided. All nine-prime conclusions in this section are written or computer-assisted. [Nine-prime checker](tools/five_thirds_nine_support.py) · [The 50-billion bound](#the-50-billion-bound)

**Why 31 cannot divide $L_r$.** The primes $311,2357,47367629$ all divide $(r^{31}-1)/(r-1)$. They would join $131,r$ as fixed divisors of $t$. The preceding seven-trillion bound puts $P$ outside these five primes. Only three free primes remain. Start their partial index at the product of the five lower indices, using exponents $16,30,4,4,4$, and bound it above by their five limiting indices times $C/(C-1)$ for $C=7\cdot10^{12}$. The ordered-prime inequalities from the preceding section give finite ranges. Subdividing the exponents with the earlier component intervals exhausts all three slots, with zero survivors. An independent exact-fraction replay also excluded this case. This rules out every multiple of 31 as a length at $r$.

All prime length divisors below 31 were already excluded at $r$. For the next four, the following primes divide $(r^\ell-1)/(r-1)$ and are forbidden outputs.

| $\ell$ | 37 | 41 | 43 | 47 |
|---|---:|---:|---:|---:|
| Forbidden prime | 7,802,191 | 5,659 | 111,011,389,274,226,241 | 2,539 |

Thus $L_r\ge53$ and $\sigma(t)$ must contain at least $v_r(t)-1=L_r-2\ge51$ copies of $r$. The checker verifies primality by trial division or, in the third column, a Pocklington certificate. At 131, lengths divisible by $17,19,23,29$ yield the forbidden primes $291092780479,571,139,3307$, respectively. Together with the earlier short-length tests this gives $v_{131}(t)\ge30$. The entire length-31 geometric sum at 131 is also a prime $1\bmod3$, as the reproducible Pocklington certificate shows. Thus $v_{131}(t)\ge36$ for every residual prime count in the exact-four case. [Divisibility and primality checks](tools/five_thirds_nine_support.py)

**Why the largest prime exceeds $10^{56}$.** Order the seven primes other than $131,r$ as $a<b<c<u<x<y<P$. Starting from the eleven possible values of $a$ and reserving $P>C$, the same partial-index inequalities give $b\le1195$, $c\le20903<r$ and $u\le17378379$. Put $h=(r-1)/2$. The smallest nonidentity positive roots of $z^h=1$ modulo $r^2,r^3,r^{14}$ are respectively $134819$, $30222405$, and $907080771359135238202855363689722604958139403401917000020$. The checker enumerates all $h$ distinct lifts at each modulus.

If $P\le10^{56}$ the nontrivial base contributions to $v_r(\sigma(t))$ are bounded in order by $1,1,1,2,13,13,13$. As above, if $j$ of the seven bases are $1\bmod r$, the length contributions total at most $6j$: each power $r^i$ in a length requires a distinct target of order $r^i$, and a residue-one source cannot target itself. Only $u,x,y,P$ can be residue-one. Starting with the sum $44$, making $u$ residue-one adds at most $6-2=4$ to the capacity, while making any of $x,y,P$ residue-one decreases it. Thus the maximum supply is 48 against a demand of 51. This proves the bound on $P$. [Root, prime-range and valuation checks](tools/five_thirds_nine_support.py)

**Why the second-largest prime is smaller.** Write $H(z)=z/(z-1)$ and $D=10^{31}$. If $P>Q\ge2D$, their actual combined index lies strictly between 1 and $H(2D)^2<H(D)$. The earlier eight-prime interval computations allow a reserved factor anywhere between 1 and $H(D)$ for minima $29,41,47,53$, and up to the larger $H(C)$ when the minimum is at least 59. There are exactly five free bases besides $131,r$ and the combined factor, just as in those computations. Their forbidden-output checks on the smaller components apply unchanged. Both interval computations excluded the whole range. Hence $Q<2D$. This also bounds each prime divisor of $L_{131}$ and $L_r$ below $10^{31}$ by the two-target argument below. [Minima at least 59](tools/five_thirds_fourth_support.py) · [Four smaller minima](tools/five_thirds_eight_support.py)

**Why the two fixed lengths are primes or semiprimes.** For $p=131$ or $r$, $\sigma(p^{L_p-1})$ has no factor $13$ or $61$, and neither fixed prime can supply the other. In particular $131$ has even order modulo $r$, and $r$ has order $65$ modulo 131 while $5\nmid L_r$. Thus each fixed component can send factors only to the seven other primes. Every prime $\ell\mid L_p$ is coprime to $p-1$. At $p=131$ its only candidate odd exceptions are 5 and 13, both previously excluded. At $p=r$ they are $5,7,307$, and $307\equiv1\bmod3$ would itself be a forbidden output.

For each prime power $\ell^i\mid L_p$, consider $\Phi_{\ell^i}(p)=(X^\ell-1)/(X-1)$ with $X=p^{\ell^{i-1}}$. Ljunggren’s square-repunit theorem excludes a square at these bases. The value is $1\bmod3$, while all its prime factors are $2\bmod3$. At least **two distinct primes** must therefore occur to odd multiplicity. Both have exact order $\ell^i$ at the base $p$, since $\ell\nmid p-1$ and the only possible nonprimitive divisor of this block is $\ell$ itself. In particular at least one of them is at most $Q$ and at least $2\ell^i+1$. Each remaining divisor $d>1$ of $L_p$ also requires a target of order $d$ by Zsigmondy’s theorem. Different orders require different primes. If $\tau$ counts divisors and $\Omega$ counts prime factors with multiplicity, this proves $\tau(L_p)-1+\Omega(L_p)\le7$. Directly inspecting the exponent partitions leaves just $\ell,\ell^2,\ell^3,\ell m$ for distinct primes $\ell,m$. [Ljunggren’s theorem, Theorem 2.8 and reference 6](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/on-nearperfect-numbers-of-special-forms/0972225864FB4D0061B0F565BE937182) · [Zsigmondy](https://doi.org/10.1007/BF01692444)

To exclude $\ell^3$, allocate two distinct primes to each order $\ell,\ell^2,\ell^3$. Only one free prime remains. For $\ell\ge240$ even the upper index $H(131)H(r)H(29)\prod_{i=1}^3H(2\cdot240^i+1)^2$ falls below $T$. For each smaller eligible $\ell$ the checker lists **all** prime targets below 100,000 of each order. An unseen target is covered by the full index interval from 1 to $H(100000)$. Any seventh prime is tried individually below that threshold and as an interval above it. Every case gives a forbidden prime, exceeds the number of slots, or misses $T$. Thus each fixed length is prime or the product of two primes, with a repeated prime allowed.

**Least-prime cases.** Reserving $P$ and using five further slots after $a$, the eight minima $53,59,71,83,89,101,107,113$ have been excluded. The initial eleven possibilities therefore reduce to **29, 41 and 47**. For 53 the integer replay reached the last prime slot 33,768,310 times and made 2,036,855 exponent subdivisions, with zero surviving intervals. A separate run that filtered pairs of large primes using outward integer bounds also gave zero. The search uses the actual forbidden-output divisors and the complete exponent intervals described for eight primes. For larger prefix ranges a segmented sieve enumerates every eligible prime. At the terminal slot the checker can also admit composites, and an unresolved interval stops the run. [Nine-prime replay](tools/five_thirds_nine_support.py)

**Why the largest prime must supply 21491.** The following argument already works with $a\in\{29,41,47,53\}$, before the final exclusion of 53. All four are quadratic nonresidues modulo $r$, as is 131. With $r$ unable to supply itself, there are at most six sources $b,c,u,x,y,P$. Outside $P$, the nontrivial base weights are at most $1,1,2,8,8$, totaling 20. Here $x,y\le Q<2\cdot10^{31}$, below the least nonidentity root of $z^h=1\bmod r^9$. Let $j$ count the residue-one bases among $u,x,y$, and let $w$ be the sum of their respective weights from $2,8,8$. If $P$ were also residue-one, the total supply would be at most $20-w+5(j+1)\le28$, below 51.

With $P$ outside the residue-one class, the five other sources can supply at most $20-w+4j\le22$. Thus $P$ supplies at least $51-22=29$ factors of $r$. The five base contributions together with all six length contributions are at most $20-w+5j\le23$. There is a stronger bound. If $p\not\equiv1\bmod r$ and $r^i\mid L_p$, the block $\Phi_{r^i}(p)$ has only primitive prime divisors, all in $t$, since $r$ itself cannot divide it and 13 and 61 are too small to realize order $r^i$. It is $1\bmod3$ and a nonsquare by Ljunggren. It therefore needs two distinct residue-one targets for each order $r^i$. The length weight at any such source is at most $\lfloor j/2\rfloor$. At a residue-one source it remains at most $j-1$. Consequently the non-$P$ base terms plus **all** source length terms are at most
$$
20-w+(6-j)\lfloor j/2\rfloor+j\max(0,j-1)\le20.
$$
The maximum follows by the eight possible subsets of $u,x,y$. The base term of $P$ must be at least $51-20=31$. Since $P$ supplies $r$ at a nontrivial order dividing $h$, lifting the exponent gives $v_r(\sigma(P^{L_P-1}))=v_r(P^h-1)+v_r(L_P)\ge31$. This forces
$$
P\not\equiv1\pmod r,\qquad P^{10745}\equiv1\pmod{r^{31}}.
$$
The 10,744 nonidentity lifts modulo $r^{31}$ all have least positive representatives exceeding $10^{130}$. One exact replay starts with 3, whose order modulo $r$ is $10745=5\cdot7\cdot307$. Raising 3 to $r^{30}$ modulo $r^{31}$ lifts the generator. Its first 10,744 positive powers give all nonidentity roots. An independent calculation reproduced the same 131-digit minimum. This identifies a single mandatory source of the missing factors of 21491. [Valuation and modular checks](tools/five_thirds_nine_support.py)

**Possible orders of $P$ modulo $r$.** This order is a nontrivial divisor of $10745=5\cdot7\cdot307$ and divides $L_P$. In fact $10745\nmid L_P$. Otherwise all seven nontrivial divisors of 10745 would require distinct primitive targets. The blocks $\Phi_7(P)$ and $\Phi_{307}(P)$ each need a second primitive target by the square-repunit and parity argument. Neither block can contain 13 or 61. The exceptional factors 7 and 307 themselves are forbidden. Select these nine distinct targets, exactly one of which is selected for order 5. The prime 13 cannot realize any of the seven orders. Both 131 and 61 could realize only order 5, so at most one of those two can belong to the selected list. Apart from 131 there are only seven residual targets outside $P$. This leaves at most eight available for the nine selections, a contradiction. The only possible orders modulo $r$ are therefore **$5,7,35,307,1535,2149$**.

**The same prime must supply 131.** Its required incoming valuation is at least $36-1=35$. The orders of $a=29,41,47,53$ modulo 131 are respectively $130,65,26,5$. Even orders are impossible, while a length multiple of five at 41 or 53 would force the forbidden prime 5 or 11. The base $r$ cannot supply 131 either.

Suppose $P$ supplies no factor of 131. Write $j$ for the number of residue-one bases modulo 131 among $b,c,u,x,y,P$. The two-target argument gives length weights at most $\lfloor j/2\rfloor$ for non-one sources, and at most $j-1$ for a residue-one source. At the five potential sources $b,c,u,x,y$, nontrivial base weights $v_{131}(p^{65}-1)$ are bounded respectively by $2,2,4,15,15$. These follow by enumerating the least nonidentity roots modulo $131^3,131^5,131^{16}$ and using the prime ranges already established. Checking the 64 subsets of the six bases that could be residue-one gives two bounds. If either of $x,y$ contributes no nontrivial base weight, supply is at most 33. When both contribute, all terms except their two base weights total at most 13. Their two weights must therefore sum to at least 22. Each is at least seven, since the other is at most 15.

The least nonidentity root modulo $131^7$ is $30{,}483{,}165{,}135{,}170$. Thus $x,y,P>3\cdot10^{13}$, and $H(3\cdot10^{13})^3<H(7\cdot10^{12})$. Their combined index fits the single reserved interval in the earlier **four-free-base** search. Its sole surviving list for $a,b,c,u$ is $29,251,5231,5792789$. The first three have even order modulo 131, and the last has base weight exactly one. None is residue-one. Only $P$ could be a residue-one target, so no other non-one source has even one length factor 131, since that would require two such targets. The total supply is at most $1+15+15=31$, below 35. This contradiction proves that the divisor sum at $P$ contains **both 131 and $21491^{31}$**. [Four-free-base survivor](tools/five_thirds_fourth_support.py) · [Joint-supply checks](tools/five_thirds_nine_support.py)

**Five orders remain.** Joint supply eliminates order $2149=7\cdot307$ modulo $r$. Supply of 131 requires either $P\equiv1\bmod131$ and $131\mid L_P$, or nontrivial order $5,13,65$ modulo 131 dividing $L_P$. A required factor 5 would produce the already excluded length factor $5\cdot7\cdot307$. The other possibilities give $7\cdot307\cdot s\mid L_P$ with $s=13$ or 131. Its seven nontrivial divisor orders again need nine targets in total because 7 and 307 each need two. Neither 13 nor 61 can realize any of these seven orders. At most eight residual primes outside $P$ are available. Therefore $\operatorname{ord}_{21491}(P)$ is one of **$5,7,35,307,1535$**.

**At least four copies of 131 come from $P$.** If $x\ge3\cdot10^{13}$ the same four-free-base search fixes $a,b,c,u$. Allowing all eight residue-one choices for $x,y,P$ still bounds the non-$P$ supply of 131 by 31. If $x<3\cdot10^{13}$ its nontrivial base weight is at most six. For each admissible pair $b,c$ and upper bound on $u$, evaluate the true base weights at $b,c$ and use upper weights at $u,x,y$. Count separately the possible target primes that are one modulo 131 and those that are one modulo $131^2$. Write their upper counts as $j,j_2$. An eligible non-one source has length weight at most $\min(\lfloor j/2\rfloor,1+\lfloor j_2/2\rfloor)$. A residue-one source has length weight at most $\min(j-1,1+j_2')$, where $j_2'$ counts potential second-level targets other than itself. These bounds apply the two-target and one-target rules at orders $131^i$ for $i\ge1$ and $i\ge2$ respectively.

The primes $b,c$ are too small to be one modulo $131^2$, since a prime $5\bmod6$ of that form is at least $4\cdot131^2+1$. This test also applies to $u$ using the upper bound for its particular prefix. Enumerating the remaining masks gives non-$P$ supply caps of $31,29,29,29$ for $a=29,41,47,53$ respectively. The large-$x$ list starts with 29. Thus the demand of 35 leaves at least four copies at $P$ in every case and at least six when $a\ne29$. A separate exact prefix enumeration reproduced all four maxima. [Capacity calculation](tools/five_thirds_nine_support.py)

If $P\equiv1\bmod131$, this supply would require $131^4\mid L_P$. The order at $r$ also requires a prime factor $\ell\in\{5,7,307\}$ in $L_P$. The nine nontrivial divisors of $131^4\ell$ need nine distinct primitive targets. Neither 13 nor 131 could be one of them, leaving eight available. Thus $P$ has nontrivial order modulo 131. Next, if $131^3\mid L_P$, the seven nontrivial divisors of $131^3\ell$ would require ten targets because each of $131,131^2,131^3$ now needs a second primitive target. The prime 13 cannot realize any of the seven orders, leaving at most nine available. This gives $v_{131}(L_P)\le2$ and, by lifting the exponent, $131^2\mid P^{65}-1$.

**At most two primes can reach $2\cdot10^{14}$.** Otherwise $x,y,P$ are at least that large and their combined index fits the earlier four-free-base interval. The same six small primes are forced. Even their six limiting indices, multiplied by $H(2\cdot10^{14})^2 H(10^{56})$, fall strictly below $T$. Thus $x<2\cdot10^{14}$. More specifically, if $x\ge3\cdot10^{13}$ then the same reserved-index test already forces $a,b,c,u=29,251,5231,5792789$. This subcase is excluded at minima 41 and 47. This lowers its nontrivial base weight at $r$ from eight to four, since the least nonidentity root modulo $r^5$ is $98986783607094314$. The non-$P$ base weights now total at most 16. Repeat the two-target calculation above with losses from $2,4,8$ at $u,x,y$. The non-$P$ base terms plus all length terms total at most 16 over all eight masks. Hence $v_r(P^{10745}-1)\ge51-16=35$ and $r^{35}\mid\sigma(P^{L_P-1})$.

**A finite list of congruence classes.** Modulo $r^{35}$ there are 1,564 lifted roots of orders $5,7,35,307,1535$. Modulo $131^2$ there are 64 lifted roots of orders $5,13,65$. The Chinese remainder theorem combines them with $P\equiv5\bmod6$ into 100,096 residue classes modulo $6\cdot131^2 r^{35}$. The smallest positive representative has 152 digits. The checker verifies each representative by direct reduction against all three moduli. In particular $P>10^{151}$. Each class still contains infinitely many integers. [Exact CRT replay](tools/five_thirds_nine_support.py)

At minimum 53 one further exclusion gives an independent check on the length search. If $13\mid L_{53}$, then $\Phi_{13}(53)=13\cdot3297113\cdot11681692691969$ forces two more primes and leaves three free bases besides the reserved $P$. Their complete intervals miss the target. Also $\Phi_{11}(53)$ and $\Phi_7(89)$ are forbidden primes $1\bmod3$, certified in the checker.

### Excluding the four-prime list

With the nine-prime hypotheses above, the four smallest primes of $t$ outside $\{131,21491\}$ cannot be $29,251,5231,5792789$. This exclusion holds for every choice of the three larger primes. It implies that **the third-largest prime of $t$ is less than six trillion**.

Suppose the four primes are as displayed. Write $u=5792789$ and denote the three larger primes by $x<y<P$. The only possible prime divisors of $\sigma(t)$ are $13,61,29,131,251,5231,21491,u,x,y,P$. Write $e_p=v_p(t)$, so $L_p=e_p+1$ is odd. The cofactor equation gives $v_s(\sigma(t))=e_s$ for $s=29,u$. If a prime $\ell$ divides $L_p$, then $\Phi_\ell(p)=(p^\ell-1)/(p-1)$ divides $\sigma(p^{e_p})$. Each entry in the last column is a forbidden prime divisor of this sum for the corresponding $\ell$.

| $p$ | Prime length divisors $\ell$, in order | Forbidden prime for each $\ell$, in the same order |
|---|---|---|
| $29$ | $3,5,7,11,13,17,19,23,29,31$ | $67,732541,7,23,521,3911,1386659,131327761273,59,36767$ |
| $u$ | $3,5,7,11,13,17,19,23$ | $7,35201,17599,23,599,17239,419,1289$ |

Every listed witness below $u$ is outside the known output set. The one larger witness, $131327761273$, is $1\bmod3$ and distinct from 13 and 61. The rows force $L_{29}\ge37$ and $L_u\ge29$. Consequently the other prime powers must supply **at least 36 factors of 29 and at least 28 factors of $u$**, counted with multiplicity. [Prime and divisibility checks](tools/five_thirds_high_third.py)

To bound the supply from a base $p$, let $h$ be the odd part of $s-1$. If $p\not\equiv1\bmod s$ and $s$ divides $\sigma(p^{e_p})$, the order of $p$ modulo $s$ divides both $h$ and $L_p$. Lifting the exponent gives $v_s(\sigma(p^{e_p}))=v_s(p^h-1)+v_s(L_p)$. A base $p\equiv1\bmod s$ contributes exactly $v_s(L_p)$. For each $1\le i\le v_s(L_p)$, a primitive prime divisor of $p^{s^i}-1$ has order $s^i$ and divides $\sigma(p^{e_p})$. Different orders require different primes, all $1\bmod s$. Direct reduction of the eight fixed possible outputs leaves only $x,y,P$ eligible for either $s$. If $j$ of these three are $1\bmod s$, then $v_s(L_p)\le j$, with bound $j-1$ when $p$ itself is one of them. All orders used here are odd and greater than two, so the primitive-divisor exceptions do not apply. [Zsigmondy's theorem](https://doi.org/10.1007/BF01692444)

**Supply of 29.** Each of the five fixed bases other than 29 has even order modulo 29. For the two bases $x<2\cdot10^{14}$ and $y<2\cdot10^{31}$, the least positive nonidentity roots of $z^7=1$ modulo $29^{11}$ and $29^{22}$ are respectively $732369575995099$ and $48292266116286025880113095883420$. Both exceed the corresponding upper bound. Thus if $x$ or $y$ is a supplier of residue different from one, its base contribution is at most 10 or 21 respectively. Assume $P$ supplies no 29. For each of $x,y$, allow its base bound plus $j$ when it differs from one, and $j-1$ when it is one. The maximum over all eight residue choices for $x,y,P$ is 33, below the required 36. Hence $P$ supplies 29.

**Supply of $u$.** Here $h=43\cdot33679$. Among the five other fixed bases only 131 and 5231 satisfy $p^h\equiv1\bmod u$, and each has $v_u(p^h-1)=1$. The least positive nonidentity root of $z^h=1\bmod u^6$ is $4496753635237186086939022131170222$, above the bound on $y$. Thus the base contributions from $x,y$ are at most five each when their residues differ from one. Each possible supplier outside $P$ adds at most three length factors. Their total supply is at most $1+1+5+5+4\cdot3=24$, below the required 28. Hence $P$ also supplies $u$. For each root calculation, the checker lifts a generator of the subgroup of order $h$ modulo $s$ by raising it to $s^{k-1}$ modulo $s^k$. Its $h$ powers exhaust the roots because each root modulo $s$ lifts uniquely. [Exact root enumeration and valuation bounds](tools/five_thirds_high_third.py)

**Three required prime divisors, two available.** Supply of 29 forces a prime $A\in\{7,29\}$ to divide $L_P$, according as $P$ has order seven or residue one modulo 29. The established nontrivial order of $P$ modulo 131 forces a prime $B\in\{5,13\}$ into $L_P$. Supply of $u$ forces a prime $C\in\{43,33679,u\}$ into $L_P$. These three primes are distinct. The three different orders $AC,BC,ABC$ each require a primitive prime divisor of $\sigma(P^{e_P})$. For none of the eight fixed outputs $q$ does $q-1$ admit any of these orders. Indeed only $u-1$ has either factor 43 or 33679, it has no factor $A$ or $B$, and every fixed $q-1$ is smaller than $u$. The base $P$ cannot divide its own divisor sum. Only $x$ and $y$ remain for three distinct primes, a contradiction.

**Converting the exclusion to a bound.** Put $D=3\cdot10^{12}$ and $H(z)=z/(z-1)$. If the third-largest prime is at least $2D$, the three largest are all outside $\{131,21491\}$. Their combined index is strictly between 1 and $H(2D)^2H(10^{151})<H(D)$. Reserve this interval for their product and apply the earlier four-prime enumeration to every other prime outside $\{131,21491\}$. With this value of $D$ its sole surviving list is exactly the one excluded above. A separate exact-rational implementation with different exponent intervals reproduced that list. This proves the strict bound $6\cdot10^{12}$. [Four-prime enumeration](tools/five_thirds_fourth_support.py) · [Six-trillion calculation](tools/five_thirds_high_third.py)

### The single four-prime list between two and six trillion

If the third-largest prime is **at least $2\cdot10^{12}$**, the only remaining possibility for the four smallest primes outside $\{131,21491\}$ is **$(29,251,5237,2553041)$**. In particular the third-largest prime is below **two trillion** whenever the least prime is 41 or 47.

Take $D=10^{12}$. The same strict inequality $H(2D)^2H(10^{151})<H(D)$ allows the four-prime enumeration. Seven lists survive this interval test, all beginning with 29. At 29 the exponents 4 and 6 would introduce $732541$ and 7 respectively. Both are absent from every list, smaller than the three reserved primes, and distinct from 13 and 61. Since every residual exponent is positive and $0$ or $4\bmod6$, the exponent at 29 is at least 10. Let $I(p^e)=\sigma(p^e)/p^e$. For a list $(29,b,c,u)$, the lower bound
$$
I(131^{36})I(21491^{52})I(29^{10})I(b^4)I(c^4)I(u^4)
$$
already exceeds the target $13\cdot61^3/(131\cdot21491)$ for the four lists with $(b,c,u)=(251,5231,4517081),(251,5231,5790857),(263,2801,59621),(281,1619,2183201)$. Of the three surviving lists, the preceding proof excludes $(29,251,5231,5792789)$.

For the list $(29,251,5231,w)$ with $w=5792807$, the same argument forces $P$ to supply 29. All five other fixed bases have even order modulo 29 and all the original short-length witnesses remain forbidden. At $w$ the length divisors $3,5,7,11,13,17,19,23$ give forbidden prime factors $19,11,4019,23,53,307,9349,44851$ respectively. Thus $e_w\ge28$. Here $w-1=2h$ with $h=2896403$ prime. The eligible fixed bases are $29,131,251,5231$, each with $v_w(p^h-1)=1$. The least nonidentity root of $z^h=1\bmod w^6$ is $14395605463411600035130986655672024$. It exceeds the upper bound on $y$, so $x,y$ each have base contribution at most five. If $P$ supplies no $w$, the four fixed bases together supply at most $4(1+j)$, where $j$ counts $x,y,P$ congruent to one modulo $w$. Each of $x,y$ contributes at most $j-1$ in that residue class and $5+j$ otherwise. The maximum over the eight residue choices is 20. The demand of 28 forces $P$ to supply $w$. The three required orders in the preceding proof now use $C\in\{2896403,w\}$. None divides any fixed $q-1$ after multiplication by $A$ or $B$, and only $x,y$ are left as primitive divisors. This excludes the sixth list. The sole remaining list is a necessary condition for the range. [Arithmetic replay for all seven lists](tools/five_thirds_high_third.py)

For $(29,251,5237,2553041)$ the factorization $2553041-1=16\cdot5\cdot7\cdot47\cdot97$ allows orders to share 5 or 7 with those for 131 and 29. The exact divisor-sum ratio gives a different proof for this list.

### A rational gap excludes the entire list

Assume the nine-prime case with the six fixed primes $S=\{29,131,251,5237,21491,2553041\}$ and three further primes $2553041<x<y<P$. This configuration is impossible for **every** $x,y,P$ in that order. The proof first treats bounded $y$ by separating two rational numbers, then checks the complementary range without an upper cutoff on $y$.

Write $T=13\cdot61^3/(131\cdot21491)$, $H(p)=p/(p-1)$ and $I(p^e)=H(p)(1-p^{-e-1})$. Form the reduced ratio
$$
K=\frac{T}{\prod_{p\in S}H(p)}
 =\frac{771379196742793326688000000}{771379196742362141457024763}=\frac AB.
$$
Its numerator is even and its denominator is odd. Thus $Bxy-A(x-1)(y-1)$ is odd, and for any candidate
$$
\big|H(x)H(y)-K\big|\ \ge\ \frac{1}{B(x-1)(y-1)}.
$$
To bound the same difference above, let $E_p$ be a proved lower bound on $e_p$ for each fixed prime and set $g=\prod_{p\in S}(1-p^{-E_p-1})$, $J=H(10^{151})$. In the exact index equation $K/[H(x)H(y)]$, the eight finite-exponent correction factors are all at most one. Their product is at least $g(1-X^{-5})^2$ whenever $y>x\ge X$, because both free exponents are at least four. The remaining factor $I(P^{e_P})$ lies between 1 and $J$. Consequently
$$
\big|H(x)H(y)-K\big|
\le H(X)^2\big((1-g)+2X^{-5}+(J-1)\big).
$$

**Exponent bounds.** In the order $29,131,251,5237,21491,2553041$, start with exponents $36,36,6,4,52,4$. The earlier 29 witnesses remain forbidden for $x>2553041$, and $5\mid\Phi_5(251)$ excludes exponent four at 251. The product of these six lower indices times $1+1/X$ already exceeds $T$ at $X=1.7\cdot10^{12}$, so $x>X$. This step justifies excluding primes such as $3275616059$ from the three unknown divisors. The following checks then give the stronger floors $46,36,28,18,52,12$.

| Base | Prime divisors excluded from the length | Corresponding forbidden prime divisors of the geometric sums |
|---|---|---|
| $29$ | $37,41,43$ in addition to the preceding table | $149,83,173$ |
| $251$ | $3,5,7,11,13,17,19,23$ | $43,5,\Phi_7(251),309277,\Phi_{13}(251),\Phi_{17}(251),2281,47$ |
| $5237$ | $3,5,7,11,13,17$ | $79,71,7,11,3275616059,17$ |
| $2553041$ | $3,5,7,11$ | $19,5,7,23$ |

The three whole cyclotomic values in the table are primes congruent to one modulo three, all different from 13 and 61. The checker verifies deterministic Pocklington certificates for these values. It checks the other witnesses by trial division and exact divisibility. [Arithmetic certificate](tools/five_thirds_rational_gap.py) · [Pocklington criterion](https://flintlib.org/doc/algorithms/number-theory/primality-proving.html)

**For $y\le10^{21}$.** The upper index inequality $H(4\cdot10^{12})^2J<K$ forces $x<4\cdot10^{12}$. With these bounds on $x,y$, the parity gap is greater than $3.24\cdot10^{-61}$. The finite-exponent error above is less than $1.41\cdot10^{-61}$. These inequalities exclude the whole range.

**For $y\ge Y=10^{21}$.** Put $a=g(1-X^{-5})$, $b=H(Y)J$. Then $aH(x)\le K\le bH(x)$ and $b<K$. Inverting the decreasing function $H$ gives the inclusive integer bounds
$$
\left\lceil\frac{K}{K-a}\right\rceil=1788974068055\ \le x\le\
1788974071254=\left\lfloor\frac{K}{K-b}\right\rfloor .
$$
There are 534 integers $5\bmod6$ in this interval, including composites. For each, use either the exact index $I(x^4)$ or the full interval $[I(x^6),H(x)]$ for every larger admissible exponent. Denote the chosen endpoints by $l,h$ and put $c=g(1-Y^{-5})l$, $d=Jh$. Now $cH(y)\le K\le dH(y)$. In each of the 1,068 cases the checker verifies $d<K$ and
$$
\left\lceil\frac K{K-c}\right\rceil>\left\lfloor\frac K{K-d}\right\rfloor.
$$
Every resulting interval for $y$ contains zero integers. A separate exact-fraction implementation reproduced all 1,068 exclusions and the gap calculation in the other range. [Fixed-list calculation](tools/five_thirds_rational_gap.py)

### The one-trillion bound

Suppose the third-largest residual prime reaches $10^{12}$. Since $H(10^{12})^2J<H(5\cdot10^{11})$, the earlier four-prime enumeration can reserve the three largest primes together. It returns eleven lists, all beginning with 29. The earlier lower index with exponents $36,52$ at $131,21491$ and $10,4,4,4$ at the four listed primes exceeds $T$ in seven cases. Three more lists are the ones already excluded for every choice of larger primes. This leaves $(29,467,491,980417)$.

For this last list, $K=51672924692367132324352000/51672924692271535341566461$. The floors at $29,131,467,491,21491,980417$ are $36,36,18,18,52,10$. At 467 the prime length divisors through 17 force $19,11,449,\Phi_{11}(467),157,137$ respectively. The entire $\Phi_{11}(467)$ is a certified prime $1\bmod3$. At 491 the witnesses are $37,5,7,23,911,103$. At 980417 the divisors $3,5,7$ force $7,11,673$, which also excludes length nine. With $x\ge10^{12}$, the comparisons $H(1.1\cdot10^{12})^2J<K$ and $H(10^{12})H(1.2\cdot10^{12})J<K$ force $x<1.1\cdot10^{12}$ and $y<1.2\cdot10^{12}$. The same parity gap is greater than $1.46\cdot10^{-50}$, while the error is less than $2.66\cdot10^{-51}$. Hence **the third-largest prime is below $10^{12}$ throughout the nine-prime case**. [Exact bounds and primality certificates](tools/five_thirds_rational_gap.py)

**The half-trillion interval.** For a third-largest prime of at least $5\cdot10^{11}$, reserve the three upper primes using $H(5\cdot10^{11})^2J<H(2.5\cdot10^{11})$. The enumeration returns 25 lists. The same lower index leaves ten, of which three have already been excluded for every choice of larger primes. The seven remaining possibilities all begin with 29. This proves the stricter half-trillion bound when the least prime is 41 or 47.

| First three primes outside $\{131,21491\}$ | Possible fourth prime outside $\{131,21491\}$ |
|---|---|
| $29,251,5231$ | $5792861,\ 5792867,\ 5792879,\ 5792909$ |
| $29,251,5237$ | $2553053$ |
| $29,359,719$ | $456737$ |
| $29,467,491$ | $980417$ |

### Excluding all seven lists

Each of the seven four-prime lists in the table is impossible for **every** choice of the remaining three primes $x<y<P$ in this nine-prime branch. In particular, the third-largest prime of $t$ is below $5\cdot10^{11}$ for minimum 29 as well. The proof uses the exact index equation and the previously established bounds $x<10^{12}$, $y<2\cdot10^{31}$ and $P>10^{151}$. [Seven-list screen](tools/five_thirds_rational_gap.py) · [Exclusion checker](tools/five_thirds_seven_lists.py)

Write the four listed primes as $29,b,c,u$ and let $S=\{131,21491,29,b,c,u\}$. For each row set $K=T/\prod_{p\in S}H(p)$ as in the rational-gap proof. The lower fixed indices at exponents $36,52,4,4,4,4$, multiplied by $1+10^{-7}$, already exceed $T$. Thus $x>10^7$. The earlier witnesses at 29 now give $e_{29}\ge36$. When $b=251$, the factor 5 of $\Phi_5(251)$ gives $e_{251}\ge6$. Repeating the lower-index comparison gives the row-specific bound $x>X$ in the table below. This derives $X$ separately for every row without assuming $x\ge5\cdot10^{11}$.

In all rows the final exponent floors at $29,131,21491,b,u$ are $46,36,52,28,10$ respectively. At $c=5231,5237,719,491$ they are $18,18,22,28$ respectively. The checker verifies short forbidden prime divisors and covers all smaller admissible lengths. Four divisibility arguments account for lengths that require more than a small prime witness.

- **Length divisible by 13 at 5231.** The prime $q=40165725956981$ divides $\Phi_{13}(5231)$ and lies strictly between the upper bound on $x$ and the lower bound on $P$. The block is coprime to $13,61$ and all six fixed primes, so $q=y$. Dividing out $q$ leaves $10453074620347880113528227943613$, which is coprime to $q$, below $P$, and $2\bmod3$. This cofactor would be an odd power of $x$. It lies strictly between $10^{12}$ and $X^3$ in each relevant row, excluding every odd power.
- **Length divisible by 5 at 456737.** Its block is coprime to all fixed outputs, smaller than $X^2$ and $1\bmod3$. A product of the remaining primes below $P$ would require at least two factors counted with multiplicity.
- **Length divisible by 17 at 359.** Put $M=\Phi_{17}(359)$. It is coprime to all fixed outputs, smaller than $P$, $1\bmod3$, and strictly between two consecutive squares. Its only possible prime divisors are $x,y$. The total multiplicity must be even, so both exponents must be odd. Since $M<X^4$, this forces $M=xy$. The weaker floor $e_{359}\ge16$ has already been verified. Using it in $g$, set $a=g(1-X^{-5})^2$. The exact ratio puts $K/[H(x)H(y)]$ between $a$ and $J$. Substituting $H(x)H(y)=M/(M+1-x-y)$ puts the integer $x+y$ between $M+1-MJ/K$ and $M+1-Ma/K$. The ceiling of the lower endpoint is $229790181763148131423351968067$, one above the floor of the upper endpoint.
- **Length divisible by 19 at 467.** The same coprimality, residue and nonsquare tests apply to $M=\Phi_{19}(467)$. This time $M>10^{12}(2\cdot10^{31})>xy$, so its total multiplicity is at least four and $xy\le M/X^2$. With the weaker floor $e_{467}\ge18$, the parity gap is at least $X^2/(BM)$ for $K=A/B$. It exceeds $4.50\cdot10^{-51}$, while the exponent error is below $2.66\cdot10^{-51}$. Length 19 and all its multiples are thereby excluded.

At the final floors, use the rational-gap inequality for $y\le Y$ and the closed integer intervals for $y\ge Y$. The two choices at each possible $x$ cover exponent four and every admissible exponent at least six. The table records every row. An independent exact-fraction implementation reproduced the 112,494 empty intervals and all seven strict gap comparisons. [Floor witnesses, rational inequalities and interval replay](tools/five_thirds_seven_lists.py)

| $u$ | Lower bound $X$ for $x$ | Split $Y$ for $y$ | Intervals containing no integer $y$ |
|---:|---:|---:|---:|
| 5792861 | $4.6\cdot10^{11}$ | $5\cdot10^{18}$ | 14,334 |
| 5792867 | $4.2\cdot10^{11}$ | $10^{20}$ | 610 |
| 5792879 | $3.7\cdot10^{11}$ | $1.9\cdot10^{18}$ | 24,188 |
| 5792909 | $2.7\cdot10^{11}$ | $4\cdot10^{17}$ | 64,764 |
| 2553053 | $4.1\cdot10^{11}$ | $7\cdot10^{18}$ | 8,268 |
| 456737 | $3.1\cdot10^{11}$ | $10^{22}$ | 4 |
| 980417 | $5.1\cdot10^{11}$ | $3\cdot10^{20}$ | 326 |

### The 200-billion bound

**The third-largest prime divisor of $t$ is below 200 billion whenever $t$ has nine distinct prime divisors under the exact-four hypotheses.** To lower the half-trillion bound, take a proposed lower bound $X$ for the third-largest prime. The three largest primes all exceed $131,21491$ in these ranges. Their combined index is strictly between 1 and $H(X)^2J<H(X/2)$. This permits the same exhaustive four-prime search with reserved upper index $H(X/2)$. Ten four-prime lists have already been excluded for every choice of larger primes. For the ordinary lower-index test use $e_{131}\ge36$, $e_{21491}\ge52$ and exponents at least four elsewhere. At minimum 29 use $e_{29}\ge10$ as before. Every listed row starting with 47 has second listed prime 59, and $\Phi_5$ at either base contains the forbidden prime 11, giving both exponents at least six.

| Range for the third-largest prime $x$ | Four-prime lists from the interval search | Previously excluded | Exceed the target at the lower indices | Excluded with a finite upper bound on $y$ | Requiring a separate argument |
|---|---:|---:|---:|---:|---:|
| $250\cdot10^9\le x<500\cdot10^9$ | 46 | 10 | 26 | 10 | 0 |
| $200\cdot10^9\le x<250\cdot10^9$ | 57 | 10 | 33 | 12 | 2 |

For the finite-$y$ column, $K>H(X)J$. Since $K\le H(X)JH(y)$, take $y\le V=\lceil K/(K-H(X)J)\rceil$. Write $Z$ for the row's upper bound on $x$. To test a possible short length divisor $\ell$ at a fixed base $p$, divide $\Phi_\ell(p)$ by every power of each known possible output $13,61$ and the six fixed primes. The remaining integer $m$ is below $P$ in every tested case. Its only possible prime factors are $x,y$. If it has $k$ prime factors counted with multiplicity, then $X^k\le m\le V^k$ and $m\equiv2^k\bmod3$. These tests include $k=0$ for $m=1$. An explicit forbidden prime divisor also excludes a length. A known divisor $q>Z$ inside the range must equal $y$, so removing all copies of $q$ leaves a product that must pass the same tests with upper bound $Z$. At 47 this last observation applies, for example, to the prime $368592716837\mid\Phi_{29}(47)$ in the second range.

These tests give floors on the four listed exponents of $(36,22,16,10)$ at minimum 29 and $(30,28,16,10)$ at minimum 47, with $(36,18,18,10)$ for the list starting $29,467,491$. With those floors the exponent error is strictly less than $1/(BZV)$ for each of the ten and twelve lists in the finite-$y$ column. Both inequalities are evaluated as fractions. The first range is therefore empty, establishing the upper bound $250\cdot10^9$ used in the second row. [Exact interval and divisibility checks](tools/five_thirds_quarter_trillion.py)

The final two lists are $(29,251,5231,5792933)$ and $(29,251,5471,116819)$. For both lists the same initial index argument gives $x>230\cdot10^9$ for every completion. At 5792933, lengths divisible by $3,5,7$ force $31,11,43$ respectively. At 116819 the corresponding witnesses are $19,41,14533$. At 5471 the only additional difficulty is length divisible by 11. The integer
$$
M=\Phi_{11}(5471)=24029599705635538001589942488643459361
$$
is coprime to all fixed outputs, a nonsquare, $1\bmod3$, and below both $P$ and $(230\cdot10^9)^4$. It would equal $xy$. At the weaker floor $e_{5471}\ge10$, the ceiling of the lower bound on $x+y$ is $103787792640844147039928006$ and the floor of the upper bound is one less. This excludes the block. The witnesses $7,5,337,313$ at lengths $3,5,7,13$ then give $e_{5471}\ge16$.

For the two lists use $Y=7\cdot10^{17}$ and $5\cdot10^{18}$, respectively. Below each split the parity gap exceeds the exponent error. Above the splits the two exact searches give 25,726 and 3,574 closed intervals with no integer $y$. These two lists are thereby excluded for every choice of larger primes. A separate implementation reproduced the four-prime counts, gap tests and final 29,300 interval exclusions. The remaining nine-prime cases have $x<200\cdot10^9$ and least prime 29, 41 or 47. [Final two calculations](tools/five_thirds_quarter_trillion.py)

### The 100-billion bound

In the same exact-four, nine-prime case, **the third-largest residual prime $x$ is below $100{,}000{,}000{,}000$**. Set $X=10^{11}$, $Z=2\cdot10^{11}$ and suppose $X\le x<Z$. The reserve $H(X/2)$ leaves 108 four-prime lists. Twelve have already been excluded for every choice of larger primes, and 67 exceed the target using the lower indices from the preceding section. On 17 of the remaining 29, $K>H(X)J$ gives a finite upper bound on $y$ and the preceding denominator argument applies. In particular $871037\mid\Phi_{19}(281)$ is a forbidden prime in two of those rows. The final twelve lists are shown below. [Complete arithmetic replay](tools/five_thirds_hundred_billion.py)

**Eliminating short lengths without factoring an entire divisor sum.** Suppose a prime $\ell$ divides the length at a fixed base $p$. Strip every power of $13,61$ and of the six fixed primes from $\Phi_\ell(p)$. When the resulting cofactor $m$ is between 1 and $P$, only $x,y$ can divide it. If $m$ is a nonsquare and $1\bmod3$, it must equal $x^i y^j$ with $i,j$ both positive and odd. All multiplicities are covered by trying even $i+j$ while $X^{i+j}\le m$. This uses actual prime bases and the restriction that every residual prime is $2\bmod3$.

For each pair of multiplicities, use the exponent floors already proved, increasing the one at $p$ to at least $\ell-1$ under the current assumption. Let $g$ be the resulting product of finite-exponent corrections and set $c=g(1-X^{-5})^2/K$, $d=J/K$. A solution must satisfy $cH(x)H(y)\le1\le dH(x)H(y)$. On a closed integer interval $l\le x\le u$, these inequalities give
$$
y\ \ge\ \max\left(l+1,\left\lceil\frac1{1-cH(u)}\right\rceil\right),\qquad
y\ \le\ \left\lfloor\frac1{1-dH(l)}\right\rfloor \quad\text{if }dH(l)<1.
$$
If $cH(u)\ge1$ the interval is already impossible. The earlier upper bound $2\cdot10^{31}$ for $y$ applies throughout. With resulting endpoints $v,w$, discard empty intervals and any interval with $m\notin[l^iv^j,u^iw^j]$. Bisect the others. At a single integer $x$, divisibility by $x^i$ and $x\equiv5\bmod6$ are necessary. A length is eliminated only when this covers all possible multiplicities and all possible $x$. This also handles a block with more than one candidate prime order without assuming that its prime factorization is known. [Divisor-sum block test](tools/five_thirds_hundred_billion.py)

**A larger minimum gap.** If $K=A/B$ in lowest terms, then $A\equiv B\not\equiv0\bmod3$. Indeed $T\equiv1\bmod3$ and the six factors $H(p)$ are each $2\bmod3$. Thus $D=Bxy-A(x-1)(y-1)$ is both odd and divisible by three. It follows that $|D|\ge3$. After the fixed exponent checks, the exact index also gives $K>g(1+1/x)$. Replace $X$ by $L=\max(X,\lfloor g/(K-g)\rfloor+1)$. Let
$$
E=H(L)^2\big(1-g+2L^{-5}+J-1\big),\qquad
Y=\left\lfloor\frac{3}{BZ E}\right\rfloor-1.
$$
The checker verifies $E<3/(BZY)$. This contradicts the minimum gap for every $y\le Y$. For $y\ge Y$ the earlier inverse-index calculation gives closed intervals for $y$, one for $e_x=4$ and one covering every $e_x\ge6$ at each possible $x$.

| First three listed primes | Fourth primes, in order | Empty integer intervals for $y$, in the same order |
|---|---|---|
| $29,251,5231$ | $5792981,5792993,5793041,5793077,5793113$ | $14638,17552,1140,49306,70174$ |
| $29,251,5237$ | $2553071,2553101$ | $4714,31914$ |
| $29,257,3557$ | $280547$ | $42$ |
| $29,281,1619$ | $2183501,2183507$ | $1906,3460$ |
| $29,467,491$ | $980423$ | $1216$ |
| $47,59,1487$ | $746129$ | $294$ |

All 196,356 intervals contain zero integers. An independent calculation reproduced the support counts and empty intervals using separate exponent certificates. Together with the previous upper bound, this excludes every $x\ge10^{11}$ under the stated hypotheses. [Exact range and length checks](tools/five_thirds_hundred_billion.py)

### The 50-billion bound

Suppose $50\cdot10^9\le x<100\cdot10^9$. Using $X=50\cdot10^9$, $Z=100\cdot10^9$ and reserve $H(X/2)$ gives 203 four-prime lists. Remove only the twelve lists previously excluded for *all* sizes of the larger primes. The twelve lists tested in the 100-to-200-billion interval receive a fresh test here.

For each fixed listed base, try the admissible exponents $4,6,10$ in order. A forbidden divisor or an impossible remaining product for lengths $5,7,11$ eliminates the corresponding exponent. If all three fail, the exponent is at least twelve. Using these floors together with the ones at $131$ and $21491$, a solution must satisfy $K>g(1+1/Z)$. This eliminates 141 lists. Of the remaining 50, exactly 33 have $K>H(X)J$. On these 33 the finite upper bound $V=\lceil K/(K-H(X)J)\rceil$ for $y$ makes the exponent error smaller than $3/(BZV)$. The short-length tests include the forbidden primes $1242771839\mid\Phi_7(2693)$, $439227293\mid\Phi_7(15017)$ and $221162371\mid\Phi_{13}(1493)$. At 1493 the order-11 block also has the prime factor $18916862947511$. The checker verifies every prime and divisibility claim it uses. [Length and product checks](tools/five_thirds_quarter_trillion.py)

The last 17 lists have prefixes $29,251,5231$ (nine lists), $29,251,5237$ (three), $29,257,3527$ (one), $29,263,2687$ (one), $29,263,2693$ (one), or $29,281,1619$ (two). For each, use the nonsquare cofactor test and the gap of three from the preceding section. Above the row's split for $y$, all 1,814,210 inclusive integer intervals are empty. An independent calculation reproduced the list counts and the interval exclusions. [Exact 50-billion replay](tools/five_thirds_hundred_billion.py)

| Range of $x$ | Raw lists | Earlier uniform exclusions | Lower-index exclusions | Finite upper bound on $y$ | Lists requiring integer-interval checks | Empty intervals |
|---|---:|---:|---:|---:|---:|---:|
| $100\cdot10^9\le x<200\cdot10^9$ | 108 | 12 | 67 | 17 | 12 | 196,356 |
| $50\cdot10^9\le x<100\cdot10^9$ | 203 | 12 | 141 | 33 | 17 | 1,814,210 |

Consequently **the third-largest prime of $t$ is less than 50 billion** under the exact-four, nine-prime hypotheses. This supplies the upper endpoint for the next interval.

### The 25-billion bound

Let $x<y<P$ be the three largest distinct prime divisors of $t$. Assume the exact-four, nine-prime hypotheses above. The preceding bound gives $x<50\cdot10^9$. Suppose now $X\le x<Z$ with $X=25\cdot10^9$ and $Z=50\cdot10^9$. The reserve $H(X/2)>H(X)^2J$ gives 354 candidate lists of four smaller primes. Twelve lists had already been excluded uniformly. Lower bounds on the component indices eliminate 240 more. After the length-seven check below, 69 lists have exponent error below the minimum denominator gap throughout the allowed range of $y$. This leaves 33 lists.

**A length-seven divisor at the fourth listed prime.** Three lists begin $(29,251,5231)$ and end in $u=5793527,5793611,5794133$. The shorter-length checks already give $e_u\ge6$. If $7\mid e_u+1$, then $\Phi_7(u)=(u^7-1)/(u-1)$ divides $\sigma(t)$. Removing primes from $\{13,61,131,21491,29,251,5231,u\}$ removes exactly one factor of 29 in each row. The remaining integer $m$ satisfies
$$
2\cdot10^{31}<m<\min(P,X^5),\qquad m\equiv2\pmod3,\qquad m\equiv5\pmod9.
$$
Only $x,y$ can divide $m$. Their common residue $2\bmod3$ forces an odd number of factors counted with multiplicity. One factor is impossible since $y<2\cdot10^{31}$, and five or more would have product at least $X^5$. A cube modulo 9 is $0,1$ or $8$. Thus $m=x^2y$ or $m=xy^2$.

Under each of these two identities, the exact index bounds give a closed interval for $y$ on every proposed interval for $x$. The endpoint products bound $x^2y$ and $xy^2$ since both expressions increase in each argument. Discard an interval if the product cannot contain $m$, split it otherwise, and check divisibility at any surviving single integer $x$. Both identities fail for each of the three values of $u$. Lengths are odd and coprime to 3. Excluding 5 and 7 raises $e_u$ to at least 10. One of the three lists then passes the denominator-gap test and the other two pass the final interval test.

For each of the 33 final lists the denominator gap excludes all $y$ up to a row-specific split. Above that split, inversion of the index bounds restricts $x$ to a finite interval, which is intersected with $[X,Z)$ and $x\equiv5\pmod6$. At each such integer the two exponent cases $e_x=4$ and $e_x\ge6$ give closed intervals for $y$. The independent integer-arithmetic replay checked **12,084,672** intervals. None contained an integer in the required range $\max(x+1,\mathrm{split})\le y\le2\cdot10^{31}$. Thus **$x<25$ billion**. This is a computer-assisted bound for nine residual primes. [Exact arithmetic replay](tools/five_thirds_twenty_five_billion.py)

**Sharper bounds at minima 41 and 47.** Use the same reserve, lower-index test, denominator gap and closed-interval test, allowing only four-prime lists whose first member is the stated minimum. The global 25-billion bound supplies the first upper endpoints. The second interval for minimum 47 starts from the bound in its preceding row. None of these calculations needs the length-seven argument.

| Least prime of $t$ | Tested range of $x$ in billions | Four-prime lists | Lower index | Denominator gap | Lists needing intervals | Intervals checked |
|---:|---:|---:|---:|---:|---:|---:|
| 41 | $[2.5,25)$ | 8 | 0 | 5 | 3 | 4,399,002 |
| 47 | $[12.5,25)$ | 16 | 12 | 3 | 1 | 16,508 |
| 47 | $[5,12.5)$ | 35 | 26 | 5 | 4 | 574,974 |

Across these three ranges the independent replay found no integer $y$ in any of the 4,990,484 intervals. Thus **if $x\ge5$ billion, the least prime of $t$ must be 29**. The existence of a solution at smaller $x$, or with more than nine residual primes, remains undecided. [Replay of all four ranges](tools/five_thirds_twenty_five_billion.py)

**A finite set for the recurring triple.** Suppose $5\cdot10^9\le x<25\cdot10^9$ and the first four primes besides $131,21491$ are $29,251,5231,u$. The fourth prime must lie in **$5{,}794{,}131\le u\le5{,}806{,}242$**. Exactly **394** primes in this interval are $5\bmod6$. This count is for the entire range of $x$ before further divisibility tests.

To see this, take the five fixed bases $131,21491,29,251,5231$ with respective exponent floors $36,52,10,6,6$. The last three floors use the forbidden outputs $732541\mid\Phi_5(29)$, $7\mid\Phi_7(29)$ and $5\mid\Phi_5(251),\Phi_5(5231)$. Put $K=T/\prod H(p)$ and $g=\prod(1-p^{-(e_p+1)})$ over the five bases using these floors. Define $W=g(1+1/(25\cdot10^9))$ and $S=H(5\cdot10^9)^2J$. Multiplicativity gives $W(1+1/u)<K<H(u)S$. Since $W,S<K$, the exact open interval for this test is $W/(K-W)<u<K/(K-S)$. Taking its integer endpoints and checking primality by trial division gives the stated values. [Fourth-prime calculation](tools/five_thirds_twenty_five_billion.py)

**The three largest prime powers must supply all of $13\cdot61^3$ in this prefix.** The equation $131\cdot21491\,\sigma(t)=13\cdot61^3t$ fixes these valuations in $\sigma(t)$ at one and three. Every component length is odd and coprime to 3. To supply 13 a base must be $1\bmod13$ and its length a multiple of 13. To supply 61 the base must have order one or five modulo 61. In the first case its length is divisible by 61. In the second it is divisible by five, which would force a forbidden factor 5 if the base were also $1\bmod5$. Among the five fixed primes only 131 can pass the 13 residue test, and $79\mid\Phi_{13}(131)$ rules it out. None can supply 61.

Of the 394 possible fourth primes $u$, exactly 30 are $1\bmod13$. A forbidden divisor of $\Phi_{13}(u)$ eliminates 22 as sources of 13. For seven more, stripping all fixed outputs leaves a nonsquare $1\bmod3$ below $P$, and the index bounds exclude every mixed product of $x$ and $y$ as in the 100-billion argument. For the last, $u=5803253$, strip exactly $13\cdot131$. The remaining integer $m$ is $2\bmod3$ and satisfies $2\cdot10^{31}<m<\min(P,(5\cdot10^9)^9)$. Its total multiplicity is therefore 3, 5 or 7. Residues modulo 7, 31 and 29 exclude pure powers with those respective exponents. The monotonic product and index tests exclude all twelve mixed products $x^iy^{k-i}$ for $1\le i<k$.

For 61, the order test admits 30 fourth primes and the forbidden factor 5 removes seven. For the remaining 23, forbidden prime divisors and the mixed-product test leave only $u=5803907,5804639$. In each case the index bound excludes the entire four-prime list. With $K=T/\prod H(p)$ over all six fixed bases and $h=H(5\cdot10^9)J$, both rows have $K>h$ and $x<y\le V=\lceil K/(K-h)\rceil$. The respective values of $V$ are 7,651,154,996 and 6,560,517,136. Testing the short lengths with both primes below $V$ gives exponent floors $36,52,44,26,18,10$ at $131,21491,29,251,5231,u$. In the two rows the maximum exponent error is less than 0.022 and 0.017 of the minimum denominator gap, respectively. Thus **exactly one of $x,y,P$ supplies 13, and the divisor sums at those same three bases must together supply all three factors of 61**. This restriction applies to every completion of the recurring triple in the stated interval. [Prime-divisor, multiplicity and gap checks](tools/five_thirds_prefix_suppliers.py)

From the repository root, the following commands replay the calculations in order.

~~~sh
python3 -B research/tools/five_thirds_fourth_support.py
python3 -B research/tools/five_thirds_eight_support.py
python3 -B research/tools/five_thirds_nine_support.py
python3 -B research/tools/five_thirds_high_third.py
python3 -B research/tools/five_thirds_rational_gap.py
python3 -B research/tools/five_thirds_seven_lists.py
python3 -B research/tools/five_thirds_quarter_trillion.py
python3 -B research/tools/five_thirds_hundred_billion.py
python3 -B research/tools/five_thirds_twenty_five_billion.py
python3 -B research/tools/five_thirds_prefix_suppliers.py
~~~

### The largest exponent in the recurring prefix

Consider a hypothetical perfect number $N=5\cdot 3^2\cdot13^2\cdot61^4t$. Suppose every prime dividing $t$ is $2\bmod3$ and its prime divisors are exactly $131,21491,29,251,5231,u,x,y,P$. The four free primes satisfy $5231<u<x<y<P$ and $u\ne21491$. Take $5\cdot10^9\le x<25\cdot10^9$. Under precisely these conditions the exponent of $P$ in $N$ is **34**, and $13$ does not divide $\sigma(P^{34})$. The proof also gives $y<10^{24}$. These implications cover every possible completion in this interval. They can be applied whenever their stated hypotheses hold. [Theorem from perfectness](../OddPerfect/FiveThirdsRecurringPrefix.lean)

The equation for the residual factor is $131\cdot21491\,\sigma(t)=13\cdot61^3t$. The component indices first give $5{,}794{,}131\le u\le5{,}806{,}242$. Exactly **394 primes** in this interval are $5\bmod6$. For the bound on $y$, assume $y\ge10^{24}$. At every one of the 2,019 integers in the interval congruent to five modulo six, the proof computes an integer $W$. If $x\le W$, lower bounds on the component indices already put the product above its required value. If $x\ge W+1$, upper bounds on the same product put it below that value. Both comparisons use exact integer arithmetic. [Fourth-prime interval](../OddPerfect/FiveThirdsPrefixWindow.lean) · [Prime count](../OddPerfect/FiveThirdsPrefixCandidates.lean) · [Integer comparisons](../OddPerfect/FiveThirdsPrefixCrossing.lean)

At 29 and 251 the residual balance requires at least 46 and 28 copies respectively in $\sigma(t)$. The components other than $P$ can contribute at most 35 and 25. Consequently $29^{11}251^3$ divides $\sigma(P^{v_P(t)})$. The available prime divisors then force both 7 and 5 to divide the length $L=v_P(t)+1$. The cyclotomic factors of orders 7 and 35 each require two distinct primes. If $L$ were a proper multiple of 35, the additional exact orders would require more eligible primes than the support contains. Thus $L=35$. A component supplying 13 would have length divisible by 13, so $P^{34}$ cannot supply it. [Valuation proof](../OddPerfect/FiveThirdsPrefixExponent.lean) · [Exact-order count](../OddPerfect/FiveThirdsPrefixLength.lean)

### The remaining fourth primes

Under the same support, order and interval hypotheses, Lean excludes **213 of the 394** possible fourth primes. For every one of the **181 remaining choices**, $v_u(t)\ge10$ and $v_x(t)=4$. The theorem begins with perfectness of $N$. Its conclusion applies to any choice of the other primes and exponents satisfying the hypotheses. [Perfect-number reduction](../OddPerfect/FiveThirdsGapReduction.lean) · [Exact candidate counts](../OddPerfect/FiveThirdsGapCounts.lean)

The residual balance requires 51 copies of 21491 from the relevant components. Bounding the other contributions forces $21491^{37}\mid\sigma(P^{34})$. Testing the 35 roots of $P^{35}\equiv1\pmod{21491^{37}}$ gives $P>10^{158}$. At $u$, prime-factor certificates for $\sigma(u^4)$ and $\sigma(u^6)$ exclude both short exponents. In rows where an output prime can belong to the support, two distinct outputs can force both $x$ and $y$ and violate their size or index bounds. This supplies the exponent floor used by the gap test. [Largest-prime proof](../OddPerfect/FiveThirdsRecurringLarge.lean) · [Divisor witnesses](../OddPerfect/FiveThirdsGapFloors.lean) · [Two-output cases](../OddPerfect/FiveThirdsGapPairFloors.lean)

To see how the gap excludes a choice, write $a/b$ in lowest terms for the remaining target after dividing by the limiting indices of $131,21491,29,251,5231,u$. The cleared difference $bxy-a(x-1)(y-1)$ is odd and divisible by three. Thus its absolute value is at least three. On 213 rows the exact component bounds put it strictly below three even when $v_x(t)=4$. On every remaining row the same contradiction follows if $v_x(t)\ge6$. Since the exponent is even and at least four, only four survives. [Integer gap](../OddPerfect/FiveThirdsGap.lean) · [Index bounds and row implication](../OddPerfect/FiveThirdsGapRows.lean)

**The first quartic exclusion.** At exponent four, $\sigma(x^4)=x^4+x^3+x^2+x+1=M y^k$ with $0\le k\le3$. For $u=5{,}794{,}133$, Lean verifies that every permissible cofactor and exponent fails the exact index bounds. This first quartic certificate brought the number of excluded choices to 214. The complete replay below covers the other 180. [Perfect-number implication](../OddPerfect/FiveThirdsQuarticReduction.lean) · [Certificate for the first fourth prime](../OddPerfect/FiveThirdsQuarticCertificates/First.lean) [Quartic factorization](../OddPerfect/FiveThirdsQuarticShape.lean) · [Completeness of the cofactor list](../OddPerfect/FiveThirdsQuarticProducts.lean) · [Endpoint checker](../OddPerfect/FiveThirdsQuarticCheck.lean) · [Exploratory replay](tools/five_thirds_exploratory_quartic.py)


### Complete exclusion of the recurring prefix

The [direct nonexistence theorem](../OddPerfect/FiveThirdsQuarticClosure.lean) proves that $5\cdot3^2\cdot13^2\cdot61^4t$ cannot be perfect if $t$ has exactly the nine prime divisors $131,21491,29,251,5231,u,x,y,P$, each $2\bmod3$, with $5231<u<x<y<P$, $u\ne21491$ and $5\cdot10^9\le x<25\cdot10^9$. All exponent bounds and all bounds on $y$ and $P$ used in the proof follow from those hypotheses. Other supports and intervals remain separate proof targets.

| Reason for exclusion | Fourth-prime choices |
| --- | ---: |
| The cleared index difference would have absolute value below three | 213 |
| Exponent four at $x$ is forced and every permitted factorization of $\sigma(x^4)$ fails | 181 |
| Fourth-prime choices remaining | **0** |

The first 25 quartic rows use the original grid. For the other 156, the gap test applied up to a certified threshold $T$ gives $T<y$. With $B=\max(L+1,T+1)$, the bounds $B\le y$ and $H(y)\le H(B)$ restrict both the grid and its possible cofactors. Lean checks the threshold and the recomputed rational parameters for each row. [Tighter interval proof](../OddPerfect/FiveThirdsQuarticTightBounds.lean) · [Tighter certificate and its hypotheses](../OddPerfect/FiveThirdsQuarticTightRow.lean)

For each quartic case, the proof checks the proposed split of the integer grid on both sides, using exact arithmetic. A separate theorem proves coverage of the allowed cofactor products. The final theorem checks that each certificate uses the coefficients and endpoints derived for its particular fourth prime, and that every surviving fourth prime has a certificate. Generate the split positions with `python3 research/tools/five_thirds_quartic_witnesses.py /tmp/five-thirds-witnesses`. The committed certificates are checked by the Lean kernel. [Cofactor coverage](../OddPerfect/FiveThirdsQuarticTableProof.lean) · [Checked grid intervals](../OddPerfect/FiveThirdsQuarticCrossing.lean) · [Numerical certificates](../OddPerfect/FiveThirdsQuarticCertificates) · [Witness generator](tools/five_thirds_quartic_witnesses.py)


## A research path with explicit success conditions

| Objective | What would count as a result |
|---|---|
| **1. Resolve the exact-four case.** At nine residual primes the third-largest is below 25 billion. The least-prime cases can be treated separately using the corresponding smaller ceilings. In the remaining interval $5\cdot10^9\le x<25\cdot10^9$, the least prime must be 29. The recurring triple $29,251,5231$ is excluded throughout this interval. Certify the remaining support enumeration and exclusions for the other triples before using them to eliminate the interval for every support. | To eliminate the whole exact-four branch, prove a forbidden prime, excessive valuation or excess index uniformly in the number of primes, or prove a descent giving a smaller solution of the same equation. |
| **2. Resolve $k=2$ at higher exponents.** Start at $E=52$. Factor blocks whose lengths divide $E+1$. Split by whether $5\mid E+1$, since $61\equiv1\bmod5$ and exactly one 5 is available. In particular $25\nmid E+1$. | A result uniform in the remaining unbounded lengths, or a termination proof for a certified search, is required. Once this and step 1 are complete, every $5/3$ witness has at least three prime factors $1\bmod3$. |
| **3. Remove the residue-count restriction.** For $k=3$ start with $3^2\parallel d$ and $13\mid d$. For $k\ge4$ use the full $3$-valuation identity. Extra output primes change the equation $G(p)=13^i61^j$. | Force a further residue prime outside *every finite proposed set*, or derive a uniform upper bound that meets a proven lower bound. A table for one fixed Mordell curve controls fixed coefficients. A proof handling variable output primes needs a further theorem. Completing this step and the preceding ones excludes Euler component $5^1$. |
| **4. Decide existence globally.** For construction, work backward from any positive solution of an exact cofactor equation. For nonexistence, range over every Euler prime and its admissible exponents in the general index test. | For a proposed example provide its complete prime factorization, primality certificates, and the exact equality $\prod_{p^e\parallel N}(1+p+\cdots+p^e)=2N$. One verified odd $N$ suffices. For nonexistence, establish an exhaustive argument or descent across all Euler components. Nielsen’s ceiling depends on the *total* prime count. A uniform bound on that count would need proof. [Nielsen](https://mathdept.byu.edu/~pace/BestBound_web.pdf) · [General equivalence](https://doi.org/10.2307/27642978) |

## Literature that can look more decisive than it is

- **Abundancy outlaws and quasi-friendly divisors.** Weiner’s test, Ryan’s extension and Holdener’s general equivalence explain the construction. At denominator 3 the question is whether 3 is a *quasi-friendly divisor*, since $(\sigma(3)+1)/3=5/3$. Holdener–Holdener classify denominators having multiple distinct prime factors under their coprimality hypothesis. Their prime-denominator conjecture would decide this case. Stanton–Holdener’s earlier table also lists $65/61$ as undetermined. [Weiner](https://doi.org/10.1080/0025570X.2000.11996860) · [Ryan](https://doi.org/10.1080/0025570X.2003.11953197) · [Stanton–Holdener, table](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf#page=15) · [Holdener–Holdener, §6](https://cs.uwaterloo.ca/journals/JIS/VOL23/Holdener/holdener4.pdf)
- **Deficient-perfect numbers and spoofs.** The same equation is $\sigma(d)=2d-d/3$, with proper divisor $d/3$ deleted. Classifications at three and four distinct prime factors do not reach the necessary nine. Exact prime bases are essential when testing a proposed example. Descartes’s spoof satisfies a formal product only if composite 22021 is treated as prime. [Tang–Feng](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/on-deficientperfect-numbers/146C6AF556E1D0D593F8FBDC786B9F00) · [Yang–Togbé](https://math.colgate.edu/~integers/x5/x5.pdf) · [BYU Computational Number Theory Group](https://arxiv.org/abs/2006.10697)
- **Index and Euler-prime theorems.** The index in Gallardo and Hirakawa is $J=\sigma(m^2)/q^\alpha$, a different quantity from $I(m^2)$. Here $J=d/3=3a^2$. Gallardo imposes $\alpha>1$ in the relevant exclusions. Hirakawa explicitly allows a prime times a square when $\alpha=1$. Bërdëllima’s journal paper forces $3\mid N$, $7\nmid N$ and $\alpha\equiv1,9\bmod12$ for Euler prime 5, compatible with $\alpha=1$. [Gallardo, Remark 3](https://math.colgate.edu/~integers/w58/w58.pdf#page=4) · [Hirakawa, Theorem 1.1](https://arxiv.org/abs/2309.17084) · [Bërdëllima, Propositions 1–2](https://doi.org/10.4171/EM/566)
- **Restricted exponents.** Ochem–Zelinsky’s 2026 preprint derives a striking divisibility by $3^{23,000,000,000}$ when exactly one ordinary exponent exceeds two. The two-large-exponent argument above shows why this cannot be transferred as a general bound on $5/3$ witnesses. [Ochem–Zelinsky](https://arxiv.org/abs/2607.19746) · [Fletcher–Nielsen–Ochem](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf)
- **A direct claim to settle $5/3$.** Bebita’s 2024 preprint explicitly claims an outlaw proof. Its Lemma 3 assumes the input $a$ is squarefree. On p. 10 the argument applies it to $a=H$ after deducing that $H$ is nonsquarefree. That invocation does not establish the conclusion. The project’s prior-art review also examines the earlier claim that the Euler prime is at least 13 and a proposed triperfect-number argument. [Bebita, Lemma 3 and §5.1](https://www.researchgate.net/publication/384406906_Finding_Math_Unicorns) · [Detailed claim comparisons](FIVE_THIRDS_PRIOR_ART.md#checking-claims-that-would-settle-the-question)

**Coverage and verification.** This review follows original articles, author-hosted tables, preprints, public computational claims and the project’s source files through the date above. Unindexed manuscripts and intermediate branches of historical computations limit conclusions about priority. The project’s prior-art audit records its searches and citation tracing. The negative-$b$ row was checked directly, the local arithmetic replay was run against all four hash-checked Cremona files, and the previously integrated Lean results passed the project build and axiom audit. The length exclusions and the factor-count argument have written proofs and runnable arithmetic checks. Two independent interval implementations agreed on exclusion of the four eight-prime cases. [Prior-art search record](FIVE_THIRDS_PRIOR_ART.md#search-scope-and-limits) · [Project claims and proof status](CLAIMS.md) · [Cremona’s original data](https://johncremona.github.io/ecdata/)

### A uniform quartic restriction in the 3221 branch

Suppose $3221σ(t)=3267t$ with $t>0$, and every component outside 3221 and a selected prime $h$ has exponent two. For a prime $r≡2$ modulo three at which 3221 is a quadratic nonresidue, the valuation of $σ(h^{v_h(t)})$ at $r$ is even. Such an $r$ cannot divide the divisor sum of the even power of 3221. The other square components cannot supply it either. When $v_h(t)=4$, any such prime dividing $1+h+h^2+h^3+h^4$ must divide it at least twice. At $r=101$, the four roots $36,84,87,95$ modulo 101 respectively lift to $1854,9780,3824,4943$ modulo $101^2$. Of their 404 lifts, these are the only four allowed by this test. This excludes 400 classes for every possible exponent at 3221. The other residue classes have no exclusion from this calculation. [Lean proof and root catalogs](../OddPerfect/FiveThirdsQuarticNonsquare.lean)

## Four prime fourth powers when 61 has exponent four

Suppose an odd perfect number has exact components $5^1,3^2,13^2,61^4$. **At least three further distinct primes have exponent four or higher.** Together with 61 this requires at least four distinct prime fourth powers. The theorem permits arbitrarily many primes in either residue class modulo three. Cohen used this starting configuration in 1978, and the project previously ruled out small supports under an additional restriction on residue classes. The scope here includes the configurations with additional primes one modulo three. [Lean count](../OddPerfect/FiveThirdsSixtyOneFourLarge.lean) · [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3)

The proof starts with $\sigma(61^4)=5\cdot131\cdot21491$. Also $\sigma(5)\sigma(13^2)=6\cdot183$ already contains both copies of three available in the full divisor sum. An additional prime one modulo three cannot occur at exponent two. Euler’s theorem therefore puts it at exponent at least four.

- If 21491 occurs exactly twice, its divisor sum $421\cdot1097113$ forces two distinct such primes. A third high exponent is at 131 itself, or at $17293=\sigma(131^2)$.
- If 21491 has higher exponent, it and one of 131 and 17293 already give two high exponents. The specified components supply just one copy of 21491. A prime square cannot supply it, since $21491≡2$ modulo three. Both 131 and 17293 are quadratic nonresidues modulo 21491, so neither can supply the missing 21491 at an even exponent. A third high component must do so.

This leaves the full family with at least three further high exponents open. The Ochem–Zelinsky preprint concerns candidates with exactly one even exponent greater than two overall. No priority claim is made for the count proved here. [Ochem and Zelinsky, Theorem 1](https://arxiv.org/abs/2607.19746)

When three divides $v_{21491}(N)+1$, the same prefix forces **at least four further prime fourth powers** outside 3, 5, 13 and 61. The divisor sum at 21491 has the factors 421 and 1097113 even when its exponent exceeds two. Both are one modulo three and must occur to higher exponent. One of 131 and 17293 also has higher exponent. A component other than 61 must supply another copy of 21491. If that component is 421 or 1097113, its length is divisible by seven and forces a further prime, respectively 7 or 43, to higher exponent. Otherwise the supplier itself gives a fourth distinct higher exponent. No upper limit on the support or on the exponent at 21491 enters this argument. [Length-class proof](../OddPerfect/FiveThirdsSixtyOneFourthLengthThree.lean)

## Five prime fourth powers for the full exact prefix

If an odd perfect number has exact components $5,3^2,13^2,61^4$, **at least four other distinct primes occur with exponent at least four**. Including 61, at least five different prime fourth powers divide the number. There is no hypothesis on the exponent at 21491, on the total number of prime factors, or on the number of primes in either residue class modulo three. The separate length-class theorem is used inside this proof. [Lean theorem](../OddPerfect/FiveThirdsThreeHighClosure.lean)

To see where the exclusion comes from, suppose there are at most three such additional primes. Write $u=N/(5\cdot3^2\cdot13^2\cdot61^4)$. Its abundancy $\sigma(u)/u$ must be $2950753/2815321$. The earlier forcing results leave exactly three high exponents in $u$. One is at 21491. A second is at 131, or at 17293 when 131 is squared. Call the last prime $h$. All other free components are squares $x^2$ with $x\ge29$ and $x\equiv2\pmod3$. The known square at 131, when present, is accounted for separately. [Support decomposition](../OddPerfect/FiveThirdsThreeHighShape.lean)

Every prime factor of $x^2+x+1$ is one modulo three. The available targets in this factorization are $13,61,h$ and possibly $17293$. Only one copy of 13 and three copies of 61 remain after accounting for the specified components. Thus at most four free squares contribute to either prime. Every other square has $x^2+x+1=h^c17293^d$. For each pair $(c,d)$ this increasing polynomial gives at most one positive base $x$.

For $x>10000$, the large primes can be bounded **all at once**. There are 24 pairs with $c<8$ and $d<3$. Outside this rectangle, $x+1>5^c130^d$ gives two convergent geometric sums. Including the four exceptional squares, Lean proves that the product of $x/(x-1)$ over the large free bases is at most $1000/997$. This accounts for every number and size of unexamined square components. If all free squares were large, even the upper bound for the known components with $h=29$ gives only $53888360135/51472693272$, strictly below the required index. [Uniform tail estimate](../OddPerfect/FiveThirdsSquareGridBound.lean)

A free square with base at most 10000 must therefore occur. The finite certificate checks its actual divisor sum. It allows 149 pairs $(h,x)$, with each $h$ determining just one possible small $x$. The table allows extra pairs by ignoring the available valuations at 13 and 61 and the lower bound on $h$. Applying the stricter conditions leaves 147 pairs in the independent calculation. Of the 149 rows, three already exceed the required index using lower bounds. Those pairs are $(19,2819),(37,47),(67,29)$. The first also fails $h\ge29$. For each of the other 146, allowing maximal high exponents and the entire large-square contribution still leaves the index too small. The largest of these upper bounds occurs at $(1723,41)$ and equals $5516549568800635/5321324239499268$. [Finite bounds](../OddPerfect/FiveThirdsThreeHighSmall.lean) · [Independent arithmetic replay](tools/five_thirds_three_high_grid.py)

Cohen treated the starting prime powers in 1978. Ochem and Zelinsky group square components by the factorization of their divisor sums and bound the remaining abundancy with geometric estimates in their study of one exceptional even exponent. The count here concerns the specified prefix, with all remaining exponents unrestricted. Priority of this exact conclusion is undetermined. [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3) · [Ochem and Zelinsky, §2](https://arxiv.org/pdf/2607.19746#page=4)

## Five prime fourth powers when the exponent at 61 varies

Suppose the exact exponents at 5, 3 and 13 in an odd perfect number are 1, 2 and 2. **If both 131 and 21491 divide the number, at least four primes outside 3, 5, 13 and 61 have exponent at least four.** The exponent at 61 is itself at least four. In particular five different prime fourth powers are required whenever $5\mid E+1$ for $E=v_{61}(N)$. Indeed $\sigma(61^4)=5\cdot131\cdot21491$ then divides $\sigma(61^E)$. This covers, for example, $E=4,34,54$. Other established restrictions may rule out individual exponents. [Full theorem and length corollary](../OddPerfect/FiveThirdsVariableClosure.lean) · [Divisibility proof](../OddPerfect/FiveThirdsVariablePrefix.lean)

Removing the four known components leaves a factor whose abundancy lies in $(3900/3721,2950753/2815321]$. Assume at most three additional high exponents. When 21491 is squared, its divisor sum forces 421 and 1097113 to high exponent, and either 131 or 17293 accounts for the third high exponent. When 21491 is high, at most one high prime remains after accounting for 21491 and one of 131 and 17293. The latter case allows that last prime to be absent. Only one residual square can send a factor to 13, since $\sigma(3^2)=13$ already supplies one copy. The number of copies of 61 available to the other squares can grow with $E$. [Support classification](../OddPerfect/FiveThirdsVariableShape.lean)

For every remaining prime square $x^2$, the factorization of $x^2+x+1$ supplies an exponent tuple. Each tuple can represent at most one $x$. For $x>10000$, use the smaller of $1/10000$ and the reciprocal of an integer product bounded above by $x$. Summing the resulting geometric series in three or four indices bounds the contribution of all large squares, including the case where arbitrarily many powers of 61 occur. The small-square catalogue then excludes all 149 pairs across the entire target interval. In the cases with no additional unnamed high prime, the same catalogue rules out every small free square outright. This proves the count for unbounded exponents and unbounded support. [Geometric estimate](../OddPerfect/FiveThirdsFiniteGeometric.lean) · [Finite comparisons](../OddPerfect/FiveThirdsVariableSmall.lean) · [Exact replay with the variable-61 option](tools/five_thirds_three_high_grid.py)

### Four prime fourth powers from the exact components at 5, 3 and 13

If an odd perfect number has exact components 5, 3² and 13², then at least four distinct prime fourth powers divide it. One is 61⁴ and at least three are at primes outside 3, 5, 13 and 61. This theorem covers every exponent at 61, including cases where one or both of 131 and 21491 are absent. When both are present the earlier bound of five still applies. [Headline theorem](../OddPerfect/FiveThirdsSparseFourHigh.lean) · [Result with both named factors](../OddPerfect/FiveThirdsVariableClosure.lean)

Assume that at most two primes outside the prefix occur to exponent four or greater. A divisor-sum component must supply 5. If 61 supplies it, its fifth cyclotomic block already forces the named factors. Otherwise a further prime p supplies 5 with exponent length divisible by five. The residual abundancy interval bounds both p and the other high prime below 78,400. This step handles an arbitrary number of exact squares by bounding their combined abundancy and counting separately the square sums that can contain 13. It also excludes cases having fewer than two further high primes. [Structural reduction](../OddPerfect/FiveThirdsSparseClosure.lean) · [Square-product bounds](../OddPerfect/FiveThirdsSparseBounds.lean)

There are 1,913 remaining prime suppliers. In 1,519 cases one prime factor of the fifth block suffices to contradict the other high prime's required support. In 394 cases two prime factors give incompatible requirements. The kernel checks primality and divisibility as well as coverage of the candidate range. The largest fifth-block witness prime is 6,958,300,016,148,633,601. [Finite certificate](../OddPerfect/FiveThirdsSparseSupplierCertificate.lean) · [Exact computational replay](tools/five_thirds_two_high_suppliers.py)

### Three prime fourth powers with only 5 and 3² fixed

Let N be odd and perfect with exact components 5 and 3². At least three distinct prime fourth powers divide N, with no restriction on the exponent at 13. Equivalently, if 5 is exact and at most two prime fourth powers divide N, then 3⁴ divides N. The proof determines the exponent at 13 only as needed. The divisor sum of 3² forces 13 to occur. At exact exponent two the preceding theorem already gives four fourth powers. [Theorem and corollary](../OddPerfect/FiveThirdsHigherThirteenClosure.lean)

At an exponent of at least four on 13, suppose at most two prime fourth powers divide N. There must be another high prime p supplying 5 and a unique squared prime r congruent to one modulo three. These three primes are all the primes congruent to one modulo three dividing N. The prime p is one modulo 15, and p divides G(r)=r²+r+1. This last condition uses the previously verified classification of G(r)=3·13ᵃ. The exponent of r allows at most two inert squares to send a factor to r. For every other inert square x² outside the prefix, G(x) has the form 13ᵃpᵇ. [Structural split](../OddPerfect/FiveThirdsHigherThirteenSplit.lean) · [Divisor-sum and index conditions](../OddPerfect/FiveThirdsHigherThirteenShape.lean)

The remaining factors must have abundancy above 180/169. The Lean proof bounds the geometric sum over all exponent pairs and removes five impossible values of G(x) in the column b=0. If p≥2500, r>200 and every exceptional x exceeds 200, the residual abundancy falls below that target, regardless of the number or size of the square factors. The other cases leave 43 small p and three larger possibilities. Each of the 46 has a certified fifth-block prime factor that either forces r directly or forces it through a second square sum. In every case p fails to divide G(r). The finite calculation also checks that its candidates cover the three possible ways to escape the abundancy bound. [Uniform bound](../OddPerfect/FiveThirdsHigherThirteenBounds.lean) · [Finite certificate](../OddPerfect/FiveThirdsHigherThirteenFinite.lean) · [Exact arithmetic and construction controls](tools/five_thirds_higher_thirteen.py)

### Which prime can accompany 3 in the two-fourth-power case?

There is now a restriction on every positive integer d satisfying 3σ(d)=5d. Count the prime divisors q that are one modulo three for which the following test returns two. Add one to the exponent of q, divide out every factor of three and take the remainder modulo three. The count must be odd. Thus some such q has exponent at least four, and its exponent length has a prime divisor at least five congruent to two modulo three. The conclusion uses no bound on the number of prime factors. [Parity theorem](../OddPerfect/FiveThirdsUnitLengths.lean)

For q congruent to one modulo three, each length-three geometric block has three-free quotient one modulo three. This gives the residue of the three-free part of σ(qᵉ) from the three-free part of e+1. All other primes in the odd square d give positive unit one. Since the three-free part of d is a square and the right side of the balance is 5d, the product of the units of the divisor sums is two. This explains why an odd number of the indicated lengths is necessary. The local unit identity is a specialization of Sun’s Lemma 2.2. Published prime-power formulas also give the valuation itself. [Sun, Lemma 2.2](https://doi.org/10.4064/aa148-1-5) · [Amdeberhan et al., Theorem 1.2](https://arxiv.org/pdf/2007.03088#page=2)

An odd perfect N divisible by 165 has exact 5 and exponents at least four at 3 and 11. The 3-component can supply at most two copies of 11. A third would force an exponent length divisible by 55 via the order of 3 modulo 1331. Then 23 would divide N, and the fixed components would already be abundant. Every square sum x²+x+1 is coprime to 11, so a further prime of exponent at least four actually supplies 11. The initial restriction on 5 is Zelinsky's Lemma 11. [Supplier and fourth-power count](../OddPerfect/FiveThirdsOneSixtyFive.lean) · [Zelinsky](https://math.colgate.edu/~integers/z59/z59.pdf#page=15)

Taken together, the results give a description of every remaining odd perfect number with exact 5 and at most two prime fourth powers. Its high primes must be 3 and a prime p congruent to one modulo 15. The length at p is divisible by five and has three-free part two modulo three. Eleven cannot divide N, and five cannot divide the exponent length at three. All other prime factors except 5 occur exactly squared. This leaves two unbounded exponents, an unbounded supplier and an unbounded set of ordinary square components. [Combined statement](../OddPerfect/FiveThirdsTwoHighRemaining.lean)

### Fourth powers when 13 or 61 divides the number

Suppose an odd perfect number has exact Euler component 5. If either 13 or 61 divides it, at least three distinct primes divide it to the fourth power. At supplier 61 a chain of forced primes ends at 7. For every other supplier, the presence of either 13 or 61 forces exact squares at 13, 61, 97 and 3169 under a cap of two fourth powers. Their divisor sums and σ(5) force at least 3⁶. The divisor 5·3⁶·13²·61²·97² already has index 6927434/3461445, greater than two. [Formal proof](../OddPerfect/FiveThirdsSupplierChainShape.lean)

Under that same cap, each of the 152 primes p≤10000 congruent to one modulo 15 is impossible. A prime factor of the fifth cyclotomic block at p leads by successive square divisor sums to 7 or 11. Each intermediate base is certified prime and differs from 3, 5 and the proposed supplier. At p=9721 the path is 1786152132336241, 1063446479949767456098938115441, 453289, 7. For unbounded p, every prime q congruent to 11 or 16 modulo 35 is forbidden as a factor of its fifth block. This last implication tests a specified q and does not guarantee that any such q exists for a given p. [Finite certificates](../OddPerfect/FiveThirdsSupplierChains.lean) · [Consolidated theorem](../OddPerfect/FiveThirdsSupplierChainClosure.lean)

### A deficient candidate within five trillionths of the target

Take d=3²⁶²·pᶠ·T with p=23096225552401. The cofactor T is a product of 253 distinct prime squares between 1009 and 4805821. The construction specifies its bases in increasing order and chooses f by a modular inverse. Exactly two primes in 5d have exponent at least four. Integer arithmetic gives

$$0<5/3-\sigma(d)/d<5/10^{12}.$$

The values of 3σ(d) and 5d agree modulo 1831830=2·3·5·7·11·13·61. Both sides have exact valuation 262 at 3 and 1 at 5. At the prime p itself, however, the left side is 11003552815993 modulo p and the right side is zero. Thus this candidate fails the original equation despite its small relative deficit and the agreement at all seven chosen primes. The replay computes rational upper and lower bounds for the index and evaluates the geometric sum modulo p directly. This is an exact numerical example. [Construction and checks](tools/five_thirds_near_index.py)

The exclusions at 7, 11, 13 and 61 can also be propagated through both possible exponents at every prime up to ten million. When a prime disappears entirely, discard ordinary square bases whose square sum it divides, and candidate high bases whose fifth block it divides. At the fixed point, 81,606 square bases remain within this window. The first 7,168, ending at 655121, have a reciprocal sum at least 115703341/1000000000. Their square-index product already exceeds 135/121. This is even larger than the maximum possible residual target, since the index of 5·3⁴ alone is (6/5)(121/81). A ceiling based on multiplying all these survivors fails even if the tail above ten million contributes nothing. It remains possible to exclude them with larger intermediate primes or to prove that individually permitted primes cannot occur together. [Exact sieve replay](tools/five_thirds_square_sieve.py) · [Proposed factor chains](IDEAS.md#testing-both-possible-exponents-at-a-forced-prime)

### Why the two-fourth-power case needs 161 distinct primes

In the case of exact 5 and at most two distinct prime fourth powers, every prime divisor other than 3 and 5 exceeds 1000. The prime factors of the exponent length at 3 all exceed 97. A graph with 263 primes checks both possible roles wherever the forced prime could itself be the high supplier. At 71, for example, a square forces 5113 and then 8715961. A square at 8715961 forces 7 immediately. A higher exponent there forces 162433359941 and then 3433, 43, 631, 433, 37 and 7. Both branches are contradictory. [Verified graph](../OddPerfect/FiveThirdsForkCertificate.lean)

The other square components must together have index above 1111/1000, even at an arbitrarily large supplier. The 157 smallest eligible primes exceed 1000 and end at 2153. Even the product of their limiting indices q/(q−1) is below 1111/1000. Hence at least 158 additional prime squares are necessary alongside 3, 5 and the supplier. In particular, every odd perfect number with exact 5 and at most 160 distinct prime factors has at least three distinct prime fourth powers. The size of the support is unrestricted in the original conjecture. [Index calculation](../OddPerfect/FiveThirdsResidualRank.lean) · [Consolidated theorem](../OddPerfect/FiveThirdsForkClosure.lean)

### Local balance at any precision, arbitrarily close to five-thirds

The small deficit in the explicit numerical candidate can be made arbitrarily small. For every fixed M and accuracy ε, an odd square d has 5/3−ε<σ(d)/d<5/3 and 3σ(d)≡5d modulo M, even with exactly two high primes and the exact valuations demanded at 3 and 5. The candidate may change as M and ε change. Multiplying by five gives deficient odd integers of exact Euler component 5 approaching perfect abundancy. The unrestricted odd approximation was explicit in Laatsch's 1986 paper. The element of interest for the five-thirds problem is the simultaneous retention of its prescribed component and local conditions. [Formal theorem](../OddPerfect/FiveThirdsNearIndex.lean) · [Construction](NO_GO.md#16-arbitrary-closeness-to-five-thirds-with-local-balance) · [Historical comparison](FIVE_THIRDS_PRIOR_ART.md#odd-numbers-with-abundancy-arbitrarily-close-to-two)

### A finite decision for each exponent of three

Consider odd perfect N with 5 exactly once and at most two primes whose fourth powers divide N. Write E=v₃(N), let p be the other high prime, and set A=σ(3ᴱ). An odd-multiplicity prime q≠5 congruent to 2 modulo 3 in the fifth block of p leads to a simple factor t of A that is 11 modulo 12 and absent from vₚ(N)+1. Distinct starting primes need distinct terminal factors. For example, if every inert valuation in A is even, a single such q excludes p for this E. [Ascending chains and parity](../OddPerfect/FiveThirdsInertClosure.lean)

Let k be the number of ordinary square bases congruent to one modulo three. There are at most E−1 of them. At most 2k inert square bases send their divisor sum to an ordinary split prime, since each such recipient occurs twice. Every remaining inert square base x satisfies x²+x+1=pʲ, with at most one x per j. For j≥2 the exact incoming multiplicity at x and the ascending chains give x≤A. Comparing powers gives j≤⌊E/4⌋. Altogether ω(N)≤3E+⌊E/4⌋. The effective Dickson bound on N now gives a finite decision for every fixed E even with the other prime bases and exponents unspecified. Its direct enumeration is impractically large. [Pure powers](../OddPerfect/FiveThirdsPureSquareBound.lean) · [Counting](../OddPerfect/FiveThirdsFixedRank.lean) · [Finite test](../OddPerfect/FiveThirdsFixedExponentClosure.lean)

For E=100 the test is provably false. In fact every E with 101 dividing E+1 is excluded. The prime Q=50316775668019759306202964023 divides (3¹⁰¹−1)/2, forcing Q to divide N. Its residue 8 modulo 15 forces it to occur exactly twice. Since Q≡160 modulo 277, its square-component divisor sum is divisible by 277, which has already been excluded. The same divisibility holds for any multiple of the length 101. The lower bound of 101 on prime length factors, together with this exclusion, moves the smallest length still allowed by these two theorems to 103. [Certified exclusion](../OddPerfect/FiveThirdsLength101.lean) · [Published factors, table 3−](https://homes.cerias.purdue.edu/~ssw/cun/third/pmain901)

### What one modulus decides at lengths divisible by 101

Put Q=50316775668019759306202964023 and M=7·277·Q. Consider a positive square d satisfying 3σ(d)≡5d modulo M. Suppose 101 divides v₃(d)+1, and only 3 and a number p≡1 modulo 15 can be bases of prime fourth powers in d. No perfectness assumption is needed. Reduction modulo Q forces Q into d. Its exponent has to be two, and its divisor sum is divisible by 277. The same reasoning at 277 forces 7. Every such d therefore has the divisor D=3¹⁰⁰·7²·277²·Q². The smallest possible index is exactly σ(D)/D≈1.75121997084, attained at D itself when p is optional. In particular every accepted index exceeds 7/4, more than 1/12 above 5/3. Compare the earlier approximation theorem, whose exponent at three was free to vary. [Minimum, divisors and witness](../OddPerfect/FiveThirdsLength101Gap.lean)

A stronger numerical control requires two actual high primes and tests the balance to an extra digit at 3 and 5. Choose p=11491, L=65·3⁹⁷ and d=D·p^(L−1). Direct integer arithmetic gives 3σ(d)≡5d modulo 25·3¹⁰¹·M. Since d has v₃(d)=100 and v₅(d)=0, this also gives v₃(σ(d))=99 and v₅(σ(d))=1. This explicit control is a modular calculation. The sharp-minimum theorem above was independently checked in Lean. Reproduce the control without expanding d:

```python
q = 50316775668019759306202964023
p = 11491
length = 65 * 3**97
base = 3**100 * 7**2 * 277**2 * q**2
sigma_base = ((3**101 - 1) // 2) * 57 * (277**2 + 277 + 1) * (q**2 + q + 1)
m = 25 * 3**101 * 7 * 277 * q
sigma_high = (pow(p, length, (p - 1) * m) - 1) // (p - 1)
assert (3 * sigma_base * sigma_high - 5 * base * pow(p, length - 1, m)) % m == 0
```

### Prime repunits across infinitely many length classes

If l divides E+1, the base-three repunit R=(3ˡ−1)/2 divides σ(3ᴱ). When R is prime, it must occur either as the second high prime or as a square. The square and fifth-block outputs force a forbidden prime in seven of the sixteen length classes coprime to 60. Three other classes force the repunit to equal the same unique high prime; two different such lengths cannot both divide E+1. The seven excluded residues are 11, 17, 23, 29, 43, 47 and 59. The three forced residues are 13, 41 and 53. This uses the periodicity of the geometric sums modulo a fixed modulus. A composite R need not have the divisor sum of a square prime: at l=43, the polynomial value R²+R+1 is divisible by 61 while σ(R²) is 48 modulo 61. The prime R₁₀₃ gives an actual contradiction for all lengths divisible by 103, including the fixed exponent E=102. [Periodic proof and primality certificate](../OddPerfect/FiveThirdsPeriodicRepunits.lean)

### How many ordinary square components supply three?

Let k count the ordinary prime squares with base one modulo three. In the exact-five branch with at most two high primes, let p be the high prime besides three, E=v₃(N), and v=v₃(vₚ(N)+1). The exact balance at three gives E=1+k+v. For each 1≤i≤v, the supplier length has the two divisors 3ⁱ and 5·3ⁱ. Each determines a distinct prime where p has that multiplicative order. All these primes are ordinary split squares. Thus 2v≤k. The checked E≥106 forces k≥70. Bounding k now bounds E linearly, so a finite decision covers every candidate with a given cap on k. [Order proof and finite decision](../OddPerfect/FiveThirdsSplitOrders.lean)

The previously calculated near-five-thirds example with E=262 and k=131 fails the order count, since it has v=130. Deficient examples can also be made with v=0 and k=E−1, passing any finite collection of prescribed balance congruences and lying arbitrarily close to 5/3 from below. Choose exactly E−1 sufficiently large primes in a progression congruent to one; each contributes one factor of three. The high prime supplies the required factor of five. Further square bases congruent to minus one preserve these valuations and tune the index. The exponent E may change with the requested modulus and cutoff. [Verified construction](../OddPerfect/FiveThirdsSplitNear.lean) · [Earlier numerical control](tools/five_thirds_near_index.py)

### Excluding bounded surplus even at arbitrarily high exponents

Suppose N is odd and perfect, the exponent of 5 is one, and at most two primes occur to exponent four or greater. Write p for the other high prime besides 3, E for the exponent of 3 and v for the exponent of 3 in the length vₚ(N)+1. Let k count the remaining prime squares whose bases are one modulo three. Then k≥2v+571. Since E=1+k+v, E≥572. Independently, at least 1,252 ordinary square primes are required in addition to 3, 5 and p. This excludes the entire E=540 case, even with unbounded p and unbounded supplier exponent. [Verified conclusions](../OddPerfect/FiveThirdsSurplusClosure.lean)

Each of the 2v distinct order targets already receives one factor from the high supplier and can receive at most one more ordinary square contribution. If k≤2v+h, all but at most 2h+28 ordinary sources can be assigned injectively to six sequences whose prime sizes grow geometrically. Their total reciprocal sum is below 1/600. Any ordinary prime x is greater than 1,000, and its square sum x²+x+1 cannot have a prime divisor from 7 through 1,000. The first 1,168 eligible inputs, together with the geometric tail, cannot supply the required ordinary index of 1111/1000. The first 1,251 eligible inputs cannot supply it on their own. Both comparisons use integers in the Lean kernel. [Cover of the sources](../OddPerfect/FiveThirdsSurplusCover.lean) · [Exhaustive input sieve](../OddPerfect/FiveThirdsSurplusEligible.lean) · [Index comparisons](../OddPerfect/FiveThirdsSurplusSieve.lean)

There is a second, infinite sieve. Each prime in six reduced classes modulo 105 is excluded from N, and also from x(x²+x+1) at every ordinary prime x. The branch would have a common finite set of possible least ordinary factors if the reciprocals of all primes passing this sieve have convergent sum. This implication and the finite Brun inequality are verified. The analytic estimate that would discharge the hypothesis is a separate paper argument. [Congruence exclusions](../OddPerfect/FiveThirdsSieveAvoidance.lean) · [Conditional finite set](../OddPerfect/FiveThirdsOrdinaryHitting.lean) · [Analytic argument and literature](IDEAS.md#from-a-convergent-reciprocal-sum-to-finitely-many-possible-least-ordinary-bases)

### A common bounded interval for 1,252 ordinary primes

The reciprocal sieve from the preceding section now converges in Lean. Consequently one finite interval (1000,B] contains at least 1,252 distinct prime divisors of exponent exactly two for every odd perfect number in the exact-five, two-high branch. The same B works across all choices of the exponent of 3, the high supplier, and its exponent. The branch still permits unbounded exponents. [Uniform interval theorem](../OddPerfect/FiveThirdsBrunConvergence.lean)

The six selected prime progressions each exclude two nonzero roots in addition to zero. The prime number theorem in progressions gives total harmonic weight with leading coefficient 5/4. A finite Brun sieve bounds the count of surviving primes in dyadic intervals. Summing these bounds makes the tail reciprocal mass arbitrarily small. Meanwhile even the largest square-index product obtainable from 1,251 eligible primes falls strictly below the amount required of the ordinary factors. Choosing the tail smaller than this gap proves the result. The formal proof gives the existence of B. An explicit numerical cutoff would require a separate quantitative estimate. [Prime progressions](../OddPerfect/FiveThirdsBrunPrimeCounts.lean) · [Finite sieve](../OddPerfect/FiveThirdsBrunFiniteBound.lean) · [Comparison with 1,251 primes](../OddPerfect/FiveThirdsOrdinaryCore.lean)

Earlier published sieve bounds include results on the least prime factor. Every candidate here already has prime factor 3. The present interval concerns ordinary prime squares disjoint from 3, 5 and the supplier. [Yamada, Theorem 1.1](https://arxiv.org/pdf/math/0511410) · [Fletcher–Nielsen–Ochem, §3](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf#page=4)

### A uniform bound on the contribution from large prime factors

For every positive tolerance ε, one cutoff B works for every perfect number N. Among its prime divisors x>B, take those for which vₓ(N)+1 is a multiple of three. Their reciprocal sum is below ε, and their prime powers have combined abundancy less than 1+ε for a suitable common cutoff. This includes every exact-square prime factor. There is no condition on how many other primes divide N. [Two uniform tail theorems](../OddPerfect/PerfectBrunTail.lean)

The full quadratic divisor sum x²+x+1 divides N for every selected x. In the sieve, omit all primes dividing N. The remaining moduli still exclude the specified roots. Each omitted local density factor costs at most six copies of 1+1/r, and the product of 1+1/r over prime divisors of a perfect number is at most two. The total loss is therefore at most 64 regardless of the number of omissions. This gives a common summable upper bound for the mass in successive intervals. [Arithmetic and counts](../OddPerfect/PerfectBrunComponents.lean) · [Product comparison](../OddPerfect/PerfectBrunOmissions.lean) · [Uniform summation](../OddPerfect/PerfectBrunUniformTail.lean)

The exact-five construction tests the force of the bound. Arbitrarily close deficient odd squares satisfy any prescribed finite collection of balance congruences while *all* their exponent-two prime divisors exceed B. Every perfect candidate with the same restriction on high exponents has at least 1,252 exponent-two divisors in the common interval. This proves that the interval detects arithmetic missed by finite balance tests and arbitrarily accurate abundancy approximations. [Construction and comparison](../OddPerfect/FiveThirdsBoundedCoreControls.lean)

### Bounding any fixed rank of square prime divisors

Fix nonnegative integers h and K. Among all odd perfect numbers with at most h prime exponents of four or more, there is one finite B(h,K) that bounds the Kth smallest exponent-two prime whenever that prime exists. The exponent of 3, the Euler component, and the total number of distinct prime factors may all vary. More generally, one can select any collection of prime components whose exponent lengths are divisible by three and bound the number outside that collection. [Fixed-rank theorem](../OddPerfect/PerfectBoundedRank.lean)

To see why a common cutoff exists, suppose fewer than K selected bases lie below a candidate cutoff. Keep those components and all the exceptional ones. Their combined abundancy is uniformly below two because this proper subproduct has at most h+K components. The remaining factors all lie in the uniform tail, so their combined abundancy can be made arbitrarily close to one. The two bounds contradict the exact product of two. The proper-subproduct estimate is a special case of Yamada’s published gap theorem and is separately proved in Lean. [Audited gap](../OddPerfect/PerfectBoundedHeadGap.lean) · [Yamada, Lemma 6.2](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=11)

This permits a different finite list of candidate primes for each chosen rank. It gives neither a final rank at which to stop nor a concrete value for B(h,K). An infinite family with increasingly many ordinary primes still requires an additional argument.

### How fixed Mordell curves enter the finiteness question

Fix h and k. Count at most h prime divisors of exponent four or higher and at most k prime divisors of exponent exactly two that are one modulo three. Lean proves that the set of odd perfect N meeting these restrictions is finite **assuming** that each fixed equation Y²+48c²=X³, with positive c, has bounded natural-number ordinates. The bound can depend on c in any way. A bound on the exponent of 3 also bounds k. Baker proved effective height bounds for fixed integral Mordell curves. The project’s theorem takes this classical fact as a hypothesis. [Lean reduction](../OddPerfect/PerfectMordellFiniteness.lean) · [Baker, 1968](https://doi.org/10.1098/RSTA.1968.0011)

For an ordinary square prime x, every output prime dividing x²+x+1 belongs to a set of at most h+k+2 primes. For any **fixed** output set T, write x²+x+1=cy³ with each exponent in c at most two. Now (X,Y)=(4cy,4c(2x+1)) lies on the indicated Mordell curve. There are finitely many choices of c for T. A finite set of possible x follows from the individual ordinate bounds. [Change of variables](../OddPerfect/PerfectMordellSmooth.lean)

The earlier rank theorem turns this information into a bound across *varying* output sets. Start with no assigned outputs. If a candidate has more square inputs than can be accounted for by the assigned outputs, one of its first few square inputs must introduce another prime. A common bound on that input gives finitely many choices of the next output. The maximum depth is h+k+2, giving a bound on the number of square inputs. Dickson’s theorem then bounds N. The conclusion allows the finite family to be empty or nonempty. An earlier route uses a uniform Thue–Mahler bound to reach the same finiteness conclusion on paper. [Finite branching](../OddPerfect/PerfectOutputTree.lean) · [Earlier reduction](../OddPerfect/PerfectSmoothSquareRank.lean) · [Evertse, Theorem 6](https://ir.cwi.nl/pub/2463/2463D.pdf#page=14)

### One fixed curve over varying number fields

There is another verified reduction for the family with at most h prime fourth powers and at most k exact-square primes one modulo three. If this family were infinite, there would be **one number field** over which V²=4U⁵−3 has infinitely many points. This conclusion and its equivalent finiteness implication are both checked in Lean. Producing an enumeration or excluding all members of the restricted family would require more than finiteness. [Checked implications](../OddPerfect/PerfectQuinticFiniteness.lean)

For each finite output set T, form a number field by adjoining fifth roots of its members to the rationals. If every prime divisor of x²+x+1 lies in T, the factorization supplies a fifth root z of that integer in the field. Then (z,2x+1) lies on the fixed curve. Its second coordinate determines the original x. The same field works for every such x at T. [Number field and arithmetic map](../OddPerfect/PerfectQuinticRoots.lean)

On paper the smooth projective model has genus two, so Faltings applies. In the pinned environment the verified pieces include the two affine charts, their overlap on field-valued points, the nonvanishing gradients, and the two independent Laurent coefficients in the overlap quotient. The missing formal step is to identify these calculations with the projective curve, its rational sections and its cohomology in a compatible environment. The public Lean Faltings theorem uses different Lean and Mathlib revisions. [Coordinates](../OddPerfect/PerfectQuinticCharts.lean) · [Laurent calculation](../OddPerfect/PerfectQuinticCech.lean) · [Polynomial restriction maps](../OddPerfect/PerfectQuinticRestrictions.lean) · [Public Faltings theorem](https://github.com/AxiomMath/Mordell/blob/82a30cb7857f6e3cfdb1be91f5533c0ccb57d493/Mordell/MordellConjecture/Curve.lean)

### An infinite bounded-exception family must reuse a fixed prime to unbounded powers

Call a prime selected when its exponent plus one is divisible by three. This includes exponents 2, 8 and 14, and the definition applies to the Euler prime as well. Fix a bound on the number of other prime divisors. In any infinite set of odd perfect numbers of this form there exists one prime r, either three or one modulo three, for which the exponents of r are unbounded. With a separate bound on the number of selected primes one modulo three, a fixed r one modulo three must work even if the exponent of three varies without bound. In particular the first conclusion applies to any family with a bounded number of prime fourth powers. It concerns infinite sets of distinct numbers. It does not rule out one isolated odd perfect number. [Lean statements](../OddPerfect/PerfectLengthFiniteness.lean)

Every selected component at x sends x²+x+1 into the divisor sum and supplies a prime one modulo three. If U is a finite set of such recipients, at most the sum of their exponents many distinct selected components can send all their split outputs into U. This remains true when the supplying components vary from one candidate to another. If each fixed recipient had a bounded exponent across the family, then the first one more than that total capacity must introduce another recipient. The bounded-rank theorem gives a finite list of choices at each step. The number of recipient positions bounds the depth of the resulting tree. The final bound on the number of prime factors allows Dickson’s finiteness theorem to apply. [Valuation count](../OddPerfect/PerfectLengthCapacity.lean) · [Finite branching](../OddPerfect/PerfectOutputTree.lean)

The conditional Diophantine result now uses this full exponent-length class. Its geometric version is phrased directly in terms of sections of the glued scheme over each specified number field. Lean verifies the two affine opens, their scheme-theoretic intersection, separatedness over the ground field, the rank-two cokernel of their ring restrictions, and the injection from coordinate solutions into rational sections. The remaining geometric work includes smoothness, projectivity, geometric integrality and identification of the computed cokernel with the genus in the external Faltings theorem. [Scheme and overlap](../OddPerfect/PerfectQuinticScheme.lean) · [Full algebraic cokernel](../OddPerfect/PerfectQuinticFullCokernel.lean) · [Reduction to sections](../OddPerfect/PerfectQuinticSections.lean)

### Local solvability with a single fixed core

Let C>1 remain fixed and let U range over products of distinct prime squares coprime to C, including the empty product. If for each positive M there exists an odd CU satisfying σ(CU)≡2CU modulo M, then there exists an actual odd perfect completion of C. The converse holds by using that completion for every M. More precisely, for each core one positive modulus forces every passing candidate to contain a perfect completion as a divisor obtained by retaining complete prime squares. Choosing C to consist of precisely the components whose exponents differ from two gives an equivalence for the full existence question. The final quantifier over possible cores remains unbounded. [Local-to-global theorem](../OddPerfect/PerfectSquareLocalModulus.lean)

The proof first chooses a prime whose valuation in σ(s) exceeds its valuation in 2s at the forced prefix s. Such a prime exists whenever s>1 and s is imperfect, since σ(s)>s and every proper divisor of 2s is at most s. A congruence test forces a new full square at that prime or gives a contradiction. Each forced prime two modulo three was already a divisor of σ(C), and each forced prime one modulo three uses a factor of three in the divisor sum. A fixed power-of-three congruence bounds the latter count. The finite induction ends at a contradiction or an actual perfect prefix. This accounts for abundant, perfect and deficient candidates in the same test.

For C=5 a modulus is 21,411=27·13·61. A passing candidate must contain 3², then 13², then 61². Its divisor sum then has at least three factors of three from the components at 5, 13, and 61, contradicting its residue modulo 27. Lean proves this numerical modulus even when exponents at primes outside the chain are unrestricted. The reproducible tool also gives C=7 as a parity control: 28=7·2² is an even perfect completion, whereas modulus 4 excludes odd completions of 7. [Numerical Lean certificate](../OddPerfect/PerfectSquareLocalFive.lean) · [Compute a modulus with the local-modulus option](tools/square_completion.py)

### An unconditional family with exponents 2, 8, 26 and higher

Write N=CU with C and U coprime. Suppose every prime exponent in U has the form 3ᵃ−1. If C is fixed and divisible by three, only finitely many such N are odd perfect. This holds with unrestricted exponents and numbers of primes in U. More generally C can vary if three quantities stay bounded: the number of prime factors of C, the number of prime divisors of σ(C) that are two modulo three, and the exponent of three in N. Both finiteness statements are unconditional in the pinned Lean project. [Rank and finiteness](../OddPerfect/PerfectLengthRemainder.lean)

Removing the entire power of three from each component length preserves each inert prime valuation of the divisor sum, because the removed factors are quadratic cyclotomic values. Thus an inert prime in the pure-length tail must come from σ(C). Each tail prime one modulo three contributes to the exponent of three. This gives a bound on the number of distinct prime factors of the whole candidate and hence Dickson finiteness. The unrestricted odd perfect number problem still allows arbitrarily many inert outputs from the other component lengths. [Cyclotomic antecedents in McDaniel and Hagis, §2](https://www.fq.math.ca/Scanned/13-1/mcdaniel.pdf#page=1)

### Which fixed-core tests transfer, and which can be evaded

An odd core C and its divisor sum determine two residues at a modulus M. Correcting a tail prime that collides with a different core only requires replacing primes coprime to M. Dirichlet supplies fresh primes with the same residue. Thus odd square-tail solvability depends only on the residue pair, and persists if a common unit multiplies both coordinates. One failed test can eliminate every core in a whole residue class. [Residue transfer](../OddPerfect/PerfectSquareResidueTransfer.lean)

There is also a limitation in the opposite direction. Fix any finite list of tests, cutoff and desired accuracy. The exact-five construction produces a core 5·3ᵉ·pᶠ whose square-tail candidate passes all the tests, as well as every modulus up to the cutoff. The square cofactor has abundancy below 5/3 within the desired accuracy, and supplies e−1 split square primes. For this very core another prime r occurs exactly once in the divisor sum and does not divide the core. It is two modulo three, so a tail with prime exponents 3ᵃ−1 supplies no additional r. The candidate has exponent zero or at least two at r, making the perfectness congruence impossible modulo r². Modulo r itself, the tail r² gives a solution. Hence the fixed-core local-to-global test has no uniform cutoff even in this two-high family. [Construction and no-cutoff theorem](../OddPerfect/FiveThirdsFreshRejection.lean) · [Unbounded lengths at a fixed core divisible by three](../OddPerfect/PerfectLengthLocalModulus.lean)

For an arbitrary odd canonical core, one extra prime fourth power, chosen arbitrarily large, suffices to preserve both observed residues yet preclude every coprime tail of three-power lengths. For example take C=5·3⁸·61¹⁴ and append 10079⁴. Before and after, the residues modulo 840 are (285,570). The empty tail therefore passes every positive modulus through eight. For the enlarged core D, the residues of σ(D) and 2D modulo 121 are 22 and 95. The single factor of eleven in σ(D) excludes even tails with unbounded three-power lengths. The extra fourth power changes the count of high components; the two-high construction keeps that count fixed. [General quartic construction](../OddPerfect/PerfectNeutralQuartic.lean) · [Reproduce the numerical controls](tools/square_residue_test.py)

Take the neighborhoods of an odd canonical core to be these pairs of residue conditions. The cores admitting perfect square completions form a closed, nowhere-dense set in this topology. Its nonemptiness is exactly the original conjecture’s existence question. The set of cores with perfect completions by three-power lengths is also nowhere dense. A cap on the number of prime factors changes the neighborhoods: among cores D with at most as many prime factors as C, congruence to C modulo C² already forces equality. [Topology and existence](../OddPerfect/PerfectCoreTopology.lean) · [Isolation at bounded rank](../OddPerfect/PerfectCoreIsolation.lean)

On the geometric route, the standard projective-line charts now identify the target of the finite morphism with the homogeneous projective line over the field. This proves properness of the actual glued quintic. Applying the external Faltings theorem still requires the outstanding smoothness, geometric integrality, genus and interface steps. [Properness](../OddPerfect/PerfectQuinticProper.lean)

A rejecting modulus must share a prime factor with 6Cσ(C). For every positive M coprime to this product, one odd square tail passes the perfectness congruence even when its prime bases must exceed an arbitrary bound. The proof first realizes every unit index modulo M as a product of normalized square divisor sums, then chooses actual distinct primes in the required classes. Sharing a prime with 6Cσ(C) is a necessary condition. Some such moduli still pass, and other prime factors of the same modulus can detect consequences of a forced square. [Which moduli always pass](../OddPerfect/PerfectSquareFreeModulus.lean) · [Units over prime powers and composite moduli](../OddPerfect/PerfectSquareUnitImage.lean)
