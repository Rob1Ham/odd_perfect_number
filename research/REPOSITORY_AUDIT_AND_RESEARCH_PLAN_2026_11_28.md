# Odd perfect numbers — repository audit and research plan

28 November 2026 · Public proof baseline `02fd02a` (`audit-20261128-three-questions`)

**The repository proves substantial restrictions on an odd perfect number. Both cases that would decide nonexistence remain open.** My first research choice is the exact abundancy equation for Euler component 5. A positive solution reconstructs an odd perfect number. An impossibility proof with arbitrary remaining prime factors removes a precisely specified family. My second choice is the coprime case at Euler exponent one, where a prime intermediate quotient gives two short exclusions below. For higher Euler exponents, I would use the component $293^5$ to test any proposed general argument against exact integers.

## What was verified

The target uses Mathlib's definition of a perfect natural number. The file proves the equivalence between nonexistence and every perfect number being even. The library leaves the equivalent statements open. The handoff also mentions a private proof checked elsewhere. That report supplies neither the final declaration nor its dependencies here. If those sources become available, independently rebuilding the exact final theorem takes precedence over the discovery program below. [Target](../OddPerfect/Question.lean) · [Handoff](RESOLUTION_HANDOFF.md)

| Check | Outcome and scope |
| --- | --- |
| Main project | The incremental `lake build` passed on Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Running `lake lean research/Audit.lean` checked **10,223 named theorems and 61,869 project declarations**. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. This was a replay using existing build caches. [Audit implementation](Audit.lean) |
| Coverage | At the tagged baseline, 951 local modules were reachable from the umbrella and 530 were outside it. Across the 1,481 files, 966 were certificate chunks. The registry check passed for 60 headline claims. The strict dashboard check passed. These checks validate imports, names and hygiene. Mathematical hypotheses and literature comparisons need separate review. [Dashboard](PROGRESS_DASHBOARD.md) · [Registry checker](tools/claims.py) |
| Five standalone packages | Each built and passed its own axiom audit. The theorem counts were Tóth 940, parity and finiteness 158, prime-power index 723, Euler index 629 and restrained odd perfect numbers 507. The packages copy overlapping dependencies. The submission packet's cached verifier also passed. [Portfolio](PUBLICATION_PORTFOLIO.md) · [Submission scope](../submissions/formal-conjectures/README.md) |
| Arithmetic independent of the main build | The exact-four residual checkers excluded supports of size at most eight. The 293 checks reproduced the surviving supplier configurations. The Question 10 catalogue replay covered 50 files, 3,064,705 curve rows and 321 unordered output supports. The separate Tóth C enumeration reached cofactor $10^{18}$. Its Lean certificate reaches $10^{12}$. [Residual checks](tools/five_thirds_eight_support.py) · [293 checks](tools/euler293_frontier_check.py) · [Catalogue checker](tools/q10_base29_check.py) · [Tóth paper](../toth-breakout/paper/main.tex) |

The Git repository is the inner `odd_perfect_number/` directory. The tag was three commits beyond the locally recorded `origin/master`. The top-level source archive is an older snapshot with 1,407 files, a different umbrella and no five-thirds modules or breakout packages. The working tree also contains standalone reductions and active work on residual support. Files appeared during this audit. The counts above identify the tagged public graph. A standalone check or a newly written theorem has its own status. This audit adds a research note and leaves the existing work in place.

## Where the proof stops

Write $N=q^a m^2$, with $q$ prime, $q\nmid m$, and $q\equiv a\equiv1\pmod4$. Write $\sigma(n)$ for the sum of all positive divisors, $H(n)=\sigma(n)/n$ for abundancy and $I=\sigma(m^2)/q^a$ for the Euler component index. The two functions $H$ and $I$ play different roles. A *supplier* of a prime $r$ is an exact component $p^e\parallel N$ whose divisor sum is divisible by $r$.

| Family | Achieved | Remaining obstruction |
| --- | --- | --- |
| All candidates | Euler form, a connected divisor-sum graph with directed paths in both directions, effective finiteness at fixed prime count, $N>10^{300}$, at least 6 distinct prime factors and at least 37 counted with multiplicity in the public Lean project. | The number of primes can increase along with the size bound. A cycle of actual divisibilities is compatible with these results. [Registry](CLAIMS.md) · [Fixed-rank result](../OddPerfect/Dickson.lean) |
| $a=1$ | Exactly one component of $m^2$ supplies $q$. The project locates its base on the right side of the coprime factorization and further restricts the case where it divides $(q+1)/2$. | Other components can supply the required factors and use the available abundancy. Both the sixth-power-free case and the case with an ordinary sixth power survive. [Right-source theorem](../OddPerfect/LinearEulerRightSourceForcing.lean) · [Branch map](BRANCH_MAP.md) |
| Sixth-power-free | Ordinary exponents are 2 or 4. The imported results force at least 443 distinct primes and 1,179 factors with multiplicity. The modulo-five argument eliminates all candidates satisfying its high-square-count and residue conditions. | The public 22-constraint linear program remains unbounded. The named lower-square-count family survives even in the separate 34-constraint target-reuse profile. An assignment to either relaxation supplies no integer $N$. [Capacity theorem](../OddPerfect/SquareOutputCapacity.lean) · [Model](tools/count_lp.py) |
| $a>1$ | The square Euler index is excluded in Lean. Hirakawa excludes a prime times a square as well. The public Lean proof of that second statement retains an explicit generalized-Fermat hypothesis. With exactly two odd-valuation primes and nonsquare $(q^d+1)/2$, the repository forces $d=(a+1)/2$ prime. | Two odd-valuation primes can pass the local arithmetic, and three or more are allowed. The example $293^3+1=2\cdot79\cdot399^2$ demonstrates the danger of dropping the square-class coefficient. [Hirakawa, Theorem 1.1](https://arxiv.org/pdf/2309.17084) · [Lean interface](../OddPerfect/ExceptionalFermatReduction.lean) · [Worked examples](GALLARDO_HIRAKAWA_COHEN.md) |
| Neighbouring classes | The Tóth cofactor classification and deficient-perfect results supply controls for exponent-one proofs. The unique bounded Tóth pair is $(9{,}018{,}009,22{,}021)$. Its multiplier factors as $19^2\cdot61$. | A proposed contradiction using only the formal divisor product can accidentally apply to this spoof. Point to the step using actual primality, coprimality or exact multiplicity. [Tóth classification](TOTH.md) · [Dittmer](https://www.ams.org/journals/mcom/2014-83-289/S0025-5718-2013-02793-7/S0025-5718-2013-02793-7.pdf) |

The case tree records one closed partition, one conditional partition and six open partitions including the root. It separately records three closed slices. These overlap, so there is no meaningful percentage of the conjecture solved. The published general benchmarks are $N>10^{1500}$, at least 101 prime factors counted with multiplicity, and at least ten distinct primes. Ochem's site separately reports computations reaching $10^{2200}$ and 121. A larger floor would become decisive only alongside a ceiling on the same parameter. [Case tree](BRANCH_MAP.md) · [Ochem–Rao](https://www.lirmm.fr/~ochem/opn/opn.pdf) · [Nielsen](https://mathdept.byu.edu/~pace/BestBound_web.pdf) · [Ochem's updates](https://www.lirmm.fr/~ochem/opn/)

## Corrections that change research decisions

1. **The even prime-power index already has a paper exclusion.** The map still asks for a descent or a ceiling. The working-tree proof starts from $I=p^{2u}$, finds two distinct bases of the same prime geometric-sum length $n$, and obtains $p>t^{n-1}$ at a base $t\ge5$ and $p<4^{n-1}$ at the other. The latter step uses Bugeaud–Mignotte–Roy to exclude $p\equiv1\pmod r$ at an odd prime base $r$ for a nonlinear power. Their Theorem 1 supplies precisely the specialization used here. The standalone Lean implication passed. Its signature still takes `BMRPrimeBase` as an argument. Record a conditional formal result if it is imported, and treat an internal proof of that premise as a certification project. It is already possible to use the published theorem in a paper argument. A multi-prime component index is the divisor sum of the *rest* of the support divided by the selected component. It does not say that one source has several output primes. [Standalone theorem](EvenIndexWebReduction.lean) · [Derivation](OPEN_WEB_STRATEGIES_2026_11_28.md) · [Bugeaud–Mignotte–Roy, p. 258](https://msp.org/pjm/2000/193-2/pjm-v193-n2-p01-s.pdf)
2. **The parity breakout overstates its answer to Yang–Togbé.** Its theorem fixes both the number of distinct primes and an upper bound for $v_2(n)$. Yang–Togbé's Conjecture 1 fixes exactly $k\ge5$ distinct primes and permits unbounded $v_2(n)$. Taking the union of finite sets over all bounds for $v_2$ does not establish finiteness. The odd specialization is valid and addresses Dutta–Saikia's odd question. Revise the portfolio, breakout summary and entry description before circulation. [Breakout statement](../parity-finiteness-breakout/ParityFiniteness.lean) · [Yang–Togbé, p. 19](https://math.colgate.edu/~integers/x5/x5.pdf#page=19) · [Dutta–Saikia, Conjecture 3.2](https://orca.cardiff.ac.uk/id/eprint/129925/7/Deficient_New.pdf)
3. **The Euler-index breakout understates the prior comparison.** Its $I\ge2379$ is a valid formal result. Chen–Chen's 30 excluded prime-exponent patterns already imply $I\ge3375$ for the odd Euler index $I>1$. Factoring the 1,686 odd integers from 3 through 3,373 gives 21 distinct sorted exponent patterns, all on their list. The first pattern outside it is $(3,3)$ at $3^3 5^3=3375$. This is a derived comparison, with no claim that 3375 can occur. Likewise the breakout's $N>10^{740}$ when $a>1$ and $I=\ell t^2$ is a valid implication on a family Hirakawa excludes outright. Describe the independent formal arguments and name the stronger published results. [Portfolio](PUBLICATION_PORTFOLIO.md) · [Chen–Chen, Theorem A and Corollary 1.4](https://www.impan.pl/shop/en/publication/transaction/download/product/88031) · [Hirakawa](https://arxiv.org/pdf/2309.17084)
4. **Some handoffs lag the source in both directions.** The roadmap and resolution handoff still prioritize the root count model and sixth-power-free model frozen at the round-two pivot. The long Mordell note retains a table hypothesis in its description of the general exponent restriction, while `cofactor_exponents_mod_six` now has a direct Eisenstein-integer proof. Conversely, the detailed 364-variable `Ray_18` example is described in the no-go notes, but the cited scripts `exp_track1_a1spf.py`, `exp_quartic_5D_3k.py` and `exp_round2_a1.py` were absent from this checkout. The smaller public model reproduces unboundedness independently. Restore the exact larger witness or label it as a recorded experiment. [Handoff](RESOLUTION_HANDOFF.md) · [No-go record §§11–13](NO_GO.md) · [Current Mordell theorems](../OddPerfect/FiveThirdsMordell.lean)

## What Shanks contributes

The supplied volume is Daniel Shanks's 1978 second edition, scanned two printed pages per PDF page. The printed numbering matters here.

| Printed page | PDF page | Relevance |
| --- | --- | --- |
| 2–3 | 8 | Shanks distinguishes existence of an odd perfect number from infinitude of perfect numbers. The Euclid–Euler classification in this opening discussion applies to even perfect numbers. |
| 8 | 11 | In Dickson's proof of Euler's converse, writing an even perfect number as $2^{n-1}F$ gives $\sigma(F)=F+F/(2^n-1)$. Two actual divisors exhaust the sum. This is a model for how an exact supply argument could finish a branch. |
| 12, exercise 1 | 13 | The odd candidate has shape $p^{4a+1}M^2$, with $p\equiv1\pmod4$, $M$ odd and $p\nmid M$. This is the repository's starting theorem. |
| 25 and 29 | 19 and 21 | The binary examples illustrate reciprocal-divisor sums for even numbers. The Mersenne discussion concerns a way to obtain infinitely many even perfect numbers. Neither passage gives an exclusion for the odd Euler form. |
| 217–218, §66 | 115–116 | Shanks distinguishes Hagis's $10^{50}$ calculation, independently checked by Tuckerman, from the then-reported $10^{200}$ result for which he knew of no comparable check. He also identifies a perfect number as a fixed point of the aliquot sum $s(n)=\sigma(n)-n$. An iteration starting from that fixed point gives no descent. |

For this project the p. 8 proof is the most instructive. At $a=1$ the corresponding equation is $\sigma(m^2)=2m^2-m^2/A$, $A=(q+1)/2$. Here a positive amount remains after accounting for the largest divisor. The unique supplier of $q$ and the exact demands at 13 and 61 below give concrete places to seek saturation. The other top-level PDFs have distinct functions. Hirakawa gives the higher-exponent index theorem. Gallardo's (31)–(32) needs a missing valuation argument in the two-prime case. Henri Cohen's *Number Theory I* supplies Diophantine methods. G. L. Cohen's 1978 article, a different source, already contains the residual fraction in the next section. [Shanks, supplied scan](<../../SOlved and unsolved problems in Number Theory{Daniel Shanks}(1978, Chelsea Pub. Co){91250623} libgen.li.pdf>) · [Gallardo analysis](GALLARDO_HIRAKAWA_COHEN.md) · [G. L. Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3)

## Three research directions

### 1. Make the exact 5/3 supplier budgets work for arbitrary support

**Why start here.** $H(d)=5/3$ is equivalent to $5d$ being odd perfect with exactly one factor 5. When exactly two primes of $d$ are $1\bmod3$, the cofactor after removing $3^2 13^2$ has abundancy $65/61$. The exponent at 61 is 4 or at least 52. At exponent four the transformation is reversible. One needs a positive integer $t$, every prime factor $2\bmod3$, satisfying

$$131\cdot21491\,\sigma(t)=13\cdot61^3 t.$$

It reconstructs $N=5\cdot3^2 13^2 61^4t$. This makes candidate generation and exact verification possible in the same representation as an impossibility proof. The exact interval replay gives $\omega(t)\ge9$, hence $\omega(N)\ge13$, **on these hypotheses only**. The proof excluding eight or fewer residual primes was outside the tagged Lean graph. [Equivalences](../OddPerfect/FiveThirdsReduction.lean) · [Exponent split](../OddPerfect/FiveThirdsSixtyOneLengths.lean) · [Support calculation](FIVE_THIRDS_MORDELL_RESEARCH.md)

A nine-prime checker appeared during the audit. In an isolated copy, its integer checks gave a largest residual prime above $10^{56}$ and excluded the seven possible least primes from 59 through 113 on its list. The remaining minima at exactly nine residual primes were 29, 41, 47 and 53. Working-tree Lean files address the return valuations, endpoints, interval covers and the transfer of a count to $N$. The tagged build predates them. The open research task is to cover the surviving choices and arbitrary larger supports. [Nine-prime arithmetic](tools/five_thirds_nine_support.py) · [Count transfer](../OddPerfect/FiveThirdsSupportCount.lean)

**Hypothesis to test.** Satisfying the budgets for 13 and 61 while also returning enough copies of 21491 may force an output outside the permitted classes, or make a forced divisor more abundant than $t$. There is exactly one copy of 13 in $\sigma(t)$ and three of 61. If $E=v_{21491}(t)$, the other components must supply exactly $E-1$ copies of 21491. Short-length exclusions in the paper calculation give $E\ge30$, so this third target has demand at least 29. Extra components can raise the available supply. The argument must account for them.

**First experiment.** Split the three copies of 61 as $3, 2+1, 1+1+1$, and mark each possible place for the unique 13-supplier, including separate supply. For each case retain the *whole* forced cyclotomic block, the actual orders modulo 21491 and the exact budget $H(t)=2950753/2815321$. Test for a forbidden prime or for a proper divisor $D\mid t$ with $H(D)>H(t)$. A contradiction obtained this way stays valid under arbitrary additional factors. Regression cases include 12689, which supplies both local valuations but forces the forbidden 6397, and the existing disjoint-supplier examples, which retain abundancy headroom. The known parity path connecting 131 to 21491 can even be realized by a single local component. [Supplier budgets](../OddPerfect/FiveThirdsSupplierBudget.lean) · [Disjoint controls](tools/five_thirds_split_controls.py) · [Parity example](FIVE_THIRDS_MORDELL_RESEARCH.md)

**Decision.** Continue if one entire supplier pattern is impossible at arbitrary support, or if every completion maps to a strictly smaller solution of the same residual equation. A proof just for nine residual primes would improve the restricted count and leave larger supports. Eliminating the whole displayed equation would still leave $E_{61}\ge52$, three or more primes $1\bmod3$, and other Euler components. A positive witness settles existence immediately upon direct factorization and verification of $\sigma(N)=2N$.

### 2. Use prime quotients on the coprime exponent-one branch

This route varies the Euler prime. Assume $\gcd((q+1)/2,I)=1$. The library supplies coprime odd $h,u>1$, with $q=2h^2-1$, $m=hu$, and an odd $W$ satisfying

$$u^2=W\sigma(h^2),\qquad \sigma(u^2)=Wq.$$

The case $W=1$ leads to the even prime-power index discussed above. The following deduction handles a first piece of the next case. **On paper, if $W$ is prime, then $v_W(u)\ge3$.** This is a consequence checked during this audit. Its formal status and any claim to priority are separate questions. [Quotient system](../OddPerfect/LinearEulerCoprimeHalfSuccObstruction.lean) · [Existing factorization of $W$](../OddPerfect/LinearEulerCoprimeUniqueSourceSplit.lean)

1. Since $W\mid u^2$, write $b=v_W(u)\ge1$. We have $W\ne q$ because $q\nmid u$. The factor $\sigma(W^{2b})>1$ divides $Wq$ and is $1\bmod W$, so it equals $q$. The remaining divisor-sum factors multiply to the prime $W$. Thus $u=W^bt^c$ for another odd prime $t$ and $c\ge1$, with $\sigma(t^{2c})=W$ and $\sigma(h^2)=W^{2b-1}t^{2c}$. In particular $W\ge13$.
2. If $b=1$, then $2h^2=W^2+W+2$, whence $1<h<W$ and $h^2\equiv1\pmod W$. Primality forces $h=W-1$, an even number.
3. If $b=2$, then $2h^2=W^4+W^3+W^2+W+2$. Reduction modulo $W^2$ gives $(4h)^2\equiv(W+4)^2\pmod{W^2}$. The two factors of the difference cannot both be divisible by $W$, so $4h\equiv\pm(W+4)\pmod{W^2}$. For $W\ge17$ one has

   $$2W^2+(W+4)<4h<3W^2-(W+4).$$

   The differences of the corresponding squares are $W^2(4W^2+4W-9)>0$ and $W^2(W^2-14W-31)>0$. The interval contains neither residue. The only remaining prime is 13, for which $h^2=15471$ lies strictly between $124^2$ and $125^2$.

**What could extend it.** For fixed $b$, truncate the power series for the square root of $1+(X+\cdots+X^{2b})/2$ through degree $b-1$, choosing constant term 1. Multiply by a power of two $D$ to get an integer polynomial $P$. The same factorization gives $Dh\equiv\pm P(W)\pmod{W^b}$. As $W$ grows, $Dh/W^b\to D/\sqrt2$, whereas $P(W)/W^b\to0$. The limiting value lies a positive distance from an integer, giving an effective bound for each fixed $b$. The missing input is a second constraint from $\sigma(h^2)=W^{2b-1}t^{2c}$ and $W=\sigma(t^{2c})$ that prevents $b$ from increasing with $W$. Existing Padé estimates with the *pure* premise $\sigma(h^2)=W^{2b}$ require a fresh argument here. Try to force a prime $r\mid h$ whose component sum is a pure power of $W$ of length $2c+1$. The base $t$ already gives $W$ at exactly that length. For $t\ge5$, such a match lets the repeated-length determinant compare the two bases. Mixed outputs and $t=3$ need their own arguments. Freeze the approach if it produces only one more finite range for each $b$. Even full success with prime $W$ leaves composite $W$ and the noncoprime cases. [Padé hypotheses](../OddPerfect/PadicPadeQuadraticQuotient.lean) · [Repeated-length argument](EvenIndexWebReduction.lean)

### 3. Use the actual prime factors of the higher-exponent candidate

The concrete test is $q^a=293^5$. It survives the two-square-class analysis that fails in Gallardo's Proposition 5. The remaining lengths $L=v_3(N)+1$ in the tagged analysis include 3, 7, and larger odd lengths coprime to 15 and indivisible by 253. At $v_3(N)=2$ with $53\mid N$, suppliers outside 53 and 86143 must return at least four copies of 293. One source can supply several copies. In trials that absorbed the full outputs of selected suppliers, all 24 configurations remained deficient. [Exact reductions and experiments](EULER_293_FACTOR_CHAINS.md) · [Lean supplier theorem](../OddPerfect/Euler293SupplierBudget.lean)

**A worked arithmetic exclusion.** Every multiple of $13{,}079=11\cdot29\cdot41$ is impossible as $L$. The primes $23,59,83$ divide $(3^{11}-1)/2,(3^{29}-1)/2,(3^{41}-1)/2$, respectively. If the three lengths divide $L$, all three primes divide $\sigma(3^{L-1})$, hence $N$. The primes 7, 19 and 79 divide $\sigma(293^5)$. All six primes are ordinary and hence divide $N$ to at least the second power. As $3^6\mid N$, the integer below divides $N$.

$$D=3^6(7\cdot19\cdot23\cdot59\cdot79\cdot83)^2,\qquad
H(D)=\frac{54297817003717}{27058688029413}>2.$$

Divisibility implies $H(N)\ge H(D)$, contradicting perfection. The six divisibilities and the rational comparison were independently replayed with integer arithmetic. This paper deduction allows unrestricted remaining support. The length $13{,}079$ itself passes the previously listed divisibility tests. The calculation does not assert that every length passing those tests occurs.

**Hypothesis to test.** For $L=3$, use the exact demand at 293 and the restrictions on incoming factors at high-exponent primes to cap their *total reciprocal sum*. There is already a numerical target. For ordinary prime bases of exponent at least four outside the fixed set $F=\{7,13,19,79,86143\}$, write $A=\sum 1/r$ and $B=\sum_{r\equiv1\ (3)}1/\sqrt r$. The written bound gives $H(N)<1.992$ whenever $A\le1/200$ and $B\le1/1000$. Try to exclude the complementary configurations with actual component divisibilities. Use the surviving finite completions as controls. A bound uniform in the number of high bases could eliminate $L=3$. A proof covering $293^5$ would also need $L=7$ and the other lengths, including arbitrarily large primes. Only a version uniform in $q,a$, or an independent covering theorem, would reach the full higher-exponent branch. [Precise fixed set and estimates](LITERATURE_RESEARCH_OPPORTUNITIES.md) · [Finite-completion controls](tools/euler293_frontier_check.py)

## How to test a route to the unrestricted conjecture

There is an exact way to ask whether a successful fixed-component argument scales. For every eligible $q,a$, put $B=\sigma(q^a)/2$. Then $B$ is an odd integer coprime to $q$, and $H(m^2)=q^a/B$. Conversely, an odd square coprime to $q$ with that abundancy reconstructs a perfect $q^am^2$. Thus $B\mid m^2$. Its least square multiple $D(B)=\prod_{p\mid B} p^{2\lceil v_p(B)/2\rceil}$ divides $m^2$. Whenever $H(D(B))>q^a/B$, all candidates with that Euler component are excluded. This elementary first step applies even when every ordinary exponent is at least four. [Stanton–Holdener, Theorem 1.1](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf)

For a positive control, $q\equiv209\bmod420$ forces $3\cdot5\cdot7\mid(q+1)/2\mid B$ for every eligible $a$. The square $(3\cdot5\cdot7)^2$ alone has abundancy $22971/11025>2$. For a control where the test stalls, $q=13,a=1$ gives $B=7$ and $H(7^2)=57/49<13/7$. More generally, for any fixed finite set of odd primes with product $M$, Dirichlet's theorem supplies primes $q\equiv1\bmod 4M$. At $a=1$ none of the selected primes divides $B$. A finite menu of small divisors of $B$ cannot cover all Euler primes.

The research question is whether the factors of the **actual** $B$ and the primes supplying $q$ force an excessive divisor or a strict descent uniformly. A tractable next family is $a=1$ and $B=s$ prime, so $q=2s-1$. Whenever $s\equiv3\bmod4$, $q\equiv5\bmod8$ and $s\equiv2^{-1}\bmod q$. The quadratic character of 2 at $q$ is $-1$, so the order of $s$ modulo $q$ is even. It follows that $s$ cannot supply $q$ through any odd geometric-sum length at its ordinary component. Test whether following the unique *other* supplier forces an abundant divisor for this whole family. A proof that works only after fixing $s$ would identify exactly which further estimate is needed. This is a test for promoting the exponent-one work to varying Euler primes, not an additional active branch.

## Allocation for the next two rounds

| Priority | First deliverable | Continue when |
| --- | --- | --- |
| First, reconcile the checkpoint | Attach the BMR implication to the right branch status, repair the two publication comparisons, and identify which residual interval results have end-to-end Lean certificates. Keep the 13-prime arithmetic replay available independently. | A reader can trace every advertised result to a theorem with the same hypotheses or to a versioned external calculation. |
| Active work on $a=1$ | Run the 13/61/21491 supplier test. Use the prime-$W$ calculation as a second experiment within this same parent, with $b=1,2$ as regression tests. | A whole supplier pattern disappears, a smaller admissible solution is constructed, or the mixed-output identity bounds the previously free exponent. |
| Active work on $a>1$ | Test the reciprocal-sum target at $293^5,\ v_3(N)=2$. Use the $13{,}079$ argument as a short independent certificate of how a forced divisor can close a case. | A candidate-dependent rule reaches primes in the *complete* support and eliminates an identified family with arbitrary remaining size. |
| End of round two | Record the exact surviving family or counterexample for each unsuccessful method. Keep the unrestricted and sixth-power-free count tracks frozen pending arithmetic information that cuts their known surviving families. | A proposed return to either track changes the same named family before and after the test, including the zero-square-source case wherever applicable. |

Ochem–Zelinsky’s Question 10 asks whether distinct primes $x,y$ can give $x^2+x+1=p^a r$ and $y^2+y+1=p^b r$ with primes $p,r$ and $a>b>0$. The catalogue calculation for $48pr<500000$ permits at most one distinct prime input for each of the 321 supports, subject to the stated catalogue bound. The separate bounded search examined 49,472 discriminants and found the single integral hit $x=30,y=11$, with composite $x$. The RH/GRH note also gives an elementary even-gap restriction and a restrained count $2v_3(N)\ge\omega(N)-3$ on external curve-point and counting inputs. The absolute floor of 23 billion for the exponent at 3 is unchanged in that restrained case. The proposed RH argument for general nonexistence has a false error estimate, and GRH only bounds the search for a witness after a discriminant has been fixed. Reopen this for the main conjecture when a theorem forces two actual prime-square sources to share outputs in exactly the required pattern, or quantitatively limits the exceptions. The general Euler branches supply no such theorem yet. [Question 10 and its original scope](https://arxiv.org/abs/2607.19746) · [Standalone Lean hypotheses](RHGRHCloseout.lean) · [Catalogue implication](../OddPerfect/QuestionTenFullCatalogue.lean) · [Original curve data revision](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves)

The test for advancing the *unrestricted* conjecture is whether these methods eventually cover all the remaining Euler components. That requires control of an unbounded parameter, such as the support, $b$, or the Euler prime, or a proof that every candidate enters a family already excluded. In the interim, an exact reversible reduction, an exclusion that survives arbitrary extra factors, and an explicit counterexample to a proposed proof step each tell the next researcher what to do differently.

## Reproducing the audit

From the inner repository, the public checkpoint has four principal checks.

~~~sh
lake build
lake lean research/Audit.lean
python3 research/tools/claims.py --check
python3 research/tools/evaluate_progress.py --check --strict
~~~

For the working-tree research, ordinary Python must have assertions enabled. The two Lean commands here check implications with their stated premises.

~~~sh
lake env lean research/EvenIndexWebReduction.lean
lake env lean research/RHGRHCloseout.lean
python3 -B research/tools/five_thirds_fourth_support.py
python3 -B research/tools/five_thirds_eight_support.py
python3 -B research/tools/five_thirds_nine_support.py
python3 -B research/tools/five_thirds_split_controls.py
python3 -B research/tools/euler293_check.py
python3 -B research/tools/euler293_frontier_check.py
python3 -B research/tools/literature_review_check.py
python3 -B research/tools/rh_grh_q10_check.py
~~~

For the full curve replay, run `python3 -B research/tools/q10_base29_check.py --full PATH_TO_ALLCURVES` against the pinned Cremona directory linked above. For the count model, `python3 research/tools/count_lp.py --branch A1_SPF` returns exit status 3 to report an unbounded objective. The target-reuse comparison adds `--profile target-reuse` and includes twelve rows marked unaudited. The result concerns feasibility of the relaxation.
