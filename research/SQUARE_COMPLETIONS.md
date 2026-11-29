# Completing specified prime powers to an odd perfect number

Fix an integer $S>1$. The Lean function `oddPerfectSquareCompletion S` returns the unique positive cofactor $U$, if one exists, such that $S$ and $U$ are coprime, every prime in $U$ occurs to exponent exactly two, and $SU$ is odd and perfect. An empty result excludes all such cofactors of any size. The input fixes each prime exponent already present in $S$. The cofactor may equal one. [Perfect completion theorem](../OddPerfect/PerfectSquareCompletion.lean) · [Formal existence question](../OddPerfect/Question.lean)

To cover the existence question once per candidate, take the canonical part to be the product of all full prime powers whose exponent differs from two. Lean proves that an odd perfect number exists if and only if `canonicalSquareCompletion S` succeeds for some natural $S$. For every accepted pair $(S,U)$, the prime factorization of $SU$ recovers both parts uniquely. The search still has infinitely many possible inputs $S$. [Equivalence to odd-perfect existence](../OddPerfect/PerfectSquareCanonical.lean)

## Why the search terminates

Write $a/b$ for the required index $2S/σ(S)$. It is strictly below two because $σ(S)>S$. More generally, to attain any positive rational $a/b<2$ with a product of distinct prime squares $U$, the following bounds hold.

- A prime $r≡2$ modulo 3 cannot divide $p^2+p+1$ for any prime $p$. If $r$ divides $U$, the balance $bσ(U)=aU$ therefore forces $r$ to divide $b$.
- Each prime $p≡1$ modulo 3 in $U$ supplies a factor of three in $σ(U)$. Their number is at most $v_3(a)+v_3(U)≤v_3(a)+2$. The only remaining prime is 3 itself.

Thus $U$ has at most $\omega(b)+v_3(a)+3$ distinct prime factors. Here $\omega$ counts distinct primes and $v_3$ is the exponent of three. The bound holds even when the input fraction has common factors. [Support bound](../OddPerfect/PerfectSquareTailBound.lean)

At each step, reduce the remaining index to lowest terms. If it is one, the remaining cofactor is one. Otherwise, a genuine remaining cofactor has index strictly between one and two. Its reduced denominator is greater than one and divides that cofactor. Its least prime $p$ must therefore occur at exactly exponent two. Remove the index $(p^2+p+1)/p^2$ and continue. A repeated prime cannot supply another square. There is only one possible successor at each step. The bound above gives a finite stopping point even when no cofactor exists. [Deterministic reconstruction and uniqueness](../OddPerfect/SquareCompletion.lean) · [Executable rational-index decision](../OddPerfect/PerfectSquareCompletion.lean)

## Checks and use

For the target $97/61$, the forced primes are 61, then 3, then 13. Their three squares give the exact index. With only two steps permitted, the bounded solver fails. The target $(31/25)^2$ would use the prime 5 twice and is rejected. For a perfectness check, $S=7$ gives $U=4$ and $SU=28$ when even perfect numbers are allowed. The odd-perfect version rejects it. The Lean kernel checks these controls. [Rational controls](../OddPerfect/SquareCompletion.lean) · [Perfect-number controls](../OddPerfect/PerfectSquareCompletion.lean)

The independent Python implementation accepts `--index A/B`, `--prefix S`, or `--canonical S`. In the first mode it returns the square bases and $U$. The other modes return the odd perfect integer $SU$ if successful. Canonical mode requires that no prime already in $S$ have exponent two. Trial division can be costly for large inputs.

```sh
python3 research/tools/square_completion.py --index 97/61
python3 research/tools/square_completion.py --prefix 7
python3 research/tools/square_completion.py --canonical 7
python3 research/tools/square_completion.py --check
```

The comparison against direct divisor sums recovers 254 deficient examples whose squarefree roots are at most 500. A second three-square control has index $1817754406857/1808113204921$ and forces the primes in the order $631,307,2131$. [Independent arithmetic and controls](tools/square_completion.py)

For all 10,000 odd specified parts from 3 through 20,001, the Python replay found one completion when even results were permitted, namely $S=7$ with $SU=28$. The Lean executable independently returned the same result for the 500 odd inputs through 1,001. These are finite checks of the implementation. The completeness theorem covers each individual input without a size cutoff on the cofactor.

## Scope and prior work

Every odd perfect number would have an Euler component, whose exponent is odd. Taking $S$ to consist of that full component and every ordinary component with exponent greater than two leaves a product of distinct prime squares. The possible inputs $S$ are unbounded. A negative decision for one input covers every size of its square cofactor. To prove general nonexistence by this route, a uniform argument must exclude all admissible inputs. [Euler's theorem](../OddPerfect/Euler.lean)

Earlier published theorems already imply that existence is decidable for each fixed $S$. Put $k=\omega(SU)$ and $\Delta=\Omega(S)-2\omega(S)$, where $\Omega$ counts prime factors with multiplicity. Then $\Omega(SU)=2k+\Delta$. Ochem and Rao’s inequality $7\Omega(SU)≥18k-31$ gives $4k≤7\Delta+31$. Nielsen gives the numerical bound $SU<2^{4^k}$. Together these bounds already imply a finite search. Ochem and Rao also use the restriction on outputs of a prime square and count squares contributing a factor of three. Chen and Luo’s proof of Lemma 3 uses a denominator to select a required prime. The present construction gives a direct search with one choice at each step and a Lean proof of uniqueness. Priority of this exact formulation is undetermined. [Ochem and Rao, Theorem 1 and §3](https://www.lirmm.fr/~ochem/opn/opnf.pdf) · [Nielsen, Theorem 1](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) · [Chen and Luo, Lemma 3](https://doi.org/10.1017/S0004972711002462)

## When the completed number is coprime to three

Write $N=SU$, with $S>1$, $\gcd(S,U)=1$, and every prime in $U$ occurring exactly twice. If $N$ is perfect and $3\nmid N$, then
\[
U=\frac{\sigma(S)}{\gcd(2S,\sigma(S))},\qquad
\sigma(U)=\frac{S}{\gcd(S,\sigma(S))}.
\]
Indeed, a square of a prime one modulo three contributes a factor of three to the divisor sum. This forces every prime in $U$ to be two modulo three. None of those primes divides a divisor sum $p^2+p+1$, so $U$ and $\sigma(U)$ are coprime. Reducing $\sigma(U)/U=2S/\sigma(S)$ gives the first identity. Reducing $2U/\sigma(U)=\sigma(S)/S$, using the oddness of $\sigma(U)$, gives the second. These equations also apply to even perfect products when the same hypotheses hold. [Lean proof](../OddPerfect/PerfectSquareInert.lean)

The second identity implies $U<S$. For $U>1$, we have $U<\sigma(U)\le S$, and for the empty tail $U=1$ we already have $S>1$. Thus $N<S^2$. In particular the canonical part of a three-free odd perfect number must exceed $10^{150}$ by the repository's verified bound $N>10^{300}$. Ochem and Rao's published $N>10^{1500}$ gives the stronger paper corollary $S>10^{750}$ by the same argument. The project registers the $10^{150}$ theorem. The restriction on primes supplied by exact squares is classical, and Ochem and Zelinsky apply related restrictions in their narrower restrained family. [Lean size bound](../OddPerfect/SizeBound300.lean) · [Ochem and Rao, Theorem 1](https://www.lirmm.fr/~ochem/opn/opn.pdf) · [Ochem and Rao, §3](https://www.lirmm.fr/~ochem/opn/opnf.pdf) · [Ochem and Zelinsky, Lemma 7](https://arxiv.org/pdf/2607.19746#page=3)

For a construction test take $S=241$. The first identity gives $U=121=11^2$. The candidate is odd, coprime to three, and has the required square exponent. It fails the second equation because $\sigma(121)=133$, whereas $241/\gcd(241,242)=241$. The positive control $S=7$ gives the even perfect product $7\cdot4=28$. The program's direct test matched the general completion algorithm for every $S$ from 2 through 2,001 with each parity setting. Run `python3 research/tools/square_completion.py --three-free 241` to test a specified part without factoring $\sigma(S)$. [Executable test](tools/square_completion.py)

## Direct reconstruction for the five-thirds case

Suppose the exact components at $5,3,13$ are $5,3^2,13^2$. Write $F$ for the product of all full prime powers of exponent different from two. Then the **whole number** follows from $F$ by one candidate calculation. Put $T=169F$ and compute
\[
U=\frac{\sigma(T)}{\gcd(2T,\sigma(T))},\qquad N=TU.
\]
The square at 3 stays in $U$. The square at 13 must move into $T$ because its divisor sum, together with $\sigma(5)$, uses both available factors of three. Hence every prime in $U$ is three or two modulo three. All prime divisors of $\sigma(U)$ are one modulo three, and $U$ is coprime to its divisor sum. The exact balance also gives $\sigma(U)=T/\gcd(T,\sigma(T))$. The proof allows any number of further primes and higher exponents. [Separation of the 13 component](../OddPerfect/FiveThirdsThirteenSquareTail.lean) · [Direct formulas and executable decision](../OddPerfect/FiveThirdsDirectSquareCompletion.lean)

In this same family **$F>10^{149}$**. The factors 5 and 61 must both divide $\gcd(T,\sigma(T))$. The first occurs because $5\mid T$ and $5$ cannot divide $\sigma(U)$. The second follows from $61\mid\sigma(13^2)$ and the fact that 61 cannot occur among the prime bases of $U$. Thus $305U\le T$ and $305N\le (169F)^2$. The repository's verified $N>10^{300}$ gives the stated result since $169^2<305\cdot100$. Combined on paper with Ochem and Rao’s $N>10^{1500}$, the same inequality gives $F>10^{749}$. The registered five-thirds bound uses the repository’s verified $10^{300}$ theorem. Cohen treated this same starting configuration and forced the exponent at 61 to be at least four. Priority of the quotient formulation and of this consequence for $F$ is undetermined. [Formal bound](../OddPerfect/FiveThirdsDirectSquareCompletion.lean) · [Ochem and Rao, Theorem 1](https://www.lirmm.fr/~ochem/opn/opn.pdf) · [Cohen, p. 525](https://www.fq.math.ca/Scanned/16-6/cohen.pdf#page=3)

For $F=5\cdot61^4=69{,}229{,}205$, the formula gives $U=25{,}337{,}889$, which lies strictly between $5033^2$ and $5034^2$. The candidate fails the square condition. The Lean executable independently returned 25,337,889 and rejected the completion. The command `python3 research/tools/square_completion.py --five-thirds 69229205` replays the decision. The direct and general tests agreed for all 942 eligible odd canonical inputs through 20,001 with 5 exact, coprime to 3 and 13. This range is an implementation check. [Independent implementation](tools/square_completion.py)

## Leaving one prime power unspecified

A finite search is also possible when one complete prime power $h^e$ is missing in addition to the product of prime squares. Fix $A>1$. Assume $h$ is an odd prime two modulo three, $e>0$, $h\nmid A$, and the remaining $U$ is a coprime product of distinct prime squares. If $A h^e U$ is odd perfect, then $e=v_h(\sigma(A))$. Neither the geometric sum at $h$ nor any prime square in $U$ can supply $h$. Thus just the eligible prime divisors of $\sigma(A)$ need to be tried, with one exponent each. Lean proves membership in the finite list `missingInertPerfectCompletions A` equivalent to existence of precisely this decomposition of the returned odd perfect integer. Other residue classes for the missing prime remain outside this result. [Exact valuation and finite search](../OddPerfect/PerfectSquareMissingInert.lean)
