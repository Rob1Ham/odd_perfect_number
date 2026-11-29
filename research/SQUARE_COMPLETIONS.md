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
