# Floor/ceiling register (gate G4)

A lower bound (a floor) closes a branch only when it meets an upper bound (a ceiling) on the **same** parameter. Before raising any floor, find its row here.
- If the ceiling column says **none**, the task is frozen (see [NO_GO.md](NO_GO.md) §3).
- If raising a floor or adding a ceiling would close the gap, say so in the task's closure argument.

| Parameter | Branch | Best audited floor | Best audited ceiling | Can they cross? | What would change this |
| --- | --- | --- | --- | --- | --- |
| u (i_q = p^{2u}) | `IQ_PRIME_POWER_EVEN` | 2u ≥ 1.3·10¹⁶ (`even_prime_power_component_size_gt_ten_pow_353234555955090756`) | **none** | No | A bound incompatible with the existing growth rates |
| p (same branch) | `IQ_PRIME_POWER_EVEN` | p ≥ 10²⁷ | p < 6^u (`even_prime_power_component_base_lt_six_pow`; local constants up to (10¹⁰⁰⁰)⁶), p ≤ 8(u+1)·128^{√(2u)} (`even_index_base_subexponential`) | Only together with u ≤ g(p) | A ceiling on u growing slower than the inverse of the p-ceilings |
| d = (a+1)/2 | `IQ_PRIME_SQUARE` | d ≥ 17 (≥ 241 if 3, 5 ∤ N) | **none** | No | Port of the generalized-Fermat input (NO_GO §2) |
| ω (number of distinct primes) | `A1_SPF` | ω ≥ 443 | **none** (count LP unbounded) | No | Arithmetic cut of the LP ray (`count_lp.py --branch A1_SPF`) |
| Ω (total prime factors) | `A1_SPF` | Ω ≥ 1179 | **none** | No | Same |
| least prime factor | `A1_SPF` | ≥ 53 locally; > 10⁸ published (Fletcher–Nielsen–Ochem) | < 10¹⁰⁰⁰ published (FNO), not formalized | Not by itself: a least-prime window does not bound N | A proof eliminating every allowed least prime or a different uniform obstruction |
| ω | `ROOT` | ω ≥ 6 locally (published: ω ≥ 10) | **none**. Dickson gives N in terms of ω, not the reverse | No | A uniform cap ⇒ finitely many OPNs (open problem) |
| N | `ROOT` | 10³⁰⁰ locally (10¹⁵⁰⁰ published) | 2^{4^ω}-type (Dickson/Nielsen) | No: the ceiling grows with ω | — |
| W (coprime half-successor) | `A1_G1` | W ≥ 5113 on sixth-power-free | **none** | No | A descent on (h, u, W) (IDEAS #4) |
| $v_3(d)$ for $H(d)=5/3$ | Euler component 5 in `A1` | 2, even | $k(k-1)$ for $k$ primes of $d$ congruent to one modulo three | Gives exponent two at $k=2$. Chein gives two also at $k=3$ | An argument controlling $k$ or the actual directed supplier pairs. [Proof](../OddPerfect/FiveThirdsThreeAdicSupport.lean) |
| Copies of 21491 in residual component divisor sums | Euler component 5, two primes $1\bmod 3$, exact $61^4$ | 29 | 27 if there are at most nine residual primes and every prime is at most $7\cdot10^{12}$ | Yes. The largest prime exceeds the cutoff in this family | For larger primes, control their contribution to the same valuation. [Proof](../OddPerfect/FiveThirdsSmallSupport.lean) |
| Same multiplicity with at most nine residual primes | Same exact-four case | 51 | 50 if every residual prime is at most $10^{31}$ | Yes. A prime exceeds $10^{31}$ | Bound the contribution of the largest prime when its size is unrestricted. [Proof](../OddPerfect/FiveThirdsNineLargePrime.lean) |
| Distinct primes in the exact-four residual cofactor | Euler component 5, two primes one modulo three in $d$ | Eight | Seven in the family tested | Yes. Its sole four-base interval candidate cannot supply both 13 and 61 | Exclude the five-free-base lists for a cofactor with exactly eight primes. [Coverage and suppliers](FIVE_THIRDS_ABUNDANCY.md#the-number-of-distinct-primes) |
| $e=v_{61}(d)$ | Two-residue $5/3$ witness, $\omega(5d)\le11$ | $232$ | $11002$ | Lean certifies 401 possible prime lengths $e+1$, including both endpoints | The numerical calculation leaves 369 lengths beginning at 443. Certify the residual-output and common support tests at 233, 359 and 383. [Prime lengths](../OddPerfect/FiveThirdsPublishedLengthFactors.lean) · [Low-lift divisor](../OddPerfect/FiveThirdsResidual233.lean) |
| Distinct prime divisors of N | Exact 5 and at most two prime fourth powers, E=v₃(N) | 1255 | 3E+⌊E/4⌋ | Gives a computable finite set at each E. The surplus bound gives E≥572 and separate arguments exclude 101 or 103 dividing E+1 | A bound on E or a uniform exclusion of the remaining lengths. [Finite decision](../OddPerfect/FiveThirdsFixedExponentClosure.lean) · [101 exclusion](../OddPerfect/FiveThirdsLength101.lean) |
| E=v₃(N) | Exact-five two-high family, k ordinary square prime bases congruent to 1 modulo 3 | 572 | 1+k+⌊(k−571)/2⌋ | The supplier length valuation v requires k≥2v+571. Every fixed-exponent test below 572 returns false | An absolute bound on E or an obstruction for unbounded surplus. [Surplus and product proof](../OddPerfect/FiveThirdsSurplusClosure.lean) |

| 1,252nd smallest exponent-two prime divisor | Exact 5 and at most two prime fourth powers | Greater than 1,000 | One finite B independent of N | B has no numerical value in the formal result. The upper bound rules out every support with fewer than 1,252 such primes in the interval | Eliminate those possible sets of divisors or bound their contribution to the divisor sum. [Uniform finite interval](../OddPerfect/FiveThirdsBrunConvergence.lean) |

| Abundancy of components with base above B and exponent length divisible by three | Every perfect N | At least one, the empty product | Below 1+ε for one B depending only on ε | The rest of the components must supply the missing abundancy | A uniform gap below two for a proper subproduct of bounded size. [Uniform tail](../OddPerfect/PerfectBrunTail.lean) |

| Kth smallest exponent-two prime | Every odd perfect N with at most h prime exponents ≥4 and at least K prime exponents equal to 2 | K distinct prime bases must occur | One B(h,K), with arbitrary Euler prime and exponents | The bound applies separately to each fixed K. An unbounded number of components is still allowed | A bound on total rank, or finite elimination covering every possible extension of the bounded primes. [Rank theorem](../OddPerfect/PerfectBoundedRank.lean) |

## Count models

The [strategy review](STRATEGY_REVIEW.md#what-survives-the-calculation) gives the baseline, target-reuse comparison, audited modulo-five cut and an exact unbounded family remaining after all three. An improvement can remove one direction while others remain. A single printed ray is only one witness for the relaxation.

When a two-residue cofactor has at most nine prime divisors and all except 61 are at least 83, at most two are at least 99212. The exponent-four lower index and limiting upper index establish this ceiling over every eligible subset below 239. At least three large residuals from actual components then exclude the least primes 83 and 89 in the external calculation. [Uniform ceiling](../OddPerfect/FiveThirdsTwelveThirdPrime.lean) · [Component tests](FIVE_THIRDS_ABUNDANCY.md#reducing-the-least-ordinary-prime-to-23-or-29)

When 23 occurs, each nonunit length divisor at 23 has a distinct exact-order prime, and each prime-power divisor adds one more. This yields an all-support lower bound. At twelve distinct primes, rank and gcd calculations eliminate three and five large primes, leaving exactly four above $10^8$. The small-prime intervals then give a height bound using the five remaining cofactor primes. [Support bound](FIVE_THIRDS_ABUNDANCY.md#counting-the-prime-factors-forced-by-the-length-at-23) · [Four-large calculation](FIVE_THIRDS_ABUNDANCY.md#exactly-four-primes-above-one-hundred-million-when-23-occurs)

On the same four-large branch the required incoming copies of 23 force a prime of multiplicative order eleven modulo 23 above $10^{155}$ and a lower bound $v\ge23^{11e-480}$, where $e=\nu_{23}(v)$. The independent index height therefore bounds the exponent length by 11676. These two bounds depend on the external prime-length and support replays. [Exact supply calculation](FIVE_THIRDS_ABUNDANCY.md#supplying-the-missing-copies-of-23)
