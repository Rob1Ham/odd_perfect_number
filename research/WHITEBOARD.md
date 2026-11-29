# Whiteboard: current mathematics only

Keep this file under about 120 lines. It holds the settled framework and the **current** sketches. Clear finished material every round: proven results go to [CLAIMS.md](CLAIMS.md) and [LEDGER.md](LEDGER.md), dead ideas go to [NO_GO.md](NO_GO.md), candidate ideas live in [IDEAS.md](IDEAS.md). The previous whiteboard, with the Waves 1–Q lock-in list, is archived at [archive/WHITEBOARD_2026-11-27.md](archive/WHITEBOARD_2026-11-27.md).

---

## 1. The closed equation

Write N = q^a ∏_{p∈S∖{q}} p^{e_p} (Euler form, q ≡ a ≡ 1 mod 4, e_p even). Perfection is

$$2\,q^a\!\!\prod_{p\in S\setminus\{q\}}\! p^{e_p} \;=\; \prod_{p\in S}\;\prod_{\substack{d\mid e_p+1\\ d>1}} \Phi_d(p).$$

If r divides Φ_d(p) with d > 2, then either r ≡ 1 (mod d), or r is the largest prime factor of d and r ∥ Φ_d(p).

Component index: i_p = σ(N/p^{e_p})/p^{e_p} = 2N/(p^{e_p}σ(p^{e_p})). Conservation law: Ω(i_p) + e_p + Ω(σ(p^{e_p})) = 1 + Ω(N).

## 2. The non-spoofable properties

A proof must use at least one property that spoofs violate (see gate G1):

- **I1. Primality of the bases.** Spoofs use composite bases (Descartes: 22021 = 19²·61) or negative bases (Voight: −127).
- **I2. Closure with exact valuations.** Every odd prime factor of each σ(p^{e_p}) lies in S. Divide the Euler block by 2. The resulting blocks multiply to N, and their incoming valuations at each r in S sum to e_r. Spoofs leak prime factors outside the base set.
- **I3. Abundancy balance.** ∏ σ(p^e)/p^e = 2, hence ∑ 1/p < log 2 < ∑ 1/(p−1). On its own this is satisfied by spoofs; it is useful only combined with I1/I2.
- **I4. Prefix-gap rigidity.** No proper sub-product of local abundancies hits a forbidden rational target (`Dickson.lean`, `NearPerfectFinite.lean`).

The count models omit some relations between a source and its actual target primes. The modulo-five test uses such a relation and still admits an unbounded count family.

## Counterexample filter bank

Every candidate global lemma is tested against these (gate G1):

1. **Descartes spoof** `198585576189 = 3²·7²·11²·13²·19²·61`, formal base `22021`. It passes Euler form, Touchard, 105 ∤ N and formal balance. It fails primality of 22021, the fourth-power requirement and Ore harmonicity.
2. **Voight negative-base spoof** `3⁴·7²·11²·19²·(−127)`.
3. **BYU primitive odd spoofs.** All 21 with fewer than seven bases, plus the infinite families (Andersen et al., *Odd, spoof perfect factorizations*, J. Number Theory).
4. **Tóth / deficient-perfect cofactor** `(9018009, 819)`, multiplier 22021. At a = 1, m² is odd deficient-perfect with omitted divisor i_q.
5. **Johnson near-perfect** `173369889 = 3⁴·7²·11²·19²`, σ(n) = 2n + 2751903.
6. **Local cycles** `3 → 11 → 7 → 3` and `7² → 19, 19⁴ → 151, 151² → 7`. They cycle locally only because they leak primes (13, 19, …).
7. **Quartic-chain controls** w = 4153 and w = 22639. Both give a prime s = Φ₅(w), and 73 divides s²+s+1 to the first power in both chains. This is local reuse of a target (27 Nov assessment).
8. **Shared Φ₃/Φ₅ target** 31 | Φ₃(191) and 31 | Φ₅(97).

## 3. Known reformulations (not routes)

The bridges B1 (cap on ω), B2 (cap on i_p) and B3 (cap on Ω(i_p)) are correct implications (`not_existsOddPerfect_of_*` in `GlobalObstruction.lean`). Each cap would imply finiteness. The formal reductions separately require an emptiness proof up to the resulting bound. Its feasibility depends on the cap and the method. See NO_GO §1.

## 4. Current sketches

For abundancy $5/3$ at exact $61^4$, the residual cofactor must return 51 copies of 21491 whenever it has at most nine prime divisors. The original integer has at least twelve distinct primes. To certify the proposed thirteenth, check the remaining finite trees with five free prime bases. At nine residual primes, determine the contributions of the largest component and the resulting residue classes. The next possible exponent, 52, requires 51 outside copies of 61. For Question 10 the even-gap argument now works at arbitrary output size. The odd-gap case and exponents above the fivefold bound remain. [Research questions and controls](FIVE_THIRDS_ABUNDANCY.md#where-the-proof-stops)

For the fixed Euler component $293^5$, the remaining task is to produce a prime with an excessive divisor-sum valuation from each complete candidate. The worked cases at $v_3(N)=2,6$ and the excluded family $253\mid v_3(N)+1$ are recorded in [the factor-chain report](EULER_293_FACTOR_CHAINS.md). The parent partition is still open.

Round 2 completed two audited structural reductions and froze both count-LP/elementary global tracks after exhaustive refutations (see [NO_GO.md](NO_GO.md) §§8–13, [IDEAS.md](IDEAS.md)):
- **`A1` (OPEN, active):** `OddPerfect/LinearEulerRightSourceForcing.lean` eliminates `r₀ ∣ m_L` unconditionally across all `g ≥ 1`, and `OddPerfect/LinearEulerRightBranchStructure.lean` restricts Branch R1 (`r₀ ∣ g_R ⇔ r₀ ∣ (q+1)/2`) to `r₀ ≡ 1 mod 4` (`r₀ = 3 ⇒ q ≡ 1 mod 12`), non-Fermat `4ℓ ∣ q − 1`, `A < r₀^(v_{r₀}(I))`, `k_R ≤ 2b`, and `b = 1 ⇒ k_R = 1`. All 7 remaining local `(R1/R2)×(g_L, g_R)` regimes admit exact-`Fraction` abundancy `< 2` witnesses; closing `A1` requires a genuine non-local Diophantine descent on `(h₀, u₀, g_L, g_R, W_R)`.
- **`A_GT1` (OPEN, active):** `OddPerfect/HighEulerHalfSumReduction.lean` conditionally closes the entire Subcase A (`(q^d + 1)/2 = □`, prime and composite `d`) across `A_GT1` on `PrimePowerFermatObstruction` (externally Ivorra 2003 / Bennett–Skinner 2004 modular forms, absent from pinned Mathlib), and unconditionally forces `d.Prime` on Subcase B (`¬ IsSquare ((q^d + 1)/2)`) of `I = ℓ₁ ℓ₂ t²`. Prime-`d` Subcase B retains local abundancy/Jacobi witnesses `(17, 13, 7)` and `(293, 5, 3)` (`NO_GO §10`).
- **Frozen tracks (`ROOT`, `A1_SPF`):** `ROOT` is frozen (`NO_GO §§8, 12`: `S = 0` powerful-`m` barrier); `A1_SPF` is frozen (`NO_GO §§11, 13`: `Ray_18` 364-var integer + bipartite log-height witness at `ω = 1800` and `lower-square-count` survive every linear count, residue, complete-factorization, and log-height LP).

On the Euler-component 5 branch, the next kernel target is the remaining ordered pairs for a twelve-prime candidate. The largest outstanding interval computation starts with 29 and 251. The exact-four factor and exponent constraints are recorded with their hypotheses in the [working note](FIVE_THIRDS_ABUNDANCY.md#what-the-exponents-at-29-and-251-force). At exact exponent 52 at 61, an independent direction is to combine the demand for 51 copies of 61 with the fifth-power roots modulo powers of 61 to bound a second outside prime. The [formal starting theorem](../OddPerfect/FiveThirdsFiftyTwo.lean) gives the outside valuation demand.

**First decision under the two-sided research goal, 28 November 2026.** At exact exponent 52 on 61, test whether one outside prime can supply eleven copies of 61 through its fourth power. Lifting every nonidentity fifth root from 61 through its eleventh power gives the least eligible prime base 45889944354325354487. Its fourth-power divisor sum supplies exactly eleven, so a bound of ten from this local test fails. The same sum contains the prime 383737591, which is one modulo three and differs from 13 and 61. Since the base has order five modulo 61, any exponent at which it supplies 61 also forces 383737591. This excludes the base as a supplier in the two-residue-prime case. Its presence with a different exponent remains possible. Independent arithmetic and Lucas primality certificates support this deduction. It awaits Lean formalization. [Reproducible supplier test](tools/five_thirds_split_controls.py)

The first two generations of the supplier $2076347019070773114860279$ can have every required output in the allowed residue classes. The exact $65/61$ index still restricts how many additional primes must occur. This ends the search for a universal forbidden factor in the first divisor sum. Combine the required large supplier with the exact product of the remaining components. The separate exact-four case retains its 36 pair checks. [Supplier replay](tools/five_thirds_split_controls.py) · [Remaining exact-four checks](../OddPerfect/FiveThirdsRemainingChecks.lean)

The ordered $29,251,5231$ prefix is closed for $5·10^9 ≤ x < 25·10^9$. The Lean theorem covers all 394 fourth primes. The largest other prefix in the exploratory minimum-29 enumeration is $29,251,5237$ with 80 assignments. Certifying coverage across other prefixes would address a larger part of the interval. [Scope and certificate](FIVE_THIRDS_MORDELL_RESEARCH.md#complete-exclusion-of-the-recurring-prefix)

### The eleven-prime case after the length-53 calculation

The public length-53 proof forces twelve distinct prime divisors in $5d$ under the two-residue-prime hypothesis. Together with the exact-four proof and the published factors at lengths 13, 59 and 71, any surviving witness with at most eleven distinct prime divisors has $v_{61}(d)\ge82$. The first exponent left by that theorem is 82. At its length 83, the Millennium table lists a 131-digit composite cofactor. The 2011 archive supplies a further factor. Exact division leaves a 72-digit prime one modulo three whose certificate is already in the repository. Reuse it to exclude multiples of 83. At length 89 the Millennium table also gives an eligible forbidden output, designated as a 155-digit prime. At length 107 the entire geometric sum is a published 190-digit prime congruent to two modulo three, so a first-step residue test permits this case. [Length-53 count and exponent bound](../OddPerfect/FiveThirdsLength53Count.lean) · [Published factor tables](https://maths-people.anu.edu.au/~brent/pub/pub200.html)

**Next exclusion test.** Try to use the 61-adic demand for all surviving exponents, including lengths coprime to 53. At most eleven primes in $5d$ leave at most seven bases after removing $3,5,13,61$. If every nonidentity supplier has $v_{61}(p^5-1)\le11$, then with $j$ of those bases one modulo 61 the same primitive-divisor count bounds the total by $j^2+(7-j)(11+j)=77-4j\le77$. The required supply at exponent 82 or above is at least 81. Verify in Lean that this forces a large supplier for all seven-base cases, then determine whether the length-83 outputs and the remaining abundancy can coexist. This proposed extension has only been checked on paper and in exact integer arithmetic. The constructive alternative is to test genuine completions of the surviving residue-compatible suppliers with the denominator search below. [Existing five-base proof](../OddPerfect/FiveThirdsFiftyTwoCapacity.lean) · [Supplier controls](tools/five_thirds_split_controls.py)

### Constructive five-thirds search

The bounded forced-prime search recovers every witness in its stated range, including the control whose primes must be selected out of order. In the $3^4,11^4$ branch a prime one modulo three must have even exponent at least four. If 3 divides the length at 3221, two distinct residual primes outside 3221 have exponents at least four. If 11 divides that length, the two named outputs require exponents at least six and ten. The next test considers every length at once under the single-large-prime hypothesis. For the prime $h=3489864759834680150915460285997666148476339$, $σ(h^4)$ supplies exactly two factors of 11 and eleven of 3221, as required locally at $E=12$. It also contains 761 exactly once. Check in Lean whether the complete residual balance forces an even number of copies of every prime that is two modulo three other than 3221. [Constructive research record](FIVE_THIRDS_MORDELL_RESEARCH.md#a-second-constructive-target-with-exact-components) · [Prior factorization, proof tree row 7303](https://maths-people.anu.edu.au/brent/pd/rpb116p.pdf#page=112)
