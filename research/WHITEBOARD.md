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

<a id="the-eleven-prime-case-at-exponent-106"></a>

### Prime lengths at 61 in the eleven-prime branch

Let $d>0$ satisfy $3\sigma(d)=5d$. Assume at most two distinct prime divisors of $d$ are one modulo three and $5d$ has at most eleven distinct prime divisors. For $L=v_{61}(d)+1$, twenty more residual interval exclusions and twenty-four additional forbidden prime factors reduce the previous Lean list from 401 to 357. The endpoints remain 233 and 11003. The twenty-four factors also exclude every multiple of their indices at arbitrary support size in the two-residue branch. [Candidate theorem](../OddPerfect/FiveThirdsResidualLengthCandidates.lean) · [Forbidden factors](../OddPerfect/FiveThirdsAdditionalLengthFactors.lean)

An exact integer replay reduces the earlier 369 lengths to 207 before the separate check at 569. Of the 120 previously surviving lengths with one named output, all force two further distinct outputs besides the large supplier. Ordinary component intervals and exact small divisor sums exclude 101. The other 19 require 23 at exponent at least 24, and its possible divisor sums exclude them. For example, length 443 forces 14177, and the only remaining ordinary support at the billion cutoff is 23, 419, 13829 and 14177. The 47 additional prime factors cover 42 further lengths. [One-output replay](tools/five_thirds_one_output_family.py) · [Complete arithmetic replay](tools/five_thirds_bounded_lengths.py)

Lean also bounds the fourth-largest cofactor prime by 600 million for every admissible exponent at 61. For each of the seven smallest lengths at that step, 569, 587, 641, 647, 659, 887 and 941, an additional exact replay forces the geometric sum to be $q^a r^b$ for two distinct primes above a billion. Both differ from the large supplier. One multiplicity is even and one is odd. The least case requires the supplier to lift to at least height 456 before its possible divisibility is ruled out. [Fourth-prime theorem](../OddPerfect/FiveThirdsFourBillionPrimes.lean) · [Two-factor replay](tools/five_thirds_two_factor_lengths.py)

At 569 the progression-product gcd is one through 1221918195713. All 425076 finite components transfer the 4080 supports from 233, and all 26659 exponents at 23 fail. This leaves 206 lengths in the arithmetic replay, starting at 587.

**Next decision.** Compare the required supplier lift with the actual upper bound on the component for the remaining lengths. Its fourth power and its divisor sum together impose a stronger size test than the exponent at 61 alone. On the Lean side, length 443 admits a shorter prime-floor certificate through one million, after which 39 supports remain for the component at 23. More than eleven prime divisors, additional primes one modulo three, and other Euler components remain open. [Transfer at 383](tools/five_thirds_length383.py) · [Primary literature comparison](FIVE_THIRDS_PRIOR_ART.md#residual-primes-and-further-factors-at-61)

### Constructive five-thirds search

The fixed-part decision now determines every possible coprime product of distinct prime squares completing any specified $S>1$ to an odd perfect number. In the $3^4,11^4$ branch, 17 dividing the length at 3221 requires four high exponents outside 3221. A single high exponent outside 3221 requires $E≥18$. The remaining constructive question is how to choose or exclude whole families of specified parts $S$. Test candidate-dependent prime factors of the reduced denominator for incompatibility with square components. A fixed upper bound on $S$ would cover only a finite part of the existence question. [Fixed-part algorithm](SQUARE_COMPLETIONS.md) · [Residual-prime proof](FIVE_THIRDS_MORDELL_RESEARCH.md#which-two-components-can-supply-the-remaining-primes)

In the three-free branch the canonical square cofactor and its divisor sum are now two explicit gcd quotients, and the specified part exceeds $10^{150}$. For five-thirds with $3^2$ and $13^2$ exact, shifting $13^2$ to the specified part gives the same direct decision and excludes all original canonical parts through $10^{149}$. One further missing prime power of base two modulo three can be recovered from the known divisor sum even without a condition on the three-part. At 101 the separate single-quartic test removes 400 base classes. In Cohen's exact-$61^4$ case the verified lower bound is now three further exponents at least four without any bound on support. The next question is whether an exact count of three can satisfy the valuations at both 131 and 21491. Test the possible supply from the same component before splitting that case. [Five-thirds reconstruction](SQUARE_COMPLETIONS.md#direct-reconstruction-for-the-five-thirds-case) · [Fourth-power count](FIVE_THIRDS_MORDELL_RESEARCH.md#four-prime-fourth-powers-when-61-has-exponent-four) · [Quartic restriction](FIVE_THIRDS_MORDELL_RESEARCH.md#a-uniform-quartic-restriction-in-the-3221-branch)

The integrated length-three theorem now forces five distinct prime fourth powers if $3∣v_{21491}(N)+1$. For the remaining exact-three configurations, compare the full divisor-sum ratio with the maximum contribution of small and large prime squares. The two possible higher components already identified are 21491 and one of 131 and 17293. [Audited length class](../OddPerfect/FiveThirdsSixtyOneFourthLengthThree.lean) · [Square-component calculation under review](IDEAS.md#testing-all-configurations-with-exactly-three-further-high-exponents)

The exact $5,3^2,13^2,61^4$ case now requires four further distinct prime fourth powers, with no length hypothesis at 21491. The next exclusion test allows the exponent $E$ at 61 to vary with $5∣E+1$. The small-square catalogue still suffices in the arithmetic replay. The outstanding proof must control unbounded powers of 61 in all the square outputs. The construction track can still reconstruct a unique square cofactor from a specified higher part. Return to it when that higher part can be pinned down or generated as a complete family. [Verified case](FIVE_THIRDS_MORDELL_RESEARCH.md#five-prime-fourth-powers-for-the-full-exact-prefix) · [Variable-exponent calculation](IDEAS.md#removing-the-fixed-exponent-at-61) · [Construction method](SQUARE_COMPLETIONS.md#direct-reconstruction-for-the-five-thirds-case)

The five-prime fourth-power bound now covers all $E=v_{61}(N)$ with $5∣E+1$ and every other case containing 131 and 21491. The next target keeps just the exact components at 5, 3 and 13. For one further high prime the two-sided abundancy test has a uniform gap. For two, the omitted larger prime and its square sources have a bounded contribution. A forced supplier of 5 then offers a finite family of candidate higher parts for the construction test. The numerical exclusion requires its own Lean proof and audit. [Audited result](FIVE_THIRDS_MORDELL_RESEARCH.md#five-prime-fourth-powers-when-the-exponent-at-61-varies) · [Current proof target](IDEAS.md#how-many-high-exponents-are-needed-without-fixing-any-more-primes)

The exact 5, 3², 13² branch now requires four prime fourth powers at every exponent at 61. The next test removes the condition on 13 and asks whether three prime fourth powers still follow from just exact 5 and 3². A separate mathematical review and independent trial-division replay verified the 46 possible supplier exclusions for the proposed higher-13 argument. The full project audit for that implication is pending. [Audited four-prime result](FIVE_THIRDS_MORDELL_RESEARCH.md#four-prime-fourth-powers-from-the-exact-components-at-5-3-and-13) · [Proposed higher-13 proof](IDEAS.md#removing-the-exact-exponent-at-13-from-the-three-prime-fourth-power-bound)

The target with no condition on the exponent at 13 is verified. The remaining two-high family has exact 5 and at least 3⁴. Two directions address it without fixing any further exponents. A factor 11 would require a third high prime to supply 11. Independently, the residue modulo three after removing all powers of three should force a high prime one modulo three even without a cap on the number of high primes. Separate review passed both informal arguments. The 165-divisibility opening is already in Zelinsky's work. [Audited two-component theorem](../OddPerfect/FiveThirdsHigherThirteenClosure.lean) · [Proof targets](IDEAS.md#a-factor-of-11-when-the-exponent-at-3-is-at-least-four) · [Published opening](https://math.colgate.edu/~integers/z59/z59.pdf#page=15)

A test at any fixed list of moduli can pass on arbitrarily large, strictly deficient two-base squares. Direct the next round toward actual prime outputs. The two-high family has a single supplier p≡1 modulo 15 besides the prime 3. A numerical calculation and independent check connect every candidate p≤10000 to 7 or 11 using its fifth cyclotomic block and successive square sums. An unbounded strategy would bound the total abundancy of possible square factors after excluding primes whose square sums force 7. A sufficiently small effective numerical ceiling is still missing. [Current verified reduction](../OddPerfect/FiveThirdsTwoHighRemaining.lean) · [Proposed prime chains](IDEAS.md#testing-the-actual-fifth-block-supplier-after-the-two-high-reduction)

The 13 and 61 exclusions and the supplier interval through 10000 have passed the project audit. The unresolved question under a cap of two fourth powers is whether the remaining square components can supply enough abundancy. Compare a direct test of the smallest square factors with construction attempts that pass the balance at a finite set of moduli. [Verified reduction](../OddPerfect/FiveThirdsSupplierChainClosure.lean)

The two-fourth-power case now requires at least 161 distinct prime divisors and an exponent length at 3 with no prime factor below 101. The finite sieve through ten million leaves too much possible abundancy. A deficient candidate passes the fixed tests to within five trillionths of the target, then fails at its own large prime. Pursue a general approximation theorem on this shape and a proof using primes selected from the actual component outputs. [Exact exclusions](../OddPerfect/FiveThirdsForkClosure.lean) · [Replays](FIVE_THIRDS_MORDELL_RESEARCH.md#a-deficient-candidate-within-five-trillionths-of-the-target)

Fixed-modulus balance plus an arbitrarily accurate index can be satisfied by deficient examples even with exactly two high primes and the exact incoming valuations at 3 and 5. Shift the proof search to a prime identified from the actual fifth block: an inert divisor with odd multiplicity can force a larger prime in the same exponent length unless the 3-component supplies it. The terminal prime, if forced, provides a candidate-specific test beyond the fixed-modulus construction. [Verified limit of the previous method](../OddPerfect/FiveThirdsNearIndex.lean) · [Next arithmetic test](IDEAS.md#can-a-missing-inert-prime-force-larger-divisors-of-the-same-exponent-length)

The two-high exact-five family is finite at each fixed exponent E at 3. The length-101 contradiction removes E=100 and all multiples of 101 in E+1. To address unbounded E, test whether adaptive prime-divisor constraints persist along the remaining lengths. In parallel, compare the broader family at bounded counts of high primes against uniform bounds for solutions of the S-unit equation. The proposed generalization requires a separate proof. [Finite decision](../OddPerfect/FiveThirdsFixedExponentClosure.lean) · [Generalization under investigation](IDEAS.md#fixed-numbers-of-high-primes-with-any-euler-component)
