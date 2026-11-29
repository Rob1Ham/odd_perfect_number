# Branch map: the case tree for `¬ existsOddPerfect`

**This is the unit of progress.** Every hypothetical odd perfect number N = q^a m² (Euler form) falls into the partition nodes below.
- A node is `CLOSED` only when an audited Lean theorem derives `False` on it.
- A node is `CONDITIONAL` when such a theorem exists but takes a named, unproved hypothesis.
- Everything else is `OPEN`.

Restrictions such as floors, counts and residue classes are recorded on the node. When one excludes a slice, record its defining arithmetic hypotheses and the previously surviving family that motivated it. Its parent retains its own status.

Two kinds of node:
- `partition`: the children cover the parent exactly.
- `slice`: a cross-cutting subfamily that is tracked separately because a specific method applies to it.

Rules:
- At most **3** nodes are `active: true`. Each active node names its missing ingredient and owner.
- **Anti-slice-inflation rule:** Partition closures (`kind: "partition"`) and slice closures (`kind: "slice"`) are counted separately. A narrow post-hoc `slice` closure never counts as closing its parent partition node and never resets a parent node's 2-round pivot clock. Any new `slice` node must state the named unbounded family or pre-existing branch subcase it excludes.
- Lean theorems that close or restrict a node cite its `id` in their docstring (`BRANCH_MAP: <id>`).
- The JSON block below is read by `research/tools/evaluate_progress.py` and `research/tools/claims.py`. Keep it valid JSON.

## Overview

```mermaid
flowchart TD
  ROOT["ROOT: odd perfect N = q^a m^2 (OPEN, FROZEN)"] --> A1["A1: a = 1 (OPEN, ACTIVE)"]
  ROOT --> AG["A_GT1: a > 1 (OPEN, ACTIVE)"]
  A1 --> SPF["A1_SPF: sixth-power-free (OPEN, FROZEN)"]
  SPF -.-> HS["A1_SPF_HIGH_SQUARE: all square sources 1 mod 5 and S ≥ 2Q (CLOSED)"]
  A1 --> P6["A1_P6: some p^6 divides N (OPEN)"]
  AG --> SQ["IQ_SQUARE: Euler index a square (CLOSED)"]
  AG --> PS["IQ_PRIME_SQUARE: index = l t^2 (CONDITIONAL)"]
  AG --> MU["IQ_MULTI: >= 2 odd-valuation primes (OPEN)"]
  A1 -.-> G1["slice A1_G1: coprime half-successor (OPEN)"]
  ROOT -.-> PPE["slice IQ_PRIME_POWER_EVEN: i_q = p^(2u) (OPEN)"]
  ROOT -.-> PPN["slice IQ_PRIME_POWER_NONEULER (CLOSED)"]
  ROOT -.-> PPO["slice IQ_PRIME_POWER_ODD (CONDITIONAL)"]
  ROOT -.-> R3["slice RESTRAINED_3FREE (CLOSED)"]
```

## Machine-readable tree

```json
{
  "nodes": [
    {"id": "ROOT", "kind": "partition", "parent": null, "status": "OPEN", "active": false,
     "missing": "FROZEN at Round 2 pivot checkpoint: IDEAS #7 and multi-degree cyclotomic count-LPs killed (NO_GO §8); S = 0 powerful-m non-cardinality mechanisms killed (NO_GO §12).", "owner": "Carbon Strategist",
     "description": "Odd perfect N in Euler form q^a m^2, q ≡ a ≡ 1 (mod 4).",
     "lean": ["euler_form", "fermat_exponent_le_ordinary_pairs", "OddPerfect.FiveThirds.recurring_prefix_of_perfect", "OddPerfect.FiveThirds.recurring_gap_reduction_of_perfect", "OddPerfect.FiveThirds.recurring_quartic_reduction_of_perfect", "OddPerfect.SquareTail.oddPerfectSquareCompletion_eq_some_iff", "OddPerfect.SquareTail.existsOddPerfect_iff_canonicalSquareCompletion_isSome", "OddPerfect.SquareTail.threeFree_tail_eq_denominator", "OddPerfect.SquareTail.threeFree_fixedPart_gt_ten_pow_150", "OddPerfect.FiveThirds.thirteen_direct_square_completion", "OddPerfect.FiveThirds.thirteen_fixedPart_gt_ten_pow_149", "OddPerfect.SquareTail.mem_missingInertPerfectCompletions", "OddPerfect.FiveThirds.sixty_one_four_forces_three_further_large", "OddPerfect.FiveThirds.sixty_one_four_three_length_four_further_large", "OddPerfect.FiveThirds.sixty_one_four_forces_four_further_large", "OddPerfect.FiveThirds.variable_sixty_one_forces_four_further_large", "OddPerfect.FiveThirds.five_thirds_forces_four_high", "OddPerfect.FiveThirds.exact_five_three_squared_forces_three_high", "OddPerfect.FiveThirds.one_sixty_five_external_supplier", "OddPerfect.FiveThirds.five_thirds_unit_length_odd", "OddPerfect.FiveThirds.five_thirds_two_high_remaining", "OddPerfect.FiveThirds.five_thirds_two_high_after_supplier_chains", "OddPerfect.FiveThirds.five_thirds_two_high_fork_restrictions", "OddPerfect.FiveThirds.five_thirds_arbitrarily_close_two_high", "OddPerfect.FiveThirds.FiveThirdsSupplierChain.inert_seed_count", "OddPerfect.FiveThirds.five_thirds_inert_fifth_even", "OddPerfect.finite_of_smooth_square_count", "OddPerfect.FiveThirds.length101_modular_index_gap", "OddPerfect.FiveThirds.FiveThirdsSupplierChain.split_order_bounds", "OddPerfect.FiveThirds.FiveThirdsSupplierChain.sieved_split_surplus", "OddPerfect.FiveThirds.summable_square_sieve_admissible", "OddPerfect.FiveThirds.perfect_length_three_reciprocal_tail", "OddPerfect.bounded_proper_head_gap_rat", "OddPerfect.FiveThirds.finite_bounded_split_of_pointwise_mordell", "OddPerfect.FiveThirds.finite_bounded_split_of_fixed_quintic", "OddPerfect.LengthRemainder.finite_perfect_products", "OddPerfect.SquareTail.existsOddPerfect_iff_fixed_core_all_moduli", "OddPerfect.SquareTail.odd_local_square_tail_iff_of_unit_scale", "OddPerfect.LengthRemainder.all_moduli_iff_odd_perfect_length_completion", "OddPerfect.NeutralQuartic.exists_neutral_quartic_rejecting", "OddPerfect.FiveThirds.five_thirds_fresh_rejection", "OddPerfect.CoreTopology.completable_closed_nowhereDense", "OddPerfect.SquareTail.exists_large_passing_tail_of_coprime", "OddPerfect.QuinticProj.quintic_isProper", "OddPerfect.FiveThirds.infinite_length_family_fixed_prime", "OddPerfect.QuinticScheme.finite_bounded_length_of_quintic_sections", "OddPerfect.FiveThirds.bounded_rank_length_three_components", "OddPerfect.FiveThirds.bounded_rank_square_divisors", "OddPerfect.FiveThirds.perfect_length_three_abundancy_tail", "OddPerfect.FiveThirds.five_thirds_bounded_squares_and_controls", "OddPerfect.FiveThirds.exists_bounded_square_divisors_two_high", "OddPerfect.FiveThirds.five_thirds_two_high_sieved_bounds", "OddPerfect.FiveThirds.FiveThirdsSupplierChain.sieve_avoidance_105", "OddPerfect.FiveThirds.exists_bounded_ordinary_of_summable", "OddPerfect.FiveThirds.finite_bonferroni_upper", "OddPerfect.FiveThirds.boundedSplitExists_iff", "OddPerfect.FiveThirds.five_thirds_finite_tests_maximal_split", "OddPerfect.FiveThirds.length101_minimum_index", "OddPerfect.FiveThirds.five_thirds_no_periodic_repunit_length", "OddPerfect.FiveThirds.FiveThirdsSupplierChain.periodic_repunit_length_unique", "OddPerfect.FiveThirds.five_thirds_three_exponent_ge_106", "OddPerfect.FiveThirds.five_thirds_fixed_exponent_rank", "OddPerfect.FiveThirds.fixedThreeExists_iff", "OddPerfect.FiveThirds.five_thirds_no_three_length_101", "OddPerfect.FiveThirds.odd_abundancy_arbitrarily_close_to_two_real", "OddPerfect.FiveThirds.arbitrary_modulus_five_thirds"], "floors": "N > 10^300, ω ≥ 6, Ω ≥ 37 (frontier: 10^1500, ω ≥ 10, Ω ≥ 101)"},
    {"id": "FIVE_THIRDS_ELEVEN_FOURTHS", "kind": "slice", "parent": "A1", "status": "OPEN", "active": false,
     "description": "Euler component 5 with 3 and 11 both at exact exponent four. The 3^4·11^4 factor chain already occurs in CountChain19.",
     "missing": "Determine whether any positive t has 3221σ(t)=3267t. A prime one modulo three must have exponent at least four. If 3 divides the length at 3221, two distinct primes outside 3221 must have exponents at least four. If 11 divides that length, two named primes have exponents at least six and ten. The 13-divisible class also requires two large exponents. With a single large exponent outside 3221, the exponent at 3221 is at least 16 and each prime two modulo three other than 3221 has even total valuation in the two selected divisor sums. The 17-divisible class requires four primes outside 3221 with exponents at least four, including one to exponent at least ten. A single such prime outside 3221 requires the exponent on 3221 to be at least 18. Existence remains open.",
     "lean": ["OddPerfect.FiveThirds.eleven_prefix_exact_iff", "OddPerfect.FiveThirds.eleven_large_exponent_supplier", "OddPerfect.FiveThirds.eleven_three_unit_large_exponent", "OddPerfect.FiveThirds.eleven_two_large_of_three_dvd_length", "OddPerfect.FiveThirds.eleven_named_primes_of_eleven_dvd_length", "OddPerfect.FiveThirds.eleven_unique_high_product_even", "OddPerfect.FiveThirds.eleven_two_large_of_thirteen_dvd_length", "OddPerfect.FiveThirds.eleven_four_large_of_seventeen_dvd_length", "OddPerfect.FiveThirds.eleven_unique_quartic_101_lifts"]},
    {"id": "FIVE_THIRDS_RECURRING_INTERVAL", "kind": "slice", "parent": "ROOT", "status": "CLOSED", "active": false,
     "description": "N = 5·3²·13²·61⁴·t is perfect. The prime divisors of t are exactly 131, 21491, 29, 251, 5231, u, x, y, P and are all 2 mod 3. Assume 5231 < u < x < y < P, u ≠ 21491 and 5·10⁹ ≤ x < 25·10⁹.",
     "missing": "None for this ordered support and interval. All 394 fourth-prime choices are excluded.",
     "lean": ["OddPerfect.FiveThirds.recurring_prefix_not_perfect"]},
    {"id": "A1", "kind": "partition", "parent": "ROOT", "status": "OPEN", "active": true,
     "description": "Euler exponent a = 1. Then m^2 is odd deficient-perfect with omitted divisor i_q (Tóth pair with prime multiplier q).",
     "missing": "r₀ ∣ m_L eliminated unconditionally (IDEAS #9), and Branch R1 (r₀ ∣ g_R) restricted to r₀ ≡ 1 mod 4, non-Fermat 4ℓ ∣ q − 1, A < r₀^(v_{r₀}(I)), k_R ≤ 2b, and b = 1 ⇒ k_R = 1 (IDEAS #11). All 7 remaining local (R1/R2)×(g_L, g_R) regimes retain abundancy < 2 witnesses (Round 2 pivot budget exhausted for local/valuation attacks).",
     "owner": "Carbon Strategist",
     "lean": ["OddPerfect.FiveThirds.TwentyThreeOrders.witness_order_count", "OddPerfect.FiveThirds.TwentyThreeOrders.cofactor_length_upper", "OddPerfect.FiveThirds.TwentyThreeExponent.witness_exponents", "OddPerfect.FiveThirds.TwelveThirdPrime.small_divisor_of_three_large", "OddPerfect.FiveThirds.TwelveSmallRank.three_large_at_index_12911", "OddPerfect.FiveThirds.five_thirds_thirteen_not_dvd_47_length", "OddPerfect.FiveThirds.five_thirds_thirteen_not_dvd_83_length", "OddPerfect.FiveThirds.TwelveConstruction.candidate_relative_deficit", "OddPerfect.FiveThirds.TwelveCapped.five_thirds_thirteen_of_four_fixed_primes", "OddPerfect.FiveThirds.CharacterRank.exists_nonempty_square_subproduct", "OddPerfect.FiveThirds.CharacterRank.card_le_of_jacobi_bit_certificate", "OddPerfect.FiveThirds.TwelveDisjoint.five_thirds_one_of_three_least_prime_indices_gt_101", "linear_euler_unique_q_source_and_bound", "universal_half_succ_index_gcd_square_parametrization", "linear_euler_unique_source_right_forcing", "linear_euler_right_branch_structure", "two_prime_witness_iff_cofactor", "five_thirds_card_ge_twelve_of_length_fifty_three", "five_thirds_sixty_one_ge_eighty_two_of_card_le_eleven", "five_thirds_sixty_one_ge_one_hundred_six_of_card_le_eleven", "five_thirds_large_eighteenth_lift_of_card_le_eleven", "cofactor_two_odd_fifth_targets", "length_one_hundred_seven_two_targets", "checked_eighteen_copy_component", "forty_one_at_most_two_large_primes", "eighteen_copy_supplier_excluded_at_length_107", "five_thirds_at_most_two_primes_above_ten_pow_seventeen", "five_thirds_length_107_excluded", "five_thirds_sixty_one_exponent_range_of_card_le_eleven", "five_thirds_sixty_one_bounded_exponent", "five_thirds_sixty_one_prime_length", "five_thirds_sixty_one_length_mem_candidates", "five_thirds_sixty_one_length_mem_rank_candidates", "five_thirds_ochem_length_excluded", "five_thirds_sixty_one_length_mem_published_candidates", "five_thirds_sixty_one_length_mem_height_candidates", "five_thirds_length_above_2819_has_billion_output", "cofactor_prime_length_low_lift", "cofactor_length_233_two_distinct_primes", "cofactor_sixty_one_sieve_residue_count", "twenty_three_four_o_one_third_prime_gt", "joint_supplier_forces_two_targets", "cofactor_exponents_mod_six", "sixty_one_exponent_four_or_ge_fifty_two", "tabulated_length_not_dvd", "fifty_two_external_supply", "joint_supplier_residue_one_multiplicity", "residual_return_exponent_gap", "residual_return_demand_fifty_one", "residual_small_support_extremes", "residual_prime_gt_ten_pow_thirty_one", "five_thirds_fourth_card_ge_twelve", "five_thirds_fourth_card_ge_thirteen_of_check", "eight_prefix_regions", "five_thirds_fourth_card_ge_fifteen_of_257", "five_thirds_fourth_card_ge_fifteen_of_65537", "eight_remaining_prefixes", "five_thirds_fourth_card_ge_thirteen_of_forty_checks", "twenty_nine_length_prime_divisor", "five_thirds_twenty_nine_exponent_gap", "twenty_nine_component_output_ge_227", "five_thirds_fourth_card_ge_thirteen_of_29_length19", "five_thirds_fourth_card_factors_ge_207_of_29_of_card_le_twelve", "five_thirds_fourth_card_ge_fourteen_of_251_length29", "five_thirds_fourth_251_exponent_ge_thirty_of_card_le_thirteen", "five_thirds_fourth_card_ge_thirteen_of_remaining_checks"],
     "restriction_5": "With Euler component 5 and exactly two primes one modulo three in N/5, the exponent at 61 is four, 52, or at least 106. At most eleven distinct prime divisors of the original number force the exponent plus one at 61 to be a prime in an explicit Lean list of 347 from 233 to 10733 after the supplier-height, residual interval and forbidden-factor checks. The full arithmetic replay excludes every length in this eleven-prime two-residue slice. Its terminal checks still await Lean integration. At twelve primes an exact external arithmetic replay excludes joint divisibility by 41 and 47. Every one of the 544 pairs fails the five-source character test. The complete external companion replay excludes 41 itself under the twelve-prime cap. With the same twelve-prime cap the external component replays force 23 to divide d. Exactly four cofactor primes exceed 100000000 by external computation. After the published-factor and 23-adic supplier checks on the four-large branch, the length at 23 is one of 787 primes from 499 through 11657. One contributing prime of order eleven modulo 23 exceeds 10^155. Lean bounds the number of nonunit and prime-power divisors of this length at all support sizes and bounds the length by 149561 under the twelve-prime cap. The all-support Lean theorem forces exponents at least 30 at 23 and 106 at 61. Consequently the two-residue branches with exact exponent four or 52 at 61 require at least thirteen distinct primes, using the external replays. The subset certificate for the large-prime upper bound applies uniformly when all ordinary bases are at least 83. Lean proves the thirteen-prime implication when 47, 2063 and 3329 also occur. At all support sizes the published component factors at 47 and 83 rule out lengths divisible by 13 at those bases. The exponent is four modulo six. Length multiples of 107 are excluded. At most three cofactor primes exceed 600000000 and at most two exceed 10^17, including an order-five supplier p above 10^32 with 61^18 dividing p^5−1. All cofactor exponents are zero or four modulo six. At any exponent of 61, fourteen specific base and length-divisor combinations are excluded by tabulated prime factors. At exact 61^4, a cofactor with at most nine distinct primes must supply at least 51 copies of 21491 and contains a prime above 10^31. The exact-four branch requires at least twelve distinct primes in the original number, and at least fifteen if either 257 or 65537 occurs. At 29 the exponent is 18 or at least 96, and every prime dividing its divisor sum is at least 227, for any exponent of 61. At exact fourth power, a length multiple of 19 at 29 requires thirteen distinct primes, a length multiple of 29 at 251 requires fourteen, and 29 at twelve distinct primes requires 207 total factors with multiplicity. Four of the forty pair checks have kernel certificates, leaving 36 explicit checks for thirteen distinct primes. When 23 divides d and 5d has at most thirteen primes, Lean forces an actual order-eleven supplier p with 529 dividing p^11−1. In the external four-large-prime calculation two distinct large primes lie outside the prime-length component at 23. The restricted factor budget excludes 18 published rows and 128 disjoint support-conditioned rows. The external four-large calculation excludes the first additional small primes 401 and 521. Larger prime supports and the higher-exponent branch remain open."},
    {"id": "A1_SPF", "kind": "partition", "parent": "A1", "status": "OPEN", "active": false,
     "description": "Sixth-power-free (forces a = 1; every other exponent is 2 or 4; least prime ≥ 53).",
     "lean": ["sixth_power_free_euler_exponent_one", "sixth_power_or_large_support", "sixth_power_free_oneModThreeLarge_ge_80", "OddPerfect.SquareOutputCapacity.sixth_power_free_square_output_capacity", "quartic_chain_mod_five_target_reuse"],
     "floors": "ω ≥ 443, Ω ≥ 1179, N > 10^3136, |Q13| ≥ 80, E ≥ 221",
     "missing": "FROZEN at Round 2 pivot checkpoint: 5 D_all ≥ 4k − 2 proved, but Ray_18 (364-var integer + bipartite log-height witness at ω = 1800) and lower-square-count (k ≥ m - 2) survive every linear count, residue, complete-factorization, and log-height LP (NO_GO §§11, 13).",
     "owner": "Carbon Strategist"},
    {"id": "A1_SPF_HIGH_SQUARE", "kind": "slice", "parent": "A1_SPF", "status": "CLOSED", "active": false,
     "description": "All exponent-two prime sources are 1 mod 5 (U = 0) and their number S is at least twice the number Q of exponent-four primes that are 1 mod 3.",
     "lean": ["OddPerfect.SquareOutputCapacity.no_high_square_count_of_all_one_mod_five"]},
    {"id": "A1_P6", "kind": "partition", "parent": "A1", "status": "OPEN", "active": false,
     "description": "a = 1 and some prime p has p^6 | N."},
    {"id": "A1_G1", "kind": "slice", "parent": "A1", "status": "OPEN", "active": false,
     "description": "a = 1 and gcd((q+1)/2, i_q) = 1 (coprime half-successor): u² = W σ(h²), σ(u²) = W(2h² − 1).",
     "lean": ["linear_euler_coprime_half_succ_quotient_system"],
     "missing": "A descent (strictly smaller solution of the same system) or a size contradiction on (h, u, W).",
     "owner": "Carbon Strategist"},
    {"id": "A_GT1", "kind": "partition", "parent": "ROOT", "status": "OPEN", "active": true,
     "description": "Euler exponent a > 1. Split by the odd-valuation primes of the Euler index I = σ(m²)/q^a.",
     "lean": ["high_euler_half_sum_not_square_of_prime_power_fermat", "OddPerfect.Euler293.no_length253", "OddPerfect.Euler293.small_lengths_at_three", "OddPerfect.Euler293Divisibility.exclusion_iff_all_prime_surplus", "outside_293_supply_at_least_four", "outside_three_supplier_of_seventeen", "two_outside_primes_of_seventeen"],
     "restriction_293": "At 293^5, e=v_3(N) is 2, 6, or even e>6 with gcd(e+1,15)=1 and 253 not dividing e+1. The normalized divisor sum still requires a prime with excess multiplicity for every remaining multiplier. At exact 3² with 53 present, at least four copies of 293 come from outside 53 and 86143. If 17 divides N, two distinct prime divisors are one modulo 17 outside {3,7,17,19,79,293,1093,86143} for every exponent at 3.",
     "missing": "Subcase A ((q^d+1)/2 = □, prime and composite d) isolated to the explicit external modular-forms prerequisite PrimePowerFermatObstruction (Ivorra 2003, Acta Arith. 108(4); Bennett–Skinner 2004, Canad. J. Math. 56(1), Prop. 8.1 — absent from pinned Mathlib). Subcase B ((q^d+1)/2 ≠ □) forces d.Prime unconditionally at |oddVal(I)| = 2, but prime-d Subcase B retains local witnesses (17, 13, 7) and (293, 5, 3) (NO_GO §10).",
     "owner": "Carbon Strategist"},
    {"id": "IQ_SQUARE", "kind": "partition", "parent": "A_GT1", "status": "CLOSED", "active": false,
     "description": "I is a square.", "lean": ["euler_index_not_square_of_exponent_gt_one"]},
    {"id": "IQ_PRIME_SQUARE", "kind": "partition", "parent": "A_GT1", "status": "CONDITIONAL", "active": false,
     "description": "I = ℓ t² with ℓ prime; reduces to q^d + 1 = 2y², d = (a+1)/2 prime ≥ 17.",
     "lean": ["euler_index_ne_prime_mul_square_of_fermat_obstruction"],
     "hypothesis": "ExceptionalFermatObstruction (OddPerfect/ExceptionalFermatReduction.lean)",
     "note": "Residue sieves cannot finish ((q,y) = (1,1) survives every modulus; NO_GO §2). Hirakawa Lemma 2.5 supplies the published result. The local Lean reduction retains an explicit premise."},
    {"id": "IQ_MULTI", "kind": "partition", "parent": "A_GT1", "status": "OPEN", "active": false,
     "description": "I has at least two primes of odd valuation.",
     "lean": ["two_odd_valuations_nonsquare_half_sum_forces_prime_half_length"],
     "missing": "Subcase A ((q^d+1)/2 = □) conditionally closed on PrimePowerFermatObstruction; Subcase B unconditionally forces d.Prime when |oddVal(I)| = 2, but prime-d Subcase B is locally unobstructed (witnesses (17, 13, 7) and (293, 5, 3), NO_GO §10)."},
    {"id": "IQ_PRIME_POWER_NONEULER", "kind": "slice", "parent": "ROOT", "status": "CLOSED", "active": false,
     "description": "Some non-Euler component index i_r (r ≠ q) is a prime power.",
     "lean": ["component_prime_power_index_euler_only_and_septuple_lift"]},
    {"id": "IQ_PRIME_POWER_ODD", "kind": "slice", "parent": "ROOT", "status": "CONDITIONAL", "active": false,
     "description": "Euler index i_q = p^j with j odd.",
     "hypothesis": "ExceptionalFermatObstruction (componentIndex_ne_odd_prime_power_of_fermat_obstruction)"},
    {"id": "IQ_PRIME_POWER_EVEN", "kind": "slice", "parent": "ROOT", "status": "OPEN", "active": false,
     "description": "Euler index i_q = p^(2u) (forces a = 1, q = σ(p^(2u)), q + 1 = 2s², σ(s²) = p^(2u)).",
     "lean": ["even_prime_power_component_size_gt_ten_pow_353234555955090756", "even_prime_power_component_base_lt_six_pow", "even_index_base_subexponential"],
     "floors": "2u ≥ 1.3·10^16, p ≥ 10^27, ≥ 13 repunit bases",
     "missing": "A descent or an upper bound on u quantitatively incompatible with the known p-bounds.",
     "owner": "Carbon Strategist"},
    {"id": "RESTRAINED_3FREE", "kind": "slice", "parent": "ROOT", "status": "CLOSED", "active": false,
     "description": "3 ∤ N and at most one non-Euler prime r ≠ 3 with exponent ≥ 4.",
     "lean": ["two_le_largeSources_of_three_free"],
     "note": "Ochem–Zelinsky §2 covers one exceptional even exponent, Steuerwald covers zero. The local proof is an alternative derivation."},
    {"id": "RELATED", "kind": "slice", "parent": null, "status": "OPEN", "active": false,
     "description": "Results on neighbouring classes (near-perfect, deficient-perfect, harmonic, spoofs). Not part of the case tree."}
  ]
}
```

## How a node changes status

1. A Lean theorem with conclusion `False` (or `x ∉ node`) under exactly the node's hypotheses passes `lake build && lake lean research/Audit.lean`.
2. `neon-auditor` confirms that the theorem's hypotheses match the node description word for word.
3. The Strategist updates the JSON above, adds the theorem to [claims_registry.json](claims_registry.json), and records the change in [LEDGER.md](LEDGER.md) under **Branch impact**.
