# Goal: exclude the Euler component 293⁵

Prove in the pinned Lean project that no odd perfect number has Euler component exactly 293⁵. The target proposition is

```lean
¬ ∃ m : ℕ, Odd m ∧ ¬ (293 ∣ m) ∧ Nat.Perfect (293 ^ 5 * m ^ 2)
```

## Starting point

Use the current working tree, including the [research note](GALLARDO_HIRAKAWA_COHEN.md), the [standalone supplier theorem](Euler293Supplier.lean), and [NO_GO §14](NO_GO.md). Replay `python3 research/tools/euler293_check.py` and `lake env lean research/Euler293Supplier.lean` from the repository root. The note distinguishes the written deductions from the Lean-checked statements.

Let $K=79\cdot86143$. An actual candidate gives $m=399Kt$ and
$$
\sigma((399Kt)^2)=293^5Kt^2,
$$
where $t$ is positive, odd and coprime to 293. Allow $t$ to share primes with $399K$, and allow arbitrarily many primes and arbitrarily large exponents. Prove the implication from the candidate to any reduction used in the final Lean proof.

## Research order

1. **Start with $v_3(N)=2$.** Use the forced divisibility $13^2\cdot7\cdot19\cdot79\cdot86143\mid t$. Seek a rule that selects a prime $r$ from the actual factorization and proves that its valuations on the two sides of the equation differ. In the two saved examples, every prime of $\sigma(7^{306})$ is missing. Stress-test any generalization on multipliers that absorb those primes or change the exponent of 7.
2. **Test the same rule at $v_3(N)=6$.** Here $1093^2\mid N$. In both test cases account for the entire incoming valuation of 293, which is exactly five. Split into the case where 86143 supplies all five copies and the case where an outside prime supplies at least one. The second case includes mixed supply. Use the checked restriction that a supplier's exponent plus one is divisible by 73 or 293.
3. **Cover all remaining exponents.** Write $e=v_3(N)=2+2v_3(t)$. After the existing exclusions the other cases have even $e>6$ and $\gcd(e+1,15)=1$. Cover both prime and composite $e+1$. A uniform argument may discharge several cases at once. If using descent, define the smaller admissible object and prove strict decrease. If using a finite search, first prove that its bounds cover every candidate in the claimed case.

A larger fixed modulus plus a closer approximation to abundancy 2 already admits deficient witnesses on both initial cases. Use these as controls. Gallardo’s inference from (31) to (32) also has a documented valuation gap. Any argument that uses that step needs an independent proof.

## Completion

Follow [AGENTS.md](../AGENTS.md) for independent review, integration and axiom checks. Close this goal when the public Lean imports contain the unconditional target above, `lake build` and `lake lean research/Audit.lean` pass, and the target’s `#print axioms` lists only permitted foundations. Record the result specifically for the 293⁵ component.

If an approach fails, record its failing implication or a reproducible witness and continue to the next viable argument. If all attempted routes stall, leave the goal open and report the strongest verified exclusion, the exact surviving family and the missing lemma.

## Current checkpoint

The goal remains open. The [factor-chain report](EULER_293_FACTOR_CHAINS.md) gives the exclusion of $253\mid v_3(N)+1$, the repaired controls at $v_3(N)=2,6$, and the exact prime-valuation inequality that remains to be proved for every multiplier. The exclusions at lengths divisible by 3, 5 and 253 are in [the Lean proof](../OddPerfect/Euler293Length253.lean). The [normalization theorem](../OddPerfect/Euler293Divisibility.lean) accounts for possible overlap between the multiplier and the forced primes.
