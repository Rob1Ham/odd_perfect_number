# Research goal — What does RH buy for odd perfect numbers?

Determine whether the verified Riemann hypothesis (RH), including its extension to Dirichlet L-functions, can exclude a surviving odd-perfect-number case or reduce it to a strictly smaller, precisely stated lemma. Finish with a verdict on each of the two routes below. A demonstrated obstruction to a method is a valid outcome. The unrestricted odd perfect number problem can remain open when this investigation is complete.

Work from the `odd_perfect_number` repository root. Read `AGENTS.md`, the current [branch map](BRANCH_MAP.md), the [previous attempts](NO_GO.md), and the [two-prime divisor-sum reduction](OPEN_WEB_STRATEGIES_2026_11_28.md). Identify the exact branch hypotheses each proposed implication uses. Check the scope of the verified theorems, particularly before invoking an estimate about primes in number fields. [Lean and Mathlib statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Sutherland’s verification and theorem statements](https://math.mit.edu/~drew/grh/)

## 1. Audit the claimed direct implication

Trace Frank Vega’s Theorem 10 from the assumption of an odd perfect number to its proposed violation of Robin’s inequality. Check the normalization in Proposition 7 and the direction of the bound the proof needs. Compare the paper’s error of order $1/\sqrt n$ with Ramanujan’s published scale $1/\sqrt{\log n}$. Then check the parity and size of the proposed violating integer $n'=Nn/2^{v_2(n)}$ against Choie, Lichiardopol, Moree and Solé’s unconditional theorem for odd integers greater than 9. Record the first unsupported implication and whether substituting the correct bound repairs it. Check any later revision that changes that step. [Vega, §§2–3](https://zenodo.org/records/7160909/files/ODD.pdf) · [Ramanujan’s bounds, equations (1)–(3)](https://armj.math.stonybrook.edu/pdf-Springer-final/020-0136.pdf) · [Odd-integer Robin inequality, Theorem 2](https://archive.mpim-bonn.mpg.de/2930/1/preprint_2006_47.pdf)

## 2. Test Dirichlet GRH on the two-prime divisor-sum problem

Start with Ochem and Zelinsky’s Question 10. Write $G(t)=t^2+t+1$. Can primes $x,y,p,r$ and integers $a>b>0$ satisfy both $G(x)=p^a r$ and $G(y)=p^b r$? Preserve the published hypotheses, including any coincident-prime cases unless an argument eliminates them. Recheck the project’s elementary restriction that an even gap $a-b$ forces $a>2b$. Examine the remaining even gaps and the odd gaps separately. [Question 10 and its relevance to Lemma 8](https://arxiv.org/abs/2607.19746) · [Authors’ computations](https://www.lirmm.fr/~ochem/opn/restrained/)

For each proposed use of GRH, write down the modulus, allowed residue classes, exceptional primes, and which variables are already fixed when the auxiliary prime is chosen. Test both ways an auxiliary prime could give a contradiction, stopping early if one settles the case.

- **Force a divisor.** Derive from the two identities or the odd-perfect-number branch why a prime must divide a *fixed* value of $G$, and why its occurrence is impossible. A congruence such as $\ell\equiv1\pmod{3}$ only makes it possible for $G$ to have roots modulo $\ell$. For example, $7\equiv1\pmod{3}$ and $G(5)=31$.
- **Force incompatible residues.** Find a prime modulus for which the two identities, together with the branch hypotheses, have no admissible residues. This route may work without the auxiliary prime dividing either value. Check whether every allowed choice of the unknown primes and exponents is covered.

Only where the arithmetic argument works, apply an explicit Dirichlet-GRH bound. Give the theorem, constants, range and resulting inequality. Compare with unconditional prime existence or direct enumeration to identify exactly what GRH adds. If the search bound depends on unbounded parameters, explain how those parameters are handled. A bounded search can certify a stated finite range. A universal exclusion needs an argument for the remaining range. [Lamzouri, Li and Soundararajan on least primes in progressions](https://arxiv.org/abs/1309.3595)

Finally, show exactly which odd perfect numbers would supply such a pair $x,y$. If the only consequence is an improvement to the authors’ restrained case, identify the hypothesis of their Lemma 8 and the improvement actually proved. Record a result on Question 10 separately if the transfer to a repository branch remains open.

## Completion and evidence

Write `research/RH_GRH_CLOSEOUT.md` with one row per route giving the exact assertion tested, the verdict, the supporting proof or counterexample, and the affected branch or surviving family. For any unresolved route, give its smallest missing implication with quantifiers, explain why the available estimate falls short, and name the evidence that would justify reopening it. A local witness tests only the stated local conditions. Label any finite search with its range and replay command.

Follow the repository’s review and audit rules for any surviving proof. Use the pinned environment. State every external premise in a conditional Lean result. For an integrated branch change, run `lake build`, `lake lean research/Audit.lean`, and `python3 research/tools/evaluate_progress.py --strict`, and update the claim registry and branch map as appropriate. If both routes stop, record the specific failed arguments in `research/NO_GO.md` and finish the closeout. Report explicitly whether RH changed the status of either main Euler-exponent case.
