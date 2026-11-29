import OddPerfect.FiveThirdsThirteenChecks
import OddPerfect.FiveThirdsRemainingChecks

/-! Evaluate the exact Boolean premises of the thirteen-prime implication.
By default replay the 38 second primes after 29. A single argument selects
one such prime. Use --all to cover all three parts of thirteenPrimeCheck,
--remaining to evaluate the forty original pairs, --pending to run only
the pairs still needed by the kernel implication, or
--window-counts to measure the least-29 certificate work. -/

open OddPerfect.FiveThirds OddPerfect.FiveThirds.EightTerminal

private def report (label : String) (outcome : Bool) : IO Bool := do
  IO.println s!"{label} {outcome}"
  (← IO.getStdout).flush
  return outcome

def main (args : List String) : IO UInt32 := do
  if args == ["--remaining"] || args == ["--pending"] then
    let pairs := if args == ["--pending"] then pendingPrimePairs else remainingPrimePairs
    for pair in pairs do
      unless ← report s!"{pair.1} {pair.2}" (remainingPairCheck pair) do return 1
    return 0
  if args == ["--window-counts"] then
    IO.println "second_prime third_prime_frames penultimate_intervals"
    for b in secondPrimes29 do
      let start := prefixFrames (choose29 b) b [29,b]
        (if b=251 then lower251 else prefixLower) (if b=251 then upper251 else prefixUpper)
      let rows := IntervalCheck.frontier (choose29 b) 1 2 start
      let count := rows.foldl (fun acc row =>
        let lo := IntervalCheck.frameLower row
        let hi := IntervalCheck.frameUpper row
        let least := max row.1 (lo.num/(lo.den-lo.num))
        let cap := max 2 (2*hi.den/(hi.den-hi.num))
        if IntervalCheck.above lo then acc else acc+(cap-least+5999)/6000) 0
      IO.println s!"{b} {rows.length} {count}"
    return 0
  let all := args == ["--all"]
  if all then
    unless ← report "four free bases" (remainingSupportCheck false 4 28) do return 1
    unless ← report "five free bases starting at 59 or above"
      (remainingSupportCheck true 5 58) do return 1
    unless ← report "least 53" (frontCheck trials53 (10^15) 53) do return 1
    for b in [59,83] do
      unless ← report s!"47 {b}" (check47 b) do return 1
    for b in [71,83,89,101,107] do
      unless ← report s!"41 {b}" (check41 b) do return 1
  let bases ← match args with
    | [] | ["--all"] => pure secondPrimes29.reverse
    | [s] =>
      match s.toNat? with
      | some b =>
        if secondPrimes29.contains b then pure [b]
        else
          IO.eprintln s!"{b} is outside the eligible second primes."
          return 2
      | none =>
        IO.eprintln "Use a second prime, --all, --remaining, --pending, or --window-counts."
        return 2
    | _ =>
      IO.eprintln "Use one second prime, --all, --remaining, --pending, --window-counts, or no arguments."
      return 2
  for b in bases do
    unless ← report s!"29 {b}" (pairCheck29 b) do return 1
  return 0
