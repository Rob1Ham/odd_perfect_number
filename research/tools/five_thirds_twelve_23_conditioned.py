"""Test prime lengths at 23 with one small output and at most three compatible supports.

Assume exactly four cofactor primes exceed 10^8. This is the two-residue
branch with at most twelve primes in 5d. The established length and index
bounds at 23 give a finite list of triples of small bases x,y,z. Restrict
to prime lengths whose finite height and actual small output fit at most
three triples. A tagged character test then uses the actual length at 23.
"""

from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import islice
from math import log2, prod
from pathlib import Path
from pickle import dump, load
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_23_length_divisors import D, FIXED
from five_thirds_twelve_characters import character_moduli
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_23_four import support_intervals
from five_thirds_twelve_global_29 import compare, verify_four
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_rank_five import quadratic_signature, reduced_residue


SCREEN = 100_000
SCALE = 1170*23*61


def rank_control(checker, work):
    """A planted compatible five-row relation must fail at its tagged support."""
    odd = 1 << 127
    def records(last):
        cases = [(41, odd|1, 419), (47, 2, 0), (61, 4, 0), (419, 8, 0), (443, odd|last, 0)]
        return [(p,7,v>>64,v % (1<<64),tag,0) for p,v,tag in cases]
    compare(checker, work, [(419,443)], records(16))
    try:
        compare(checker, work, [(419,443)], records(15))
    except RuntimeError as error:
        assert 'Dependent selection' in str(error) and '419,443' in str(error)
    else:
        raise AssertionError('The planted compatible XOR relation was missed.')
    print('The tagged independent control passes and its planted dependency is detected.', flush=True)


def selected_lengths(scanner):
    flags = prime_flags(D)
    primes = [q for q in range(401,D,6) if flags[q]]
    intervals, shorter = support_intervals(primes)
    # The earlier four-large calculation excludes x>=797, so x<=773.
    intervals = [row for row in intervals if row[0] < 797]
    assert max(x for x,_,_,_ in intervals) == 773
    command = [scanner, str(D), '23', '63976', '23']
    selected = {}
    for line in run(command, check=True, capture_output=True, text=True).stdout.splitlines():
        _, n, *outputs = map(int,line.split())
        if n < 389 or len(outputs) != 1:
            continue
        q, = outputs
        k = bisect_left(primes, q)
        assert q >= 2*n+1 > 773 and primes[k] == q
        # At most eleven total primes have already been excluded. Any
        # shorter compatible prefix is consequently also a closed case.
        value = 18*fmpz(23)**(2*(n-1))
        root = value.root(8192)
        root += int(root**8192 < value)
        minimum = int((root+SCALE-1)//SCALE)
        possible = []
        too_many = False
        for x,y,a,b in intervals:
            if q == y:
                first = max(a, bisect_left(primes,(minimum+x*y-1)//(x*y)))
                if len(possible) + max(0,b-first) > 3:
                    too_many = True
                    break
                possible.extend((x,y,z) for z in primes[first:b])
            elif a <= k < b and x*y*q >= minimum:
                possible.append((x,y,q))
            if len(possible)>3:
                too_many = True
                break
        if possible and not too_many:
            assert all(q not in pair for pair in shorter)
            selected[n] = (q, tuple(possible))
    return selected


@lru_cache(None)
def prime_orders(q):
    return tuple(int(p) for p,_ in fmpz(q-1).factor() if p >= 5)


def extra_factors(p, targets, cap):
    """Find the prime-index rows containing allowed small factors above SCREEN."""
    entries = defaultdict(list)
    for q in sorted(targets):
        if q <= SCREEN or q == p:
            continue
        if p % q == 1:
            if q <= cap:
                entries[q].append(q)
        else:
            for n in prime_orders(q):
                if n <= cap and pow(p,n,q) == 1:
                    entries[n].append(q)
                    break
    return entries


def factor_control(characters):
    # The published prime q divides Phi_59(23). The second base lifts the same root
    # modulo q squared, testing the multiplicity of an above-screen factor.
    q, n = 5995817, 59
    assert fmpz(q).is_prime() and pow(23,n,q) == 1
    modulus = fmpz(prod(m for m,_ in characters))
    for p in (23, pow(23,q,q*q)):
        extra = extra_factors(p,{q},n)
        assert extra == {n:[q]}
        value = (p**n-1)//(p-1)
        valuation = 0
        while value%q == 0:
            value //= q
            valuation += 1
        if p == 23:
            assert valuation == 1
        else:
            assert valuation >= 2
        assert value % modulus == reduced_residue(p,n,[q],modulus)


def word(residue, characters):
    if residue == 1:
        return 0
    try:
        return quadratic_signature(residue, characters)
    except AssertionError:
        assert all(residue % m in squares for m,squares in characters)
        return 0


def batches(sequence, size):
    it = iter(sequence)
    while batch := list(islice(it,size)):
        yield batch


def local_cap(maximum, p):
    """First L with 18*p^(2L) above this tuple's height; verify both endpoints."""
    height = fmpz(SCALE * maximum)**8192
    guess = max(1, int((height.bit_length() - log2(18)) / (2 * log2(p))))
    step = p*p
    value = 18*fmpz(step)**guess
    while value <= height:
        guess += 1
        value *= step
    while value//step > height:
        guess -= 1
        value //= step
    assert value//step <= height < value
    return guess


def prepare_components(scanner, cache, supports, characters):
    """Compute once per base. The small divisor labels are shared across supports."""
    memberships = defaultdict(set)
    maximum = defaultdict(int)
    for x,y,z in supports:
        smalls = {61,x,y,z}
        for p in smalls:
            memberships[p].update(smalls | FIXED)
            maximum[p] = max(maximum[p], x*y*z)
    modulus = fmpz(prod(q for q,_ in characters))
    for block in batches(sorted(memberships),12):
        caps = {p:local_cap(maximum[p],p) for p in block}
        assert max(caps.values()) < SCREEN
        additions = {p:extra_factors(p,memberships[p],caps[p]) for p in block}
        command = [str(scanner),str(SCREEN)]
        groups = {p:[] for p in block}
        for p in block:
            command.extend(map(str,(p,caps[p],23)))
        with Popen(command,stdout=PIPE,text=True) as process:
            for line in process.stdout:
                p, n, *small = map(int,line.split())
                if (p==61 and n%6!=5) or any(q not in memberships[p] for q in small):
                    continue
                small.extend(additions[p].get(n,()))
                # Every prime dividing an actual component below D is in
                # its support or divides 65. Such primes <=SCREEN were
                # found by the sieve; all larger possible labels were
                # covered by the prime-order tests above.
                residue = reduced_residue(p,n,small,modulus)
                groups[p].append((n,tuple(small),word(residue,characters)))
            assert process.wait()==0
        for p,rows in groups.items():
            assert rows
            with (cache / str(p)).open('wb') as stream:
                dump(rows,stream)
    print(f'Computed admissible component rows for {len(memberships)} different bases.',flush=True)


def check_selected(checker, work, cache, selected, chars):
    by_x = defaultdict(lambda:defaultdict(list))
    pins_by_tuple = defaultdict(set)
    modulus = fmpz(prod(q for q,_ in chars))
    pin_rows = {}
    for n,(q,supports) in selected.items():
        assert pow(23,n,q)==1 and pow(23,n,q*q)!=1
        pin = word(reduced_residue(23,n,[q],modulus),chars)
        assert pin>>127 == 1
        pin_rows[n]=(n,(q,),pin)
        for key in supports:
            pins_by_tuple[key].add(n)
    for x,y,z in pins_by_tuple:
        by_x[x][y].append(z)
    for x,families in sorted(by_x.items(),key=lambda item:len(item[1])):
        for ys in batches(sorted(families),16):
            tuples = sorted((x,y,z) for y in ys for z in families[y])
            pins = set().union(*(pins_by_tuple[t] for t in tuples))
            bases = {61,*(p for row in tuples for p in row)}
            rows = {}
            for p in bases:
                with (cache / str(p)).open('rb') as stream:
                    rows[p] = load(stream)
            rows[23] = [pin_rows[n] for n in sorted(pins)]
            verify_four(checker,work,tuples,rows,least=23)
    print(f'Checked all {len(selected)} prime lengths on {len(pins_by_tuple)} distinct supports.',flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--next-prime',type=int,help='replay only tuples with this next prime')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = compile_tool(work,'five_thirds_component_factors')
        checker = compile_tool(work,'five_thirds_five_character_pairs')
        rank_control(checker,work)
        selected=selected_lengths(scanner)
        assert Counter(len(r) for _,r in selected.values())=={1:218,2:310,3:226}
        if not args.next_prime:
            assert len({t for _,ts in selected.values() for t in ts}) == 1515
        if args.next_prime:
            selected={n:(q,tuple(t for t in ts if t[0]==args.next_prime))
                      for n,(q,ts) in selected.items() if any(t[0]==args.next_prime for t in ts)}
        if not selected:
            parser.error('The specified next prime occurs in none of the selected supports.')
        supports = sorted({t for _,ts in selected.values() for t in ts})
        chars = character_moduli(prime_flags(1000),count=128)
        factor_control(chars)
        prepare_components(scanner,work,supports,chars)
        check_selected(checker,work,work,selected,chars)


if __name__=='__main__':
    main()
