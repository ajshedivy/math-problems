"""Certified search: is there a (k,r,N)-good graph with no empty part?

A (k,r,N)-good graph is k-partite with N vertices, has no K_r, and still contains a
K_{r-1} after the deletion of any two parts.  For every partition of N into k positive
part sizes the question is written as a CNF formula (the encoding of ind.py/lb6511.py,
repeated here so that this file runs alone).  CaDiCaL solves it, and DRAT-trim checks
the proof whenever the answer is UNSAT.

Usage:   python3 lb_general.py k r N [--drat-trim PATH] [--cadical PATH] [--keep DIR]
Example: python3 lb_general.py 7 6 13     (beta_2(7,6) >= 14)
         python3 lb_general.py 8 6 12     (beta_2(8,6) >= 13, given the previous line)
The two programs may also be named by the environment variables DRAT_TRIM and CADICAL;
the default is to look for `drat-trim` and `cadical` on the PATH.
Exit status 0 if every formula is UNSAT with a verified proof, 1 otherwise.
"""
import argparse, itertools as I, os, shutil, subprocess, sys, tempfile

def parts(N, k, mx):
    """Partitions of N into k positive parts, each at most mx, in decreasing order."""
    if k == 0:
        if N == 0: yield ()
        return
    for a in range(min(N - k + 1, mx), 0, -1):
        for p in parts(N - a, k - 1, a): yield (a,) + p

def cnf(k, r, sizes):
    """Returns (number of variables, clauses); satisfiable iff a good graph with these sizes exists."""
    part = [i for i, s in enumerate(sizes) for _ in range(s)]; n = len(part); x = {}; c = 0; F = []
    for a, b in I.combinations(range(n), 2):
        if part[a] != part[b]: c += 1; x[a, b] = c
    # no K_r
    for S in I.combinations(range(n), r):
        if len({part[v] for v in S}) == r: F.append([-x[p] for p in I.combinations(S, 2)])
    # for each pair P of parts: the selected vertices s[v] form a clique avoiding P ...
    for P in I.combinations(range(k), 2):
        s = {}
        for v in range(n):
            if part[v] not in P: c += 1; s[v] = c
        for a, b in I.combinations(sorted(s), 2):
            F.append([-s[a], -s[b]] + ([] if part[a] == part[b] else [x[a, b]]))
        # ... and meet at least r-1 parts (counter: prev[j] implies j parts met so far)
        prev = [True] + [None] * (r - 1)
        for i in range(k):
            if i in P: continue
            sel = [s[v] for v in s if part[v] == i]; cur = [True] + [None] * (r - 1)
            for j in range(1, r):
                if prev[j - 1] is None: continue
                c += 1; cur[j] = c
                pj = [prev[j]] if prev[j] else []
                F.append([-c] + pj + sel)
                if prev[j - 1] is not True: F.append([-c] + pj + [prev[j - 1]])
            prev = cur
        F.append([prev[r - 1]] if prev[r - 1] else [])
    return c, F

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('k', type=int); ap.add_argument('r', type=int); ap.add_argument('N', type=int)
    ap.add_argument('--drat-trim', default=os.environ.get('DRAT_TRIM', 'drat-trim'))
    ap.add_argument('--cadical', default=os.environ.get('CADICAL', 'cadical'))
    ap.add_argument('--keep', metavar='DIR', help='keep the .cnf and .drat files in this directory')
    A = ap.parse_args()
    if not A.k > A.r >= 2: ap.error('need k > r >= 2')
    for prog in (A.cadical, A.drat_trim):
        if not shutil.which(prog): sys.exit(f'program not found: {prog}')
    if A.keep: os.makedirs(A.keep, exist_ok=True)
    done = ok = 0
    with tempfile.TemporaryDirectory() as tmp:
        for sz in parts(A.N, A.k, A.N):
            done += 1
            c, F = cnf(A.k, A.r, sz)
            if [] in F: print(sz, 'trivially impossible'); ok += 1; continue
            f = os.path.join(A.keep or tmp, 'c' + '_'.join(map(str, sz)))
            with open(f + '.cnf', 'w') as h:
                h.write(f'p cnf {c} {len(F)}\n'); h.writelines(' '.join(map(str, C)) + ' 0\n' for C in F)
            a = subprocess.run([A.cadical, '-q', f + '.cnf', f + '.drat'], capture_output=True, text=True).returncode
            if a == 20:
                d = subprocess.run([A.drat_trim, f + '.cnf', f + '.drat'], capture_output=True, text=True).stdout
                good = 's VERIFIED' in d; ok += good
                print(sz, 'UNSAT', 'proof verified' if good else 'PROOF NOT VERIFIED', flush=True)
            else:
                print(sz, 'SAT: a good graph exists' if a == 10 else f'NO ANSWER (exit status {a})', flush=True)
            if not A.keep:
                for e in ('.cnf', '.drat'):
                    if os.path.exists(f + e): os.remove(f + e)
    print(f'{ok} of {done} size vectors impossible with a checked proof')
    sys.exit(ok != done)

if __name__ == '__main__': main()
