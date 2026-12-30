"""Build X/Challenge.lean and X/Solution.lean from header, defs.txt and thms.txt, so that the
statements in the two files are the same text."""
import sys, pathlib, re
d = pathlib.Path(sys.argv[1]); parts = re.split(r'^@@(\w+)\n', (d/'proofs.txt').read_text(), flags=re.M); proofs = {k: v.rstrip('\n') for k, v in zip(parts[1::2], parts[2::2])}
defs, thms = (d/'defs.txt').read_text(), (d/'thms.txt').read_text()
ch = (d/'head_challenge.txt').read_text() + defs + re.sub(r'@@\w+', 'sorry', thms)
so = (d/'head_solution.txt').read_text() + defs + proofs['lemmas'].strip('\n') + '\n\n' + re.sub(r'@@(\w+)', lambda m: proofs[m.group(1)], thms)
so = re.sub(r'/-- The faces of a polytope `P`.*?permMatrix ℝ\}\n\n', '', so, flags=re.S)  # these are in PermutationPolytopes/Defs.lean
(d/'Challenge.lean').write_text(ch); (d/'Solution.lean').write_text(so)
