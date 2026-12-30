"""Append an overall parity column (each codeword's coordinates then sum to 0 mod 3). Usage: extend.py in.txt out.txt"""
import sys
rows=[[int(c) for c in l.strip()] for l in open(sys.argv[1]) if l.strip()]
open(sys.argv[2],'w').write(''.join(''.join(map(str,r+[(-sum(r))%3]))+'\n' for r in rows))
