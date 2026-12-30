import sys
G=[l.strip() for l in open(sys.argv[1]) if l.strip()]
h=sys.argv[2]; out=sys.argv[3]
open(out,'w').write('\n'.join(r+h[i] for i,r in enumerate(G))+'\n')
