import sys; sys.argv=['x','lit','0']
exec(open('rado.py').read())
# verify the printed lower-bound colouring (multiples of a vs rest) and the hand proof's solutions, a=5..60
for a in range(2,31):
    for k in ('lit','four'):
        if k=='four' and a>12: continue
        assert not any(len({v%a==0 for v in f})==1 for f in clauses(a,a*a-1,k)),(a,k)
for a in range(5,300):
    N=a*a
    def S(x,y,w): assert x+a*(x+y)==2*a*w and all(1<=v<=N for v in(x,y,w)),(a,x,y,w)
    for u in range(1,a): S(a*u,(a+1)*u,(a+1)*u)
    S(N,(a+1)*(a-4),(a+1)*(a-2)); S(N,a*(a-1),N); S(2*a,2*a,2*a+1); S(2*a,4*a,3*a+1); S(a,3*a+1,2*a+1)
print("ok")
