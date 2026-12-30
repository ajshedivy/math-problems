# Checks every forced step in papers/rado-numbers: the case q=3 of Theorem 3.1 and Table 2 (x+13y=78z on [182]).
# Each step "x,y,z>+v" must be a solution in range in which v is the only uncoloured number and all others have
# the opposite colour (+ red, - blue). Standard library only; also prints the chains in LaTeX form.
def go(a,b,N,cases):
    for given,chain,last in cases:
        col=dict(given)
        for t,(v,k) in chain:
            x,y,z=t; assert x+a*y==a*b*z and max(t)<=N and min(t)>=1,t
            rest=set(t)-{v}; assert v in t and v not in col and {col[w] for w in rest}=={-k},(t,v,k)
            col[v]=k
        x,y,z=last; assert x+a*y==a*b*z and max(last)<=N and len({col[w] for w in last})==1,last
    print("ok",a,b,N)
def ch(s):
    out=[]
    for p in s.split(";"):
        t,v=p.split(">"); out.append((tuple(map(int,t.split(","))),(int(v[1:]),1 if v[0]=="+" else -1)))
    return out
go(3,3,15,[({1:1,6:-1,2:1},ch("3,2,1>-3;15,1,2>-15;9,6,3>+9;15,4,3>+4"),(9,9,4)),
 ({1:1,6:-1,2:-1},ch("12,2,2>+12;6,4,2>+4;12,8,4>-8;9,9,4>-9;3,8,3>+3;9,15,6>+15"),(15,4,3))])
assert 6+3*1==9*1
A="117,117,21>-117;39,21,4>-39;182,4,3>-182;39,117,20>+20;39,39,7>+7;117,39,8>+8;52,20,4>-52;130,8,3>-130;182,52,11>+11;130,2,2>+2;169,11,4>-169;13,11,2>-13;65,7,2>-65"
B="117,117,21>-117;117,15,4>+15;39,15,3>-39;39,39,7>+7;117,39,8>+8;143,7,3>-143;130,8,3>-130;143,13,4>+13;130,14,4>+14;130,2,2>+2;13,11,2>-11;13,17,3>-17;52,14,3>-52;78,78,14>-78;182,52,11>+182;78,96,17>+96;78,18,4>+18;182,28,7>-28;156,96,18>-156"
D="117,117,21>+117;117,3,2>-2;117,9,3>-9;39,9,2>+39;39,39,7>-7;117,39,8>-8;65,7,2>+65;52,8,2>+52;65,13,3>-13;52,14,3>-14;13,11,2>+11;78,78,14>+78;182,52,11>-182;78,60,11>-60;78,12,3>-12;182,28,7>+28;156,60,12>+156"
go(13,6,182,[({3:1,21:1,4:1},ch(A),(169,65,13)),({3:1,21:1,4:-1},ch(B),(156,156,28)),({3:1,21:-1},ch(D),(156,156,28))])
for n,s in zip("ABD",(A,B,D)):
    print(n,", ".join(f"$({t[0]},{t[1]},{t[2]})\\to {v[0]}{'' if v[1]>0 else ''}$" for t,v in ch(s)))
    print(n,"red",sorted(v[0] for t,v in ch(s) if v[1]>0),"blue",sorted(v[0] for t,v in ch(s) if v[1]<0))
