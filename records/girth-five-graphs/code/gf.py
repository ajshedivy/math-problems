class GF:
    def __init__(s,q):
        P={8:(2,3,[1,1,0]),9:(3,2,[1,1]),4:(2,2,[1,1]),16:(2,4,[1,1,0,0])}
        s.q=q
        if q in P:
            p,e,red=P[q]
            dg=lambda x:[x//p**i%p for i in range(e)]; un=lambda d:sum(v*p**i for i,v in enumerate(d))
            def mx(x):
                d=dg(x);h=d[-1];d=[0]+d[:-1];return un([(d[i]+h*red[i])%p for i in range(e)])
            s.A=[[un([(a+b)%p for a,b in zip(dg(x),dg(y))]) for y in range(q)] for x in range(q)]
            pw=[1]
            for _ in range(q-2):pw.append(mx(pw[-1]))
            lg={x:i for i,x in enumerate(pw)};assert len(lg)==q-1
            s.M=[[0 if x*y==0 else pw[(lg[x]+lg[y])%(q-1)] for y in range(q)] for x in range(q)]
        else:
            p=q;s.A=[[(x+y)%q for y in range(q)] for x in range(q)];s.M=[[x*y%q for y in range(q)] for x in range(q)]
        s.p=p;s.neg=[r.index(0) for r in s.A];s.inv=[None]+[s.M[x].index(1) for x in range(1,q)]
        s.basis=[p**i for i in range(10) if p**i<q]
