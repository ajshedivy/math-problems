"""count maximum free sets for small n by exhaustive search; compare with claim max(4,b), and recursion"""
import sys
def run(b,nmax):
    mx=0;arg=[]
    a=lambda n: sum(1 for v in range(1,n+1) if val(v)%3==0)
    def val(v):
        k=0
        while v%b==0:v//=b;k+=1
        return k
    for n in range(1,nmax+1):
        tgt=a(n);cnt=0;best=0
        suf=[a(t) for t in range(n+1)]
        S=set()
        def ok(v):
            for y in S|{v}:
                if b*b*v-b*y in S or b*b*v-b*y==v: return False
                if (v+b*y)%(b*b)==0 and ((v+b*y)//(b*b) in S or (v+b*y)//(b*b)==v): return False
                if b*b*y-b*v in S or b*b*y-b*v==v: return False
            return True
        def go(v,k):
            nonlocal cnt,best
            if k+suf[v]<tgt: return
            if v==0: cnt+=1;best=max(best,k);return
            if ok(v): S.add(v);go(v-1,k+1);S.discard(v)
            go(v-1,k)
        go(n,0); assert best==tgt
        if cnt>mx: mx=cnt;arg=[]
        if cnt==mx: arg.append(n)
    print('b',b,'n<=',nmax,'max number of maximum sets',mx,'at',arg[:8],flush=True)
run(int(sys.argv[1]),int(sys.argv[2]))
