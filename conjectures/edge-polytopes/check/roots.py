"""Reads a Normaliz .out file (or builds E from a closed h*), counts roots right of D-1 in two independent rigorous ways:
certified root enclosures (FLINT/Arb) and an exact integer Sturm-type (Routh, fraction-free over Q) count."""
import sys,re
from fractions import Fraction as F
from math import comb,factorial
from flint import fmpz_poly,fmpq,ctx
import graphs
def pmul(a,b): return fmpz_poly(a)*fmpz_poly(b)
def E_from_h(h,D):               # D! * E(t) = sum h_j prod_{i=1..D}(t-j+i)
    tot=fmpz_poly([0])
    P=fmpz_poly([1])
    for i in range(1,D+1): P*=fmpz_poly([i,1])
    for j,c in enumerate(h):
        if j:                    # product over (t-j+1..t-j+D) from (t-j+2..t-j+1+D)
            P=(P*fmpz_poly([1-j,1]))
            q,r=divmod(P,fmpz_poly([D-j+1,1]));assert r==0;P=q
        tot+=c*P
    return tot
def h_formula(name):             # formulas under test, re-coded from the statement with integer polynomials
    f,*a=name.split('_');a=list(map(int,a))
    q=lambda i:fmpz_poly([0]*i+[1])
    one=fmpz_poly([1]);br=lambda k:fmpz_poly([1]*k)
    if f=='S': m,k=a;p=br(k)**(m-1)*(one+(m-1)*q(k))
    elif f=='T':
        m,k=a;p=((one-q(k))**m-q(1)*(one-q(k-1))**m)
        e=(2*k-1)*m+1-(2*m*(k-1)+1)
        p,r=divmod(p,(one-q(1))**e);assert r==0
    elif f=='H':
        c,m=a;k=c+1;p=(one-q(1))*br(k)**m
        for j in range(1,m+1): p+=comb(m,j)*br(k)**(m-j)*q(j*c+(j+1)//2)
    elif f=='K4' and len(a)==1: # h_G for K4 = 1+3X+6X^2+6X^3
        k=a[0];p=br(k)**3*(one+3*q(k)+6*q(2*k)+6*q(3*k))
    else: return None
    return [int(x) for x in p.coeffs()]
def routh(p):                    # exact number of roots with Re>0
    p=[F(int(x)) for x in p.coeffs()][::-1];a,b=p[0::2],p[1::2];col=[a[0]]
    while b:
        assert b[0]!=0;col.append(b[0]);q=a[0]/b[0]
        n=[a[i+1]-q*(b[i+1] if i+1<len(b) else 0) for i in range(len(a)-1)]
        a,b=b,n
    return sum((x>0)!=(y>0) for x,y in zip(col,col[1:]))
def right(p,a):                  # certified enclosures: number with Re>a, and max
    from flint import arb
    ctx.prec=200;n=0;mx=None
    for r,m in p.complex_roots():
        assert r.real>a or r.real<a or r.real==a
        n+=m*bool(r.real>a)
        if mx is None or r.real.mid()>mx.real.mid(): mx=r
    return n,mx
if __name__=='__main__':
    for name in sys.argv[1:]:
        t=open(name+'.out').read()
        num=list(map(int,re.search(r'Hilbert series:\n([-\d \n]+?)\ndenominator with (\d+) factors',t).group(1).split()))
        den=int(re.search(r'denominator with (\d+) factors:\n1:(\d+)',t).group(2));D=den-1
        n,E=graphs.graph(name);graphs.check(n,E)
        f=h_formula(name)
        P=E_from_h(num,D);assert P.degree()==D
        m=re.search(r'Hilbert polynomial:\n([-\d ]+)\nwith common denominator = (\d+)',t)
        same='n/a'
        if m:
            co=list(map(int,m.group(1).split()));dn=int(m.group(2));same=all(int(P[i])*dn==co[i]*factorial(D) for i in range(D+1))
        cnt,mx=right(P,D-1);rt=routh(P(fmpz_poly([D-1,1])));r0=routh(P)
        print(f"{name}: |V|={n} D={D} h*==formula {f==num}; Normaliz Ehrhart poly matches: {same}; roots Re>0: {r0}; Re>D-1: certified {cnt}, Routh {rt}; rightmost {mx.str(8)}",flush=True)
