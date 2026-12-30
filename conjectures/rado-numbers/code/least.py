from rado import rado
bad=[]
for a in range(2,14):
    for b in range(1,(a+1)//2+1):
        if a>=2*b-1:
            v=rado((1,a,a*b),a*a+40)
            if v!=a*a: bad.append((a,b,v))
print(bad)
