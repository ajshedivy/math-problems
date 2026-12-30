g=lambda i:i^(i>>1)
def c(n,l): return len({g(i)^g(j) for i in range(n) for j in range(i+1,min(n,i+l+1))})
for l in range(2,10): print(l,[(n,c(n,l)) for n in range(l+1,34)])
