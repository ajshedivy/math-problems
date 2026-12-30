import sys
out=open(sys.argv[1],"w");out.write("import GirthFive\nset_option maxRecDepth 100000\nnamespace GirthFive\n")
names=[]
for a in sys.argv[2:]:
    f,n,e=a.split(",");n=int(n);B=0;c=0
    for l in open(f):u,v=map(int,l.split());B|=1<<(n*u+v)|1<<(n*v+u);c+=1
    assert c==int(e)
    out.write(f"\ndef B{n} : Nat := {hex(B)}\ntheorem sym{n} : symOK {n} B{n} = true := by decide +kernel\ntheorem attains_{n}_{e} : Attains {n} {e} :=\n  attains_of sym{n} (by decide +kernel) (by decide +kernel)\n")
    names.append(f"attains_{n}_{e}")
out.write("\n"+"".join(f"#print axioms {x}\n" for x in names)+"end GirthFive\n")
