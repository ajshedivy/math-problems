import re,os,json,sys,collections
R=os.path.expanduser('~/ext'); T={}
def add(p,n,src):
    v,k,t,m=p
    if not(v<=99 and 1<=t<=k<=25 and t<=m<=v and k<v and n>0): return
    # sanity: counting lower bound sum_{i>=t} C(k,i)C(v-k,m-i) * n >= C(v,m)
    from math import comb
    if n*sum(comb(k,i)*comb(v-k,m-i) for i in range(t,min(k,m)+1))<comb(v,m): bad.append((p,n,src)); return
    if p not in T or n<T[p][0]: T[p]=(n,src)
bad=[]
num=r'(\d{1,3}(?:,\d{3})+|\d+)'
q=r'0*(\d{1,2}), ?0*(\d{1,2}), ?0*(\d{1,2}), ?0*(\d{1,2})'
pats=[re.compile(r'(?<![\d,])\(?'+q+r'\)? ?= ?'+num),re.compile(r'\| *C?\(?'+q+r'\)? *\| *'+num+r' *\|')]
for repo in ['mobluehq-llc_covering-records-2026','WynandVStaden_covering-design-records','amorello77_covering-designs','viftode4_covering-design-records','yuanminjie1-max_covering-design-records']:
    for d,ds,fs in os.walk(f'{R}/{repo}'):
        ds[:]=[x for x in ds if x!='.git']
        for f in fs:
            p=os.path.join(d,f); m=re.match(r'0*(\d+)[,_]0*(\d+)[,_]0*(\d+)[,_]0*(\d+)=(\d+)\.txt',f)
            if m: g=list(map(int,m.groups())); add(tuple(g[:4]),g[4],p[len(R)+1:]); continue
            if not f.endswith(('.md','.json','.tsv','.csv')) or os.path.getsize(p)>3e7: continue
            for i,l in enumerate(open(p,errors='ignore'),1):
                for pt in pats:
                    for m in pt.finditer(l):
                        g=m.groups(); add(tuple(map(int,g[:4])),int(g[4].replace(',','')),f'{p[len(R)+1:]}:{i}')
                if f.endswith('.tsv') and 'data/' in p:
                    a=l.rstrip('\n').split('\t')
                    if f=='components.tsv' and a[1].isdigit(): add(tuple(map(int,a[1:5])),int(a[5]),f'components.tsv:{i} {a[6]}')
                    if f=='search_lottery.tsv' and a[0].isdigit(): add(tuple(map(int,a[:4])),int(a[5]),f'search_lottery.tsv:{i}')
                    if f=='derived.tsv' and a[1].isdigit(): add(tuple(map(int,a[1:5])),int(a[6]),f'derived.tsv:{i}')
J=json.load(open(R+'/codeNinja62_covering-design-records-repair/data/coverdata.json')); s=json.dumps(J)
def walk(o):
    if isinstance(o,dict):
        for k,x in o.items():
            m=re.match(r'C\((\d+),(\d+),(\d+)\)$',k)
            if m and isinstance(x,dict) and 'size' in x: g=tuple(map(int,m.groups())); add((*g,g[2]),int(x['size']),'La Jolla data (codeNinja62)')
            else: walk(x)
walk(J)
json.dump({','.join(map(str,k)):v for k,v in T.items()},open('table.json','w'))
print(len(T),'cells;',len(bad),'dropped by counting bound',bad[:3])
C=[l.split()[0].split('_')[1:] for l in open('results.txt')]
for c in C:
    v,k,t,m,b=map(int,c); r=T.get((v,k,t,m)); print((v,k,t,m),b,r, '<<<< BEATEN' if r and r[0]<=b else '')
