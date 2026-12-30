"""Best posted value (sources re-read 30 Dec 2026, evening UTC) and simple consequences, against candidates_v2."""
import os,re,csv,sys,glob
def rows(s):
    d={}
    for l in s.strip().split('\n'):
        a=list(map(int,l.split())); d.update({a[0]+i:x for i,x in enumerate(a[1:])})
    return d
arx=rows("""89 382 389 396 403 410 417 424 432 436 441 446 451 457 462 468 474 482
136 705 711 719 727
164 940 946 953 958 965 971 978 984 992 998 1005 1012 1020 1027
189 1107""")
bong=rows("""89 381 388 395 402 409 417 424 432 440 449 452 455 459 462 466 469 475
136 700 708 717 725
164 951 954 957 961 964 968 972 975 979 983 987 992 997 1002
189 1099
209 1298""")
pull={136:706,137:712,189:1108,210:1271}
m0=rows("""137 715 724 733
164 953 957 961 966 970 975 980 985
189 1117
209 1319 1330 1341 1352 1361 1370 1381 1392 1403 1413 1424 1434""")
S={'arXiv 2508.05562v2':arx,'Bong 2017':bong,'Pullagurla v3 (via math0)':pull,'math0':m0}
der={}
for f in glob.glob(sys.argv[2]+'/closure_run?.txt')+glob.glob(sys.argv[3]+'/closure_run?.txt'):
    for l in open(f):
        r,n,m,s=l.split(); der[int(n)]=max(der.get(int(n),0),int(m))
C=sorted((int(m[1]),int(m[2])) for f in os.listdir(sys.argv[1]) if (m:=re.fullmatch(r'n(\d+)_e(\d+)\.txt',f)))
bar={int(r['n']):int(r['strict_bar_incl_simple_derivations']) for r in csv.DictReader(open(sys.argv[1]+'/table.csv'))}
w=csv.writer(sys.stdout); w.writerow('n,candidate,best_posted,posted_by,gain_vs_posted,simple_consequence,gain_vs_all,other_session_strict,verdict'.split(','))
for n,e in C:
    p=max(d.get(n,0) for d in S.values()); who='; '.join(k for k,d in S.items() if d.get(n)==p); g=e-max(p,der[n])
    w.writerow([n,e,p,who,e-p,der[n],g,bar[n],'tie with posted' if e<=p else 'tie with simple consequence' if g<=0 else f'beats by {g}'])
