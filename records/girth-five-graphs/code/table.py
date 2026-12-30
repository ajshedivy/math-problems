# best public lower bounds ex(n;{C3,C4}) : arXiv 2508.05562v2 Table 1, + TheLarkInn (64,124,198,199), read 2026-12-30
S="""50 175 176 178 181 185 189 193 197 202 207
60 212 216 220 224 231 235 241 246 251 257
70 262 268 273 279 285 291 296 302 308 315
80 321 328 334 341 348 354 361 368 375 382
90 389 396 403 410 417 424 432 436 441 446
100 451 457 462 468 474 482 489 497 505 512
110 519 527 535 542 550 557 565 573 581 589
120 597 605 613 621 630 638 647 656 666 670
130 674 679 683 689 694 700 705 711 719 727
140 735 743 752 760 769 777 786 795 804 813
150 822 831 841 850 860 869 879 889 899 909
160 920 924 929 934 940 946 953 958 965 971
170 978 984 992 998 1005 1012 1020 1027 1035 1042
180 1050 1056 1063 1069 1076 1082 1088 1094 1101 1107
190 1114 1120 1126 1133 1139 1146 1153 1160 1167 1174
200 1184 1195 1206 1218"""
R={}
for l in S.split("\n"):
    a=list(map(int,l.split()))
    for i,x in enumerate(a[1:]): R[a[0]+i]=x
P0=dict(R)
# AlphaEvolve notebook (Nov 2026), JeetuSK0808 (Dec 2026), Pullagurla Zenodo 25607898 v3 Table 10
X={73:280,85:356,101:462,145:784,163:949,197:1201,203:1262,191:1122,192:1130,193:1137,194:1144,195:1152,196:1160,198:1177,199:1185,200:1193,201:1200}
for n,e in X.items(): R[n]=max(R[n],e)
for n in range(203,50,-1): R[n-1]=max(R[n-1],R[n]-(2*R[n])//n)   # delete a minimum-degree vertex
R0=R
# bounds that follow from AlphaEvolve's posted graphs by repeatedly deleting a minimum-degree vertex (see ae.py)
import os as _o
_f=_o.path.join(_o.path.dirname(_o.path.abspath(__file__)),"derived.txt")
P1=dict(R)
if _o.path.exists(_f):
    for l in open(_f):
        n,e=map(int,l.split());R[n]=max(R.get(n,0),e)
P2=dict(R)
_g=_o.path.join(_o.path.dirname(_o.path.abspath(__file__)),"derived_up.txt")
if _o.path.exists(_g):
    for l in open(_g):
        n,e=map(int,l.split());R[n]=max(R.get(n,0),e)
R[63]=max(R[63],225);R[65]=max(R[65],238) # 63: delete a degree-6 vertex of the 64/231 graph; 65: add a degree-7 vertex to it
# baseline of the independent check (closure of public graphs under add/delete, Bong 2017, math0, Pullagurla's ten extra orders)
_d=_o.path.dirname(_o.path.abspath(__file__))
for l in open(_o.path.join(_d,"closure_all.txt")):
    p=l.split();n,e=int(p[1]),int(p[2]);R[n]=max(R.get(n,0),e)
B={}
for l in """70 257 263 269 275 281 288 294 301 307 314
80 320 326 332 339 346 352 359 366 373 381
90 388 395 402 409 417 424 432 440 449 452
100 455 459 462 466 469 475
132 672 675 683 691 700
161 934 945
164 951 954 957 961 964 968 972 975 979 983 987 992 997 1002""".split("\n"):
    a=list(map(int,l.split()))
    for i,x in enumerate(a[1:]):B[a[0]+i]=x
B.update({124:630,132:684,134:695,136:706,137:712,187:1095,188:1102,189:1108,190:1115,202:1207})
for n,e in B.items():R[n]=max(R.get(n,0),e)
for n in range(219,50,-1):
    if n+1 in R:R[n]=max(R.get(n,0),R[n+1]-2*R[n+1]//(n+1))
