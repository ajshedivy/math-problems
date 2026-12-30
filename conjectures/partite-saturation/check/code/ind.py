"""Independent check. Own SAT encoding finds good graphs; validated with networkx clique enumeration (no shared code)."""
import itertools as I, networkx as nx, sys, time
from pysat.solvers import Glucose4
def is_good(part,edges,k,r):
    """part: list vertex->part index; checks definition directly via maximal cliques"""
    g=nx.Graph();g.add_nodes_from(range(len(part)));g.add_edges_from(edges)
    if any(part[a]==part[b] for a,b in g.edges): return False,'not k-partite'
    w=lambda h:max((len(c) for c in nx.find_cliques(h)),default=0) if len(h) else 0
    if w(g)>=r: return False,'has K_r'
    for P in I.combinations(range(k),2):
        if w(g.subgraph([v for v in g if part[v] not in P]))<r-1: return False,('deleting',P)
    return True,'good'
def cnf(k,r,sizes):
    part=[i for i,s in enumerate(sizes) for _ in range(s)];n=len(part);x={};c=0;F=[]
    for a,b in I.combinations(range(n),2):
        if part[a]!=part[b]: c+=1;x[a,b]=c
    for S in I.combinations(range(n),r):
        if len({part[v] for v in S})==r: F.append([-x[p] for p in I.combinations(S,2)])
    # for each deleted pair of parts: slot selection s[P,j,v], one vertex per (surviving) part chosen, r-1 parts used
    for P in I.combinations(range(k),2):
        s={}
        for v in range(n):
            if part[v] not in P: c+=1;s[v]=c
        for a,b in I.combinations(sorted(s),2):
            if part[a]==part[b]: F.append([-s[a],-s[b]])
            else: F.append([-s[a],-s[b],x[a,b]])
        # at least r-1 selected parts among k-2: sequential counter on "some vertex of part i selected"
        prev=[None]*(r)   # prev[j] literal: count>=j among processed
        prev[0]=True
        for i in range(k):
            if i in P: continue
            sel=[s[v] for v in s if part[v]==i];cur=[True]+[None]*(r-1)
            for j in range(1,r):
                if prev[j-1] is None: continue
                c+=1;cur[j]=c
                opts=[]  # cur[j] -> prev[j] or (sel and prev[j-1])
                pj=[prev[j]] if prev[j] else []
                F.append([-c]+pj+sel)
                if prev[j-1] is not True: F.append([-c]+pj+[prev[j-1]])
            prev=cur
        F.append([prev[r-1]] if prev[r-1] else [])
    return part,x,F,c
def find(k,r,sizes):
    part,x,F,c=cnf(k,r,sizes)
    if [] in F: return None
    with Glucose4(bootstrap_with=F) as s:
        if not s.solve(): return None
        M=set(s.get_model());return part,[p for p in x if x[p] in M]
