#!/usr/bin/env python3
"""Exact, standard-library checks for the compact Wiener-threshold note.
Run with Python >=3.10 and assertions enabled. No input files or network needed.
Checks the nineteen quadratic minima and the level-profile proof of all
fourteen early classifications. The old 345 comparisons, unrestricted DP,
and explicit tree scores are independent cross-checks, not proof premises.
The theorem proofs use no finite tree optimisation.
A small exhaustive enumeration cross-checks the DP.
"""
from functools import lru_cache
from math import comb
from collections import deque
from fractions import Fraction
import time


def n0(m): return 1 + 2 * ((m + 2)**2 // 4)
def threshold(k): return 4 if k == 1 else 5 if k == 2 else 2*k+2 if k < 8 else n0(k//2)+1

def path(d):
    G = [[] for _ in range(d+1)]
    for i in range(d): G[i].append(i+1); G[i+1].append(i)
    return G

def add(G, parent):
    v = len(G); G.append([parent]); G[parent].append(v); return v

def broom(k, d):
    G = path(d); r=k-1
    for pos, t in [(1,r//2),(d-1,(r+1)//2)]:
        for _ in range(t): add(G,pos)
    return G

def scores(G):
    n=len(G); total=0; diam=0
    for x in range(n):
        dist=[-1]*n; dist[x]=0; Q=deque([x])
        while Q:
            u=Q.popleft()
            for v in G[u]:
                if dist[v]<0: dist[v]=dist[u]+1; Q.append(v)
        assert min(dist)>=0
        total+=sum(dist); diam=max(diam,max(dist))
    assert total%2==0
    return total//2,diam

def cut(G):
    n=len(G)
    def visit(u,p):
        q=1; w=0
        for v in G[u]:
            if v==p: continue
            s,z=visit(v,u); q+=s; w+=z+s*(n-s)
        return q,w
    assert sum(map(len,G))==2*(n-1)
    q,w=visit(0,-1); assert q==n
    return w

def check_graph(G,k,d):
    w,diam=scores(G); assert len(G)==k+d and diam==d and cut(G)==w
    return w

def balanced_score(k,d): return check_graph(broom(k,d),k,d)

def shape_code(G):
    # Canonical unrooted tree code via minimum rooted code over all vertices.
    def rooted(u,p): return tuple(sorted(rooted(v,u) for v in G[u] if v!=p))
    return min(rooted(u,-1) for u in range(len(G)))

def split_brooms(k,d):
    r=k-1; m=k//2
    out={}
    for mask in range(4):
        G=path(d)
        ok=True
        for i,t in enumerate((r//2,(r+1)//2)):
            pos=1 if i==0 else d-1
            if not(mask>>i&1):
                for _ in range(t): add(G,pos)
            elif t!=m: ok=False; break
            else:
                # Existing path support has one existing leaf. Give it floor(m/2)
                # total leaves, and add another support carrying ceil(m/2) leaves.
                for _ in range(m//2-1): add(G,pos)
                other=add(G,2 if i==0 else d-2)
                for _ in range((m+1)//2): add(G,other)
        if ok:
            code=shape_code(G); out[code]=check_graph(G,k,d)
    return out


def diagnostic_checks():
    # These diagnostics are not finite guards required by the proof. The paper
    # proves both endpoint signs for every m>=6 using concavity and a discriminant.
    signs=0
    for m in range(6,51):
        D=2*(m*m//4)
        for e in range(1,m+1):
            a=m+e
            for p in range(2,2*m+1):
                Q=max(D,2*p-3)
                def six_L(c):
                    return ((p-1)*(3*p*(Q+2*m+3-2*c)-p*(p+7)-3*c*c)
                            +6*e*e*Q-12*e*(a-c)*(a-c-1))
                assert six_L(m)>0 and six_L(a)>0,(m,e,p)
                signs+=2
    print(f'DIAGNOSTIC {signs} integer endpoint signs, m=6..50 (not proof cells)',flush=True)

    # Construct examples independently, before and after the two transformations.
    # An even case d=2p puts the chosen fork at the actual centre. Nonempty
    # remaining branches attach at the selected fork as a third child.
    examples=0
    for p in range(2,8):
        for d in (2*p,2*p+1,2*p+4):
            for t1,t2 in ((1,1),(2,3),(4,2)):
                for R in (0,p,p+2):
                    s=t1+t2; c=s+p-2; b=2; a=c+R; k=a+b+1; n=k+d
                    for e in (1,c):
                        def extra_branch(G,at,length,size):
                            assert size>=length
                            u=at
                            for _ in range(length-1): u=add(G,u)
                            for _ in range(size-length+1): add(G,u)
                        def tree(stage):
                            G=path(d)
                            if stage==0:
                                for _ in range(t1-1): add(G,1)
                                extra_branch(G,p,p,p-1+t2)
                                right=b
                            else:
                                for _ in range(c-(e if stage==2 else 0)): add(G,1)
                                right=b+(e if stage==2 else 0)
                            if R: extra_branch(G,p,p,R)
                            for _ in range(right): add(G,d-1)
                            return G
                        w0,w1,w2=(check_graph(tree(stage),k,d) for stage in (0,1,2))
                        u=p-1
                        merge=Fraction(u,6)*(3*n*(u+1)-5-12*t1*t2-12*s*u-10*u*u-3*u)
                        transfer=e*((a-b-e)*(d-2)-2*R*(p-1))
                        assert w1-w0==merge and w2-w1==transfer,(p,d,t1,t2,R,e)
                        examples+=1
    print(f'DIAGNOSTIC {examples} explicit merge/transfer examples, including forks at even centres',flush=True)

# Unrestricted rooted-tree dynamic programme. At each exact height, a child
# of size q is tall (height h-1) or short (height < h-1). The state records
# (score, count) with a capped number of tall children. Each child group
# contributes unordered multisets of optimal rooted shapes.
@lru_cache(maxsize=None)
def solve(n,d):
    h=d//2
    # best[h][s] is (internal edge-cut score, number of rooted isomorphism classes).
    best=[{1:(0,1)}]
    # Store optimal forests with >=2 tall children for an even central root.
    center_even=None
    for height in range(1,h+1):
        # All trees of height <height-1 with the same size: keep score max.
        short={}
        for row in best[:-1]:
            for q,(w,c) in row.items():
                old=short.get(q)
                if old is None or w>old[0]: short[q]=(w,c)
                elif w==old[0]: short[q]=(w,old[1]+c)
        groups=[]
        for flag,row in ((0,short),(1,best[-1])):
            for q,(w,c) in row.items():
                if q<n: groups.append((q,flag,w+q*(n-q),c))
        # Each forest is uniquely specified by its multiset in each group.
        dp={(0,0):(0,1)}
        for q,flag,w,c in groups:
            nxt=dict(dp)
            for (size,tall),(score,ways) in dp.items():
                for t in range(1,(n-1-size)//q+1):
                    key=(size+t*q,min(2,tall+t*flag))
                    value=score+t*w; count=ways*comb(c+t-1,t)
                    old=nxt.get(key)
                    if old is None or value>old[0]: nxt[key]=(value,count)
                    elif value==old[0]: nxt[key]=(value,old[1]+count)
            dp=nxt
        row={}
        for (size,tall),(score,count) in dp.items():
            if not tall: continue
            s=size+1;old=row.get(s)
            if old is None or score>old[0]: row[s]=(score,count)
            elif score==old[0]: row[s]=(score,old[1]+count)
        best.append(row)
        if height==h: center_even=dp.get((n-1,2))
    if d%2==0:
        assert center_even is not None
        return center_even
    opt=None; row=best[h]
    for q,(w,c) in row.items():
        r=n-q
        if r<q or r not in row: continue
        z,v=row[r]; score=w+z+q*r
        count=c*v if r!=q else comb(c+1,2)
        if opt is None or score>opt[0]: opt=(score,count)
        elif score==opt[0]: opt=(score,opt[1]+count)
    assert opt is not None
    return opt

# Explicit rooted representatives from the public full manuscript.
def S(j): return tuple([()]*j)
def U(A,t=1):
    for _ in range(t): A=(A,)
    return A
def R(*xs): return tuple(sorted(xs))
def make(A,B=None):
    G=[[]]
    def rec(root,C):
        for child in C: rec(add(G,root),child)
    rec(0,A)
    if B is not None: rec(add(G,0),B)
    return G
EX={
 (6,4):[make(R(S(2),S(2),S(2)))],
 (6,5):[make(U(S(2)),R(S(2),S(2))),make(U(S(3)),R(S(1),S(2)))],
 (6,6):[make(R(U(S(1)),U(S(2)),U(S(2))))],
 (6,7):[make(U(S(2),2),R(U(S(1)),U(S(2)))),make(U(S(3),2),U(R(S(1),S(2)))),make(U(S(3),2),U(S(4),2))],
 (7,4):[make(R(S(2),S(2),S(3)))],
 (7,5):[make(U(S(3)),R(S(2),S(2)))],
 (7,6):[make(R(U(S(2)),U(S(2)),U(S(2))))],
 (7,7):[make(U(S(2),2),R(U(S(2)),U(S(2))))],
 (7,8):[make(R(U(S(1),2),U(S(2),2),U(S(2),2)))],
 (8,4):[make(R(S(2),S(3),S(3)))],
 (8,5):[make(U(S(3)),R(S(2),S(3))),make(R(S(1),S(2)),R(S(2),S(2))),make(U(S(4)),R(S(2),S(2)))],
 (8,6):[make(R(U(S(2)),U(S(2)),U(S(3))))],
 (8,7):[make(U(S(3),2),R(U(S(2)),U(S(2))))],
 (8,8):[make(R(U(S(2),2),U(S(2),2),U(S(2),2)))],
 (8,9):[make(U(S(2),3),R(U(S(2),2),U(S(2),2)))],
 (8,10):[make(R(U(S(1),3),U(S(2),3),U(S(2),3)))],
 (8,11):[make(U(S(4),4),U(R(S(2),S(2)),3)),make(U(S(4),4),U(S(5),4))],
}

# Complete arithmetic table from the merge-and-balance lemma. The values
# are exact; there is no tree enumeration in this part of the proof.
NONPOS = {
    3: [(2,2,0)], 4: [], 5: [(3,3,0),(4,3,0)],
    6: [(4,3,0)], 7: [(5,4,-4),(6,4,-4)], 8: [],
    9: [(5,3,0),(6,4,-2),(6,5,-8),(7,5,-16),(8,5,-8)],
    10: [], 11: [(9,7,-2)],
}
ROW_COUNTS=[(1,1),(3,3),(9,7),(14,12),(28,22),(37,31),(62,54),(76,52),(115,85)]

def fork_tree(k,d,a,p,t1,t2):
    # c=a: both selected branches exhaust all first-side extras.
    assert a==t1+t2+p-2 and 2*p<=d
    G=path(d)
    for _ in range(t1-1): add(G,1)
    v=p
    for _ in range(p-1): v=add(G,v)
    for _ in range(t2): add(G,v)
    for _ in range(k-1-a): add(G,d-1)
    return G

def small_arithmetic():
    total=admissible=nonpositive=0
    predictions={}
    for k in range(3,12):
        r=k-1; m=k//2; nk=threshold(k)-1; d0=nk-k
        assert nk>=n0(m) and d0>=4
        rows=[]; seen=feasible=0
        candidates={shape_code(broom(k,d0)):balanced_score(k,d0)}
        if nk==n0(m):
            candidates.update(split_brooms(k,d0))
            assert len(candidates)==(2 if k%2==0 else 3)
            assert len(set(candidates.values()))==1
        for a in range(m+1,r+1):
            b=r-a; e=a-m
            for c in range(max(m,2),a+1):
                R=a-c
                for p in range(2,c+1):
                    seen+=1
                    s=c-p+2; d=max(d0,2*p); n=d+k
                    C=Fraction((s-2)**2-s%2,p)+4*(s-2)+Fraction(10*p+7,3)
                    if n>C: continue
                    feasible+=1
                    A=p*(p-1)//2
                    slope=A+e*(a-b-e)
                    G=A*(n-C)+e*(a-b-e)*(d-2)-2*e*R*(R-1)
                    assert G.denominator==1 and slope>0
                    if G>0: continue
                    assert c==a and d==d0 and G+slope>0,(k,a,c,p,G,slope)
                    rows.append((a,p,int(G)))
                    # Independently build every leaf partition in each row;
                    # verify the exact gap and keep its shape and score.
                    for t1 in range(1,s):
                        t2=s-t1
                        tree=fork_tree(k,d,a,p,t1,t2)
                        w=check_graph(tree,k,d)
                        assert balanced_score(k,d)-w==G+2*(p-1)*(s*s//4-t1*t2)
                        candidates[shape_code(tree)]=w
        assert rows==NONPOS[k] and (seen,feasible)==ROW_COUNTS[k-3]
        total+=seen;admissible+=feasible;nonpositive+=len(rows)
        best=max(candidates.values()); winners={C for C,w in candidates.items() if w==best}
        wb=balanced_score(k,d0)
        expected={3:(48,2),4:(98,2),5:(176,2),6:(284,3),7:(436,1),8:(912,2),9:(876,1),10:(2110,2),11:(2022,1)}[k]
        assert (best,len(winners))==expected and (best>wb or len(winners)>1)
        if k in (6,7,8):
            assert winners=={shape_code(G) for G in EX[k,d0]}
        if k in (9,11):
            h=d0//2
            G=make(tuple([U(S(2),h-2)]*3))
            assert check_graph(G,k,d0)==best and winners=={shape_code(G)}
        predictions[k]=(best,len(winners))
        print(f'ARITHMETIC k={k:2} checked={seen:3} admissible={feasible:3} nonpositive={rows}; boundary max={best} count={len(winners)} broom={wb}',flush=True)
    assert (total,admissible,nonpositive)==(345,267,12)
    print(f'ARITHMETIC TOTAL {total} triples, {admissible} pass necessary condition, {nonpositive} nonpositive rows; no finite graph optimisation used',flush=True)
    return predictions


QUADRATIC_MINIMA={3:[0],4:[9],5:[9,-6],6:[24,-6],7:[12,6,-33],9:[9,0,-12,-96],11:[24,30,84,120,108,-12]}

def reduced_gap(k,d,v,p):
    m=k//2; eps=2*m+1-k; z=m+v; n=k+d
    eta=(z-p)%2; D=d-2
    Z=(p-1)*(3*p*(n-2*z)-p*(p+7)-3*z*z+3*eta)+6*v*(v+eps)*D
    assert Z%6==0
    return Z//6

def quadratic_checks(*, remainder_samples=True):
    rows={}; total=0; remainder_checks=0; large_p_checks=0
    for k in range(3,12):
        m=k//2; eps=2*m+1-k; nk=threshold(k)-1; dk=nk-k; D=dk-2
        assert D>=2*(m-eps) and nk>=n0(m)
        mins=[]; retained=[]
        for p in range(2,dk//2+1):
            lo=max(1,p-m); hi=m-eps
            if lo>hi: continue
            alpha=6*D-3*(p-1); beta=6*eps*D-6*(p-1)*(m+p)
            gamma=(p-1)*(3*p*(nk-2*m)-p*(p+7)-3*m*m)
            assert alpha>0
            P=lambda v: alpha*v*v+beta*v+gamma
            v0=max(lo,min(hi,(-beta+alpha)//(2*alpha)))
            minimum=P(v0); mins.append(minimum)
            assert minimum==min(P(v) for v in range(lo,hi+1))
            # Recover the entire nonpositive interval by monotonicity on either side.
            candidates=[]
            if minimum<=0:
                l=v0; h=v0
                while l>lo and P(l-1)<=0: l-=1
                while h<hi and P(h+1)<=0: h+=1
                candidates=list(range(l,h+1))
            assert candidates==[v for v in range(lo,hi+1) if P(v)<=0]
            for v in candidates:
                gap=reduced_gap(k,dk,v,p)
                assert 6*gap==P(v)+3*(p-1)*((m+v-p)%2)
                if gap<=0:
                    assert gap>=-2*D and gap+p*(p-1)//2+v*(v+eps)>0
                    retained.append((m+v,p,gap))
        if k in QUADRATIC_MINIMA:
            assert mins==QUADRATIC_MINIMA[k]; total+=len(mins)
            print(f'QUADRATIC k={k:2} minima={mins}',flush=True)
        else:
            assert k in (8,10) and min(mins)>0
            for p in range(2,dk//2+1):
                for v in range(max(1,p-m),m-eps+1):
                    odd=reduced_gap(k+1,dk-1,v,p)
                    assert reduced_gap(k,dk,v,p)==odd+v*(dk-2+v)
        assert sorted(retained)==NONPOS[k]
        rows[k]=sorted(retained)
        for p in range(dk//2+1,2*m-eps+1):
            for v in range(max(1,p-m),m-eps+1):
                const=4*p*p-(2*m+4-eps)*p-4*m*m+4*eps*m-4*eps*eps
                F=reduced_gap(k,2*p,v,p)
                assert 6*F==(p-1)*((3*v-p-m+2*eps)**2+3*((m+v-p)%2)+const)
                assert F>0
                large_p_checks+=1
        if remainder_samples:
            # Check the new exact remainder identity on all small-budget tuples,
            # including those that fail the local necessary condition, at first d and d+1.
            for e in range(1,m-eps+1):
                a=m+e
                for c in range(max(2,m),a+1):
                    v=c-m; R=a-c
                    for p in range(2,c+1):
                        for d in (max(dk,2*p),max(dk,2*p)+1):
                            A=p*(p-1)//2; s=c-p+2; D=d-2
                            C=Fraction((s-2)**2-s%2,p)+4*(s-2)+Fraction(10*p+7,3)
                            G=A*(k+d-C)+e*(e+eps)*D-2*e*R*(R-1)
                            F=reduced_gap(k,d,v,p)
                            assert F==A*(k+d-C)+v*(v+eps)*D
                            assert G-F==R*((e+v+eps)*D-2*e*(R-1))
                            assert G-F>=R*(2*v+1+eps)*D
                            if v==0: assert F>=0
                            else: assert F>=-2*D
                            if R: assert G>0
                            remainder_checks+=1
    assert total==19 and sum(map(len,rows.values()))==12
    print(f'QUADRATIC TOTAL {total} minima, 12 nonpositive boundary rows; {large_p_checks} high-fork diagnostic checks, {remainder_checks} remainder diagnostic checks',flush=True)

# Profile proof: an extremal tree has all leaves at the last rooted level.
# With q vertices on a level and total descendant mass t, cut squares are
# at least the balanced sum Q(t,q). Equal interior level counts force chains.
@lru_cache(maxsize=None)
def partitions(s,h,lo=0):
    if h==0: return ((),) if s==0 else ()
    return tuple((x,)+tail for x in range(lo,s//h+1) for tail in partitions(s-x,h-1,x))

def min_squares(t,q):
    u,v=divmod(t,q)
    return q*u*u+v*(2*u+1)

def profile_upper(n,L):
    return sum(n*sum(L[j:])-min_squares(sum(L[j:]),q) for j,q in enumerate(L))

def profile_graph(L):
    assert len(L)>=2 and len(set(L[:-1]))==1 and L[-1]>=L[0]
    q=L[0]; u,v=divmod(L[-1],q)
    return R(*(U(S(u+(j<v)),len(L)-2) for j in range(q)))

def profile_checks(*, crosscheck_dp=True):
    cells=profile_count=0; lines=[]
    for k in (6,7,8):
        for d in range(4,threshold(k)-k-1):
            n=k+d; h=d//2; r=k-1; candidates=[]
            if d%2==0:
                profiles=[tuple(2+x for x in P) for P in partitions(r,h)]
                profile_count+=len(profiles)
                bounds={L:profile_upper(n,L) for L in profiles}
                lines.append(f'EVEN k={k} d={d}: '+ '; '.join(f'{L}:{w}' for L,w in bounds.items()))
                if (k,d)==(8,10):
                    # Every loss from a level-square bound is even. For the two
                    # 760 profiles, adjacent balanced cuts are incompatible.
                    assert {L:w for L,w in bounds.items() if w>=759}=={
                        (2,3,3,3,6):761,(2,2,2,3,8):760,(2,2,3,3,7):760,(3,3,3,3,5):759}
                    # 761: level-2 sizes sum 15. If loss <=2 they are 5,5,5
                    # or 4,5,6. At level 1 the singleton group has size <=7,
                    # so level-1 square loss >=4, a contradiction.
                    assert 7**2+10**2-min_squares(17,2)==4
                    assert 4**2+5**2+6**2-min_squares(15,3)==2
                    # 760: the singleton parent size is <=5 or <=6, respectively,
                    # below the balanced minimum (6 or 7).
                    assert 1+4<13//2 and 1+5<15//2
                    for L in ((2,3,3,3,6),(2,2,2,3,8),(2,2,3,3,7)):
                        bounds[L]-=4 if L==(2,3,3,3,6) else 2
                best=max(bounds.values())
                for L,w in bounds.items():
                    if w==best: candidates.append((L,None,make(profile_graph(L))))
            else:
                side={}
                for a in range(r+1):
                    profiles=[tuple(1+x for x in P) for P in partitions(a,h)]
                    profile_count+=len(profiles)
                    bounds={L:profile_upper(n,L) for L in profiles}
                    u=max(bounds.values()); side[a]=(u,[L for L,w in bounds.items() if w==u])
                vals=[side[a][0]+side[r-a][0]+(h+1+a)*(h+1+r-a) for a in range(r//2+1)]
                best=max(vals)
                lines.append(f'ODD k={k} d={d}: side maxima by a={[side[a][0] for a in range(r+1)]}, paired upper bounds={vals}')
                for a,w in enumerate(vals):
                    if w!=best: continue
                    for L in side[a][1]:
                        for M in side[r-a][1]:
                            candidates.append((L,M,make(profile_graph(L),profile_graph(M))))
            codes={shape_code(G) for L,M,G in candidates}
            assert all(check_graph(G,k,d)==best for L,M,G in candidates)
            assert codes=={shape_code(G) for G in EX[k,d]}
            if crosscheck_dp:
                assert solve(n,d)==(best,len(codes)) # diagnostic only
            print(f'PROFILE k={k} d={d} max={best} count={len(codes)} patterns={[(L,M) for L,M,G in candidates]}',flush=True)
            cells+=1
    assert (cells,profile_count)==(14,195)
    print(f'PROFILE TOTAL {cells} classifications, {profile_count} scalar profiles, zero unrestricted tree-optimisation proof cells',flush=True)
    for line in lines: print(line,flush=True)

def finite_checks(predictions):
    cells=0; reps=0
    for k in (6,7,8):
        D=threshold(k)-k
        for d in range(4,D-1):
            n=k+d; w,count=solve(n,d); wb=balanced_score(k,d)
            gs=EX[k,d]; assert len(gs)==len({shape_code(g) for g in gs})==count
            assert all(check_graph(g,k,d)==w for g in gs)
            assert w>wb
            reps+=len(gs);cells+=1
            print(f'CLASSIFICATION CELL k={k:2} d={d:2} n={n:2} max={w:6} count={count} broom={wb}',flush=True)
    assert cells==14 and reps==17
    print(f'INDEPENDENT EARLY DP {cells} cells; {reps} early exceptional representatives (not proof premises)',flush=True)
    # These unrestricted DP calls are independent checks of the new arithmetic
    # proof, not assumptions in it. They include all nine boundary cells and
    # the first unique order, a total of eighteen cells.
    for k,prediction in predictions.items():
        D=threshold(k)-k
        assert solve(k+D-1,D-1)==prediction
        assert solve(k+D,D)==(balanced_score(k,D),1)
        print(f'INDEPENDENT DP k={k:2} boundary and next order agree',flush=True)
    for n,w,c,wb in ((99,148888,2,148888),(100,152662,1,152662),(101,156450,1,156438)):
        assert solve(n,75)==(w,c) and balanced_score(n-75,75)==wb
        print(f'ILLUSTRATION d=75 n={n} max={w} count={c} broom={wb}',flush=True)

def contraction_diagnostic(G,d,w):
    # On peripheral trees of odd diameter or even degree-two centre, directly
    # contract a central edge and verify the strict non-broom gap increment.
    if d<4: return False
    n=len(G); k=n-d; ecc=[]
    for x in range(n):
        dist=[-1]*n; dist[x]=0; Q=deque([x])
        while Q:
            u=Q.popleft()
            for v in G[u]:
                if dist[v]<0: dist[v]=dist[u]+1; Q.append(v)
        ecc.append(max(dist))
    if any(ecc[u]!=d for u in range(n) if len(G[u])==1): return False
    ctr=[u for u in range(n) if ecc[u]==min(ecc)]
    if len(ctr)==2: x,y=ctr
    elif len(G[ctr[0]])==2: x,y=ctr[0],G[ctr[0]][0]
    else: return False
    assert y in G[x]
    remap={v:i for i,v in enumerate(u for u in range(n) if u!=y)}
    remap[y]=remap[x]; H=[[] for _ in range(n-1)]
    for u in range(n):
        for v in G[u]:
            if u<v and remap[u]!=remap[v]:
                H[remap[u]].append(remap[v]); H[remap[v]].append(remap[u])
    wh=check_graph(H,k,d-1)
    increment=(balanced_score(k,d)-w)-(balanced_score(k,d-1)-wh)
    if shape_code(G)==shape_code(broom(k,d)): assert increment==0
    else: assert increment>0,(n,d,increment)
    return True

def small_exhaustive():
    # Independent completeness check: every tree can be obtained by adding a leaf
    # to a smaller tree. The canonical code removes unrooted duplicates.
    counts=[1,1,1,2,3,6,11,23,47,106,235,551]
    trees=[[[]]]; total=1; cells=0; contractions=0
    for n in range(2,13):
        nxt={}
        for G in trees:
            for u in range(n-1):
                H=[list(vs) for vs in G]; add(H,u)
                nxt[shape_code(H)]=H
        trees=list(nxt.values()); total+=len(trees)
        assert len(trees)==counts[n-1]
        opt={}
        for G in trees:
            w,d=scores(G); assert w==cut(G)
            if contraction_diagnostic(G,d,w): contractions+=1
            if d<3: continue
            old=opt.get(d)
            if old is None or w>old[0]: opt[d]=(w,1)
            elif w==old[0]: opt[d]=(w,old[1]+1)
        assert len(opt)==max(0,n-3)
        for d,v in opt.items(): assert solve(n,d)==v,(n,d,v,solve(n,d))
        cells+=len(opt)
    assert total==987 and cells==45
    print(f'EXHAUSTIVE CROSS-CHECK {total} unlabelled trees, orders 1..12; {cells} cells (d>=3)',flush=True)
    print(f'DIAGNOSTIC {contractions} explicit centre contractions from the same exhaustive set',flush=True)

if __name__=='__main__':
    t=time.monotonic()
    quadratic_checks(); profile_checks(); predictions=small_arithmetic(); finite_checks(predictions); diagnostic_checks(); small_exhaustive()
    for p in range(3,22,2):
        G=make(tuple([U(S(2),p-2)]*3))
        assert balanced_score(p+4,2*p)-check_graph(G,p+4,2*p)==Fraction((p-1)*(2*p*p-13*p-9),6)
    print('DIAGNOSTIC exact three-arm polynomial: 10 odd arm lengths p=3..21',flush=True)
    print(f'ALL CHECKS PASSED; elapsed {time.monotonic()-t:.3f}s')
