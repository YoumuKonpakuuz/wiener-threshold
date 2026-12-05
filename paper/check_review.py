#!/usr/bin/env python3
"""V6 review diagnostics. Standard library only, with assertions enabled.
The proof in the paper is elementary; the DP checks here are independent diagnostics.
"""
from collections import Counter
from check_compact import add, balanced_score, check_graph, cut, n0, scores, solve, split_brooms, shape_code, EX


def early_witness():
    # Lengths to supports, not to the leaves, are 2,2,3.
    G=[[]]
    for length in (2,2,3):
        u=0
        for _ in range(length): u=add(G,u)
        for _ in range(2): add(G,u)
    assert len(G)==14 and scores(G)==(342,7)
    n=len(G); cuts=[]
    def dfs(u,p):
        q=1
        for v in G[u]:
            if v==p: continue
            z=dfs(v,u);q+=z;cuts.append(min(z,n-z))
        return q
    assert dfs(0,-1)==14
    assert Counter(cuts)=={1:6,3:3,4:3,5:1}
    assert sum(q*(n-q) for q in cuts)==cut(G)==check_graph(G,7,7)==342
    assert balanced_score(7,7)==339
    assert shape_code(G)==shape_code(EX[7,7][0])
    print('EARLY WITNESS: k=7,d=7,n=14; cut multiplicities 1:6,3:3,4:3,5:1; W=342>339; BFS and cuts agree')


def reentry():
    # Check exact scores and counts at the two newly covered values, and j=3.
    expect={3:((284,3),(342,1),(406,1)),4:((912,2),(1030,1),(1164,1)),5:((2110,2),(2315,1),(2528,1))}
    for j,expected in expect.items():
        d=2*(j*j//4)+3
        row=[];status=[]
        for k,opt in zip(range(2*j,2*j+3),expected):
            n=d+k; wb=balanced_score(k,d); w,c=solve(n,d)
            assert (w,c)==opt and w>=wb
            status.append('loss' if w>wb else ('unique' if c==1 else 'tie'))
            row.append((n,wb,w,c))
        assert status==(['tie','loss','loss'] if j==3 else ['tie','unique','loss'])
        print(f'RE-ENTRY j={j},d={d}: (n,broom,max,count) {row}; {status}')
    # Diagnostic only: the following identities hold symbolically for all j.
    for j in range(4,10001):
        d=2*(j*j//4)+3
        assert n0(j)==d+2*j
        assert n0(j+1)-(d+2*j+2)==j+(j%2)>0
    print('THRESHOLD IDENTITIES: 9997 integer diagnostic samples, j=4..10000')
    print('ALL V6 REVIEW DIAGNOSTICS PASSED')

if __name__=='__main__':
    early_witness();reentry()
