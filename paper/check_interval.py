#!/usr/bin/env python3
"""Independent diagnostics for the V5 polynomial proof and pre-transition interval.
Python 3.10+, standard library only. Neither this finite sampling nor DP is a
premise of the interval theorem; the manuscript proves it for unbounded m.
"""
from fractions import Fraction as Fr
from time import monotonic
from check_compact import n0, reduced_gap, split_brooms, solve


def L(m, p, Q):
    return ((2*Q-p+1)*((p-2)*(3*Q-p)-6*m-9)
            -3*(p-1)*(m+p)**2)


def polynomial_checks():
    identities = 0
    for m in range(6, 101):
        b = Fr(3*m+2, 2)
        l4 = L(m, 4, 3*m-1)
        lb = L(m, b, 3*m-1)
        assert l4 == 63*m*m-270*m-29 > 0
        assert lb == Fr(90*m**3-531*m*m+48*m+40, 4) > 0
        assert L(m,b,2*b-3) == lb
        # Check the two chord/translation identities at half-integer fork lengths.
        for p2 in range(8,4*m+1):
            p = Fr(p2, 2)
            Q = max(3*m-1,2*p-3)
            if p <= b:
                chord = ((b-p)*l4+(p-4)*lb)/(b-4)
                assert L(m,p,Q) == chord+(p-4)*(b-p)*(2*p+24*m+5)
            else:
                x = p-b
                assert L(m,p,Q) == lb+x*(3*m*(20*m-51)+(48*m-43)*x+12*x*x)
            assert L(m,p,Q)>0
            identities+=1
    print(f'POLYNOMIAL identities: {identities} half-integer samples, m=6..100')
    count=0
    for m in range(6,61):
        for eps in (0,1):
            k=2*m+1-eps
            for v in range(1,m-eps+1):
                for p in range(2,m+v+1):
                    # Smallest integer Q satisfying both scalar hypotheses and diameter.
                    Q=max(3*m-1,(m*m-2*m-2)//2,2*p-2-eps)
                    d=Q+eps+2
                    assert Q>=3*m-1 and m*m-2*Q<=2*m+3 and 2*p<=d
                    # Verify the exact parity-sensitive gap with the weaker bound.
                    six_lower=(3*(2*Q-p+1)*v*v-6*(p-1)*(m+p)*v
                               +(p-1)*((p-2)*(3*Q-p)+6*Q-3*m*m))
                    assert 6*reduced_gap(k,d,v,p)>=six_lower>0,(m,eps,p,v,Q)
                    count+=1
    print(f'GENERAL GAP: {count} feasible minimal-order scalar tuples; m=6..60')


def broom_cut(k,d):
    r=k-1;n=k+d;a=r//2
    return (r+2)*(n-1)+sum((j+1+a)*(n-j-1-a) for j in range(1,d-1))


def interval_checks():
    # Test every order in the asserted interval for m=8,9,10. Test the first,
    # middle and last for m=11,12,13. All are independent full-tree DP cells.
    tested=0;graphs=0
    for m in range(8,14):
        lo,hi=n0(m-1)+1,n0(m)-1
        assert n0(m)-lo<=m+1
        for k in (2*m,2*m+1):
            eps=2*m+1-k
            for n in (range(lo,hi+1) if m<=10 else sorted({lo,(lo+hi)//2,hi})):
                d=n-k;Q=n-2*m-3;D=d-2
                assert Q>=3*m-1 and m*m-2*Q<=2*m+3 and D>=2*m
                # Fork with c=m cannot have p>=3 in this interval.
                for p in range(3,m+1):
                    assert Fr(m*m,p)+2*m+Fr(p+7,3)<n
                expected=broom_cut(k,d)+(2-eps)*(n0(m)-n)
                witnesses=split_brooms(k,d)
                assert max(witnesses.values())==expected
                assert sum(w==expected for w in witnesses.values())==1
                graphs+=len(witnesses)
                assert solve(n,d)==(expected,1),(m,k,n,expected,solve(n,d))
                tested+=1
        print(f'INTERVAL m={m}: n={lo}..{hi}; both parities; sample checks agree')
    print(f'INTERVAL TOTAL: {tested} independent DP cells, {graphs} distinct explicit candidates, no DP proof premise')
    # The re-entry illustration follows from theorem, corollary and edge cuts.
    vals=[]
    for n in (99,100,101):
        k=n-75;m=k//2;eps=2*m+1-k
        wb=broom_cut(k,75)
        expected=wb+(2-eps)*max(0,n0(m)-n)
        assert expected=={99:148888,100:152662,101:156450}[n]
        vals.append((n,wb,expected))
    print('DIAMETER 75 analytic cut arithmetic:',vals)

if __name__=='__main__':
    t=monotonic()
    polynomial_checks(); interval_checks()
    print(f'ALL V5 INTERVAL DIAGNOSTICS PASSED; elapsed {monotonic()-t:.3f}s')
