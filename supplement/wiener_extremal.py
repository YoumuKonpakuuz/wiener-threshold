"""Exact fixed-diameter Wiener maximization (Python standard library)."""
from functools import lru_cache

@lru_cache(None)
def trees(h, s):
    """Canonical rooted trees of size s with all leaves at depth h."""
    if h == 0:
        return ((),) if s == 1 else ()
    if s < h + 1:
        return ()
    choices = sorted((z, t) for z in range(h, s) for t in trees(h-1, z))
    out = []
    def rec(rem, start, children):
        if rem == 0:
            out.append(tuple(sorted(children)))
            return
        for j in range(start, len(choices)):
            z, t = choices[j]
            if z > rem:
                break
            rec(rem-z, j, children+[t])
    rec(s-1, 0, [])
    assert len(out) == len(set(out))
    return tuple(out)

@lru_cache(None)
def sz(t):
    return 1 + sum(map(sz, t))

@lru_cache(None)
def cuts(t):
    return tuple(q for c in t for q in (sz(c), *cuts(c)))

def w(t, n):
    return sum(q*(n-q) for q in cuts(t))

def finite_candidates(d, r):
    n = d+r+1
    h = d//2
    if d % 2 == 0:
        return [(w(t,n), t) for t in trees(h,n) if len(t)>=2]
    return [(w(t,n)+w(u,n)+a*(n-a), (t,u))
            for a in range(h+1,n//2+1) for t in trees(h,a)
            for u in trees(h,n-a) if a!=n-a or t<=u]

def finite(d, r):
    opts = finite_candidates(d,r)
    mx = max(v for v,_ in opts)
    return mx,[t for v,t in opts if v==mx],len(opts)

def cat(d, r):
    n = d+r+1
    a = r//2
    # All r+2 leaf edges, followed by the d-2 internal path edges.
    if d==2:
        return (n-1)**2  # star, not B_{d,r}
    return (r+2)*(n-1)+sum((j+1+a)*(n-j-1-a) for j in range(1,d-1))

def polynomial(d,r):
    n=d+r+1; a=r//2; b=r-a
    num=n**3-n-3*n*(a*(a+1)+b*(b+1))+a*(a+1)*(2*a+7)+b*(b+1)*(2*b+7)
    assert num%6==0
    return num//6

def catend(r,a):
    assert r>=1
    t=((),)*(a+1)
    for _ in range(r-1):
        t=(t,)
    return t

def end_candidates(r):
    return [(t,u) for a in range(r//2+1) for t in trees(r,r+1+a)
            for u in trees(r,2*r+1-a) if a*2!=r or t<=u]

def large(d,r,t,u):
    assert d>=2*r+1
    n=d+r+1; a=sz(t)
    return w(t,n)+w(u,n)+sum((a+j)*(n-a-j) for j in range(d-2*r))

def gaps(r):
    d0=2*r+1
    opts=end_candidates(r)
    broom=(catend(r,r//2),catend(r,r-r//2))
    assert broom in opts
    for d in (d0,d0+1):
        assert cat(d,r)==large(d,r,*broom)==polynomial(d,r)
    out=[]
    for t,u in opts:
        if (t,u)==broom:
            continue
        g0=cat(d0,r)-large(d0,r,t,u)
        g1=cat(d0+1,r)-large(d0+1,r,t,u)
        slope=g1-g0
        assert slope>0
        out.append((g0,slope))
    return len(opts),out

def threshold(k):
    """Least N>=k+3 such that B is uniquely optimal for all n>=N."""
    assert k>=1
    if k==1:
        return 4
    r=k-1; d0=2*r+1
    _,gs=gaps(r)
    # For d>=d0, gap=g0+slope*(d-d0). Strict positivity required.
    D=max([d0]+[d0+(-g)//s+1 for g,s in gs])
    bad=[]
    for d in range(3,d0):
        mx,ts,_=finite(d,r)
        if mx!=cat(d,r) or len(ts)!=1:
            bad.append(d)
    if D>d0:
        return D+k
    return max([2]+bad)+1+k

def enc(t):
    return 'o' if not t else '['+','.join(map(enc,t))+']'

def describe(d,t):
    return enc(t) if d%2==0 else enc(t[0])+' | '+enc(t[1])

def main():
    for r in (5,6,7):
        d0=2*r+1; c,gs=gaps(r)
        assert all(g>0 for g,s in gs)
        print('k',r+1,'threshold',threshold(r+1),'end candidates',c,'min gap',min(g for g,s in gs),'min slope',min(s for g,s in gs))
        for d in range(2,d0+2):
            mx,ts,c=finite(d,r)
            b=cat(d,r)
            if d>=3:
                assert b==polynomial(d,r)
            status='star' if d==2 else ('unique' if mx==b and len(ts)==1 else 'tie' if mx==b else 'beaten')
            print(d,d+r+1,mx,b,len(ts),c,status, '; '.join(describe(d,t) for t in ts) if status in ('tie','beaten') else '')
        for d in (d0,d0+1):
            vals=[large(d,r,t,u) for t,u in end_candidates(r)]
            mx,ts,c=finite(d,r)
            assert (max(vals),vals.count(max(vals)),len(vals))==(mx,len(ts),c)

def extension():
    for k in range(9,13):
        r=k-1; N=threshold(k); d=N-k
        mx,ts,_=finite(d-1,r)
        assert mx>cat(d-1,r) or len(ts)>1
        cur,cur_ts,_=finite(d,r)
        assert cur==cat(d,r) and len(cur_ts)==1
        print(k,N,d,mx,cat(d-1,r),len(ts),gaps(r)[0])

if __name__=='__main__':
    main()
    print('extension: k,N,d,previous max,previous broom,previous ties,end count')
    extension()
