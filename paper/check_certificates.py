#!/usr/bin/env python3
"""Replay finite arithmetic and explicit witnesses, without tree optimisation.

The unbounded inequalities and the completeness/equality arguments remain
mathematical proofs in the note and supplement. This is not a Lean proof.
The original unrestricted DP and exhaustive enumeration are not invoked.
"""
import check_compact as c
import check_review as review


def forbidden_optimisation(*args, **kwargs):
    raise RuntimeError('Unrestricted optimisation is forbidden in certificate mode')


def boundary_witnesses():
    expected = {3:(48,2), 4:(98,2), 5:(176,2), 6:(284,3), 7:(436,1),
                8:(912,2), 9:(876,1), 10:(2110,2), 11:(2022,1)}
    for k,(best,count) in expected.items():
        m=k//2; n=c.threshold(k)-1; d=n-k
        wb=c.balanced_score(k,d)
        candidates={c.shape_code(c.broom(k,d)):wb}
        if n==c.n0(m):
            candidates.update(c.split_brooms(k,d))
            assert len(candidates)==(2 if k%2==0 else 3)
            assert set(candidates.values())=={wb}
        # Exactly the surviving rows of Table 1, with every positive leaf split.
        for a,p,F in c.NONPOS[k]:
            s=a-p+2
            for t1 in range(1,s):
                t2=s-t1
                G=c.fork_tree(k,d,a,p,t1,t2)
                w=c.check_graph(G,k,d)
                assert wb-w==F+2*(p-1)*(s*s//4-t1*t2)
                code=c.shape_code(G)
                assert code not in candidates or candidates[code]==w
                candidates[code]=w
        assert max(candidates.values())==best
        winners={code for code,w in candidates.items() if w==best}
        assert len(winners)==count
        assert best>wb or count>1
        if k in (6,7,8):
            assert winners=={c.shape_code(G) for G in c.EX[k,d]}
        if k in (9,11):
            G=c.make(tuple([c.U(c.S(2),d//2-2)]*3))
            assert c.check_graph(G,k,d)==best
            assert winners=={c.shape_code(G)}
        print(f'BOUNDARY k={k}: n={n}, d={d}, max={best}, count={count}, broom={wb}')


def explicit_examples():
    # The paper, not this code, establishes global optimality at these orders.
    for n,expected in ((99,148888),(100,152662),(101,156450)):
        k=n-75;m=k//2;d=75;eps=2*m+1-k
        wb=c.balanced_score(k,d)
        if n==c.n0(m):
            w=max(c.split_brooms(k,d).values())
        elif n>c.n0(m):
            w=wb
        else:
            assert m>=8 and c.n0(m-1)<n<c.n0(m)
            w=wb+(2-eps)*(c.n0(m)-n)
            assert max(c.split_brooms(k,d).values())==w
        assert w==expected
        print(f'DIAMETER 75 explicit cut/BFS scores: n={n}, score={w}')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    # Fail closed if these paths accidentally begin calling the old optimizer.
    c.solve=forbidden_optimisation
    review.solve=forbidden_optimisation
    c.small_exhaustive=forbidden_optimisation
    c.finite_checks=forbidden_optimisation
    c.quadratic_checks(remainder_samples=False)
    c.profile_checks(crosscheck_dp=False)
    boundary_witnesses(); review.early_witness(); explicit_examples()
    print('CERTIFICATE REPLAY PASSED (no unrestricted DP or tree enumeration invoked)')
