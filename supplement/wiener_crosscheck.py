"""Independent distance and canonical-center checks; requires NetworkX."""
import networkx as nx
from wiener_extremal import finite,finite_candidates,end_candidates,large,sz,cat

def rooted_graph(g,t,parent=None):
    v=len(g); g.add_node(v)
    if parent is not None:
        g.add_edge(parent,v)
    for c in t:
        rooted_graph(g,c,v)
    return v

def join(t,u,length):
    g=nx.Graph(); a=rooted_graph(g,t); b=rooted_graph(g,u)
    for _ in range(length-1):
        v=len(g); g.add_edge(a,v); a=v
    g.add_edge(a,b)
    return g

def from_center(d,t):
    if d%2:
        return join(*t,1)
    g=nx.Graph(); rooted_graph(g,t); return g

def signature(g):
    def rooted(v,p=None):
        return tuple(sorted(rooted(u,v) for u in g[v] if u!=p))
    c=nx.center(g)
    if len(c)==1:
        return (0,rooted(c[0]))
    a,b=c
    return (1,tuple(sorted((rooted(a,b),rooted(b,a)))))

def distance_w(g):
    return sum(sum(dist.values()) for _,dist in nx.all_pairs_shortest_path_length(g))//2

def check_candidates():
    count=0
    for r in (5,6,7):
        d0=2*r+1
        for d in range(2,d0+2):
            n=d+r+1; center={}
            for value,t in finite_candidates(d,r):
                g=from_center(d,t)
                assert nx.is_tree(g) and len(g)==n and nx.diameter(g)==d
                assert distance_w(g)==value
                key=signature(g); assert key not in center
                center[key]=value; count+=1
            if d>=d0:
                ends={}
                for t,u in end_candidates(r):
                    g=join(t,u,d-2*r); value=large(d,r,t,u)
                    assert nx.is_tree(g) and len(g)==n and nx.diameter(g)==d
                    assert distance_w(g)==value
                    key=signature(g); assert key not in ends
                    ends[key]=value; count+=1
                assert center==ends
        print('candidate checks through k=',r+1,':',count,flush=True)
    print('total candidate checks',count,flush=True)

def bfs(g,root):
    dist={root:0}; q=[root]
    for v in q:
        for u in g[v]:
            if u not in dist:
                dist[u]=dist[v]+1; q.append(u)
    return q[-1],dist[q[-1]]

def check_all():
    total=0
    for n in range(8,18):
        best={}; counts={}; num=0
        for g in nx.nonisomorphic_trees(n):
            num+=1; d=bfs(g,bfs(g,0)[0])[1]
            if n-d not in (6,7,8) or d<2:
                continue
            v=distance_w(g)
            if v>best.get(d,-1): best[d]=v; counts[d]=1
            elif v==best[d]: counts[d]+=1
        for d,v in best.items():
            mx,ts,_=finite(d,n-d-1)
            assert (v,counts[d])==(mx,len(ts))
        total+=num
        print(n,num,sorted((d,best[d],counts[d]) for d in best),flush=True)
    print('total full trees',total)

if __name__=='__main__':
    print('NetworkX',nx.__version__,flush=True)
    check_candidates()
    check_all()
