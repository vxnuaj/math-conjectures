"""Build the graph literally and test small cases by exhaustive enumeration."""
import verify
import crosscheck
from itertools import product


def build(periods, upper, diamonds, extra, bridge):
    adj = [set()]
    def vertex(*neighbours):
        v = len(adj)
        adj.append(set(neighbours))
        for u in neighbours:
            adj[u].add(v)
        return v
    x = y = 0
    for _ in range(periods):
        for _ in range(upper):
            x = vertex(x)
        for _ in range(diamonds):
            y = vertex(y)
            y = vertex(vertex(y),vertex(y))
        for _ in range(extra):
            y = vertex(y)
        w = x
        for _ in range(bridge-1):
            w = vertex(w)
        adj[w].add(y)
        adj[y].add(w)
    vertex(x,y)
    return adj


def brute(adj, j):
    # Enumerate every internal labelling. Check connectivity by DFS,
    # without using either program's recurrence.
    answer = 0
    for labels in product(range(1,j+1), repeat=len(adj)-2):
        times = (1,)+labels+(1,)
        for h in range(1,j):
            current = {i for i,t in enumerate(times) if t<=h}
            stack = [0]
            current.remove(0)
            while stack:
                v = stack.pop()
                for u in adj[v]:
                    if u in current:
                        current.remove(u)
                        stack.append(u)
            if current:
                break
        else:
            answer += 1
    return answer


def check():
    g = build(100,10,4,2,10)
    if len(g)!=3702 or sum(map(len,g))!=2*4202 or max(map(len,g))!=3:
        raise RuntimeError('Unexpected full graph size or degree')
    colour = {0:0}
    stack = [0]
    while stack:
        v = stack.pop()
        for u in g[v]:
            if u not in colour:
                colour[u] = 1-colour[v]
                stack.append(u)
            if colour[u]==colour[v]:
                raise RuntimeError('Not bipartite')
    if len(colour)!=len(g) or colour[0]==colour[len(g)-1]:
        raise RuntimeError('Connectivity or terminal colour error')
    print('Full graph has 3702 vertices, 4202 edges and maximum degree 3.')
    tests = [(1,1,0,1,1,6), (1,2,0,2,3,5), (1,1,1,1,3,4),
             (1,2,1,1,2,4), (1,1,1,2,4,3), (2,1,0,1,2,5),
             (2,1,1,1,1,3), (2,2,1,1,2,2), (3,1,0,1,3,2)]
    total = 0
    for r,x,m,e,h,limit in tests:
        graph = build(r,x,m,e,h)
        for j in range(1,limit+1):
            a = brute(graph,j)
            b = verify.count(j,r,(1,)*x,(1,2,1)*m+(1,)*e,h-1)
            c = crosscheck.count(j,r,x,m,e,h)
            if a!=b or a!=c:
                raise ArithmeticError((r,x,m,e,h,j,a,b,c))
            total += 1
    print(f'All {total} exhaustive comparisons passed.')


if __name__=='__main__':
    check()
