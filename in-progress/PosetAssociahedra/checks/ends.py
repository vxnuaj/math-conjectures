"""Check the finite weak-chain identities of Section 6 by direct enumeration.

Use blocks on three vertices with edges pr and pv. A_{t+1}=t+1.
Each subset is stored as a bit mask. For the tail enumeration a permanently
present extra vertex represents the rest of the network.
"""
from functools import lru_cache


@lru_cache(None)
def graph(n, mode):
    m = 3*n
    edges = [(i, i+1) for i in range(0,m,3)]+[(i, i+2) for i in range(0,m,3)]
    edges.extend((i+1, i+3) for i in range(0,m-3,3))
    if mode == 'cycle':
        edges.append((m-2, 0))
    if mode in ('L','C'):
        edges.append((m-2,m))
    if mode in ('R','C'):
        edges.append((0,m))
    adj = [0]*(m+1)
    for i,k in edges:
        adj[i] |= 1<<k
        adj[k] |= 1<<i
    return adj


def connected(mask, adj):
    if not mask:
        return False
    seen = active = mask & -mask
    while active:
        bit = active & -active
        active ^= bit
        new = adj[bit.bit_length()-1] & mask & ~seen
        seen |= new
        active |= new
    return seen==mask


@lru_cache(None)
def direct(n, mode):
    if n==0:
        return (1,1,1)
    adj = graph(n, mode)
    tail = mode in ('L','R','C')
    top = 1<<(3*n)
    # Within a block the edge pr makes a trace regular exactly when
    # p and r are both present.
    ok = [connected(x | (top if tail else 0),adj) for x in range(top)]
    ways = [int(ok[x] and (any((x>>i)&3==3 for i in range(0,3*n,3)) != tail))
            for x in range(top)]
    results = [sum(ways)]
    for _ in range(2):
        # Sum the number of chains over all subsets of the new last set.
        for bit in (1<<i for i in range(3*n)):
            for x in range(top):
                if x & bit:
                    ways[x] += ways[x^bit]
        for x in range(top):
            if not ok[x]:
                ways[x] = 0
        results.append(sum(ways))
    return tuple(results)


def check():
    tests=0
    for n in (3,4,5):
        for t in (1,2,3):
            a=t+1
            def val(i, mode):
                return direct(i,mode)[t-1]
            path=sum(val(i,'L')*val(k,'R')*a**(n-i-k)
                     for i in range(n) for k in range(n-i))
            cycle=a**n+n*sum(val(i,'C')*a**(n-i) for i in range(1,n))
            for value, mode in ((path,'path'),(cycle,'cycle')):
                actual=val(n,mode)
                if actual!=value:
                    raise ArithmeticError((n,t,mode,actual,value))
                tests += 1
    print(f'All {tests} weak-chain identities passed.')


if __name__=='__main__':
    check()
