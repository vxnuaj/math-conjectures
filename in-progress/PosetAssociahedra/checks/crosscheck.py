"""Independent verification by series/parallel composition, from the right.
No imports from verify.py. No unimodal-word formula or layer compression.
"""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from hashlib import sha256

def count(j, repeats=100, ntop=10, diamonds=4, straight=2, bridge_edges=10):
    labels=range(1,j+1)
    # Table of a two-terminal network, conditional on its endpoint labels.
    # At every threshold all components must touch a terminal.  The key
    # is the first threshold where the terminals lie in the same component.
    @lru_cache(None)
    def edge(a,b):
        return {max(a,b):1}

    def series(U,V):
        @lru_cache(None)
        def tab(a,b):
            z=defaultdict(int)
            for t in labels:
                for p,x in U(a,t).items():
                    for q,y in V(t,b).items():
                        if p==t or q==t: # shared terminal can be forgotten
                            z[max(p,q)]+=x*y
            return dict(z)
        return tab

    def parallel(U,V):
        @lru_cache(None)
        def tab(a,b):
            z=defaultdict(int)
            for p,x in U(a,b).items():
                for q,y in V(a,b).items():
                    z[min(p,q)] += x*y
            return dict(z)
        return tab

    def path(length):
        t=edge
        for _ in range(length-1):
            t=series(t,edge)
        return t

    # Travelling right to left, two ordinary edges, then four
    # diamonds each followed by an ordinary edge. Each diamond is
    # the parallel composition of two distinguishable two-edge paths.
    diamond=parallel(path(2),path(2))
    lower=path(straight)
    for _ in range(diamonds):
        lower=series(series(lower,diamond),edge)
    upper=path(ntop)
    rung=path(bridge_edges)
    @lru_cache(None)
    def transitions(mode,a,b,p):
        out=defaultdict(int)
        if mode==0:
            for q,y in rung(a,b).items():
                out[a,b,min(p,q)] += y
        elif mode==1:
            for t in (labels if b==1 else (1,)):
                for q,y in upper(a,t).items():
                    if p==a or q==a:
                        out[t,b,max(p,q)] += y
        else:
            for t in (labels if a==1 else (1,)):
                for q,y in lower(b,t).items():
                    if p==b or q==b:
                        out[a,t,max(p,q)] += y
        return list(out.items())

    # Right terminal is active at level 1.  Every component must reach
    # an exposed endpoint.  At least one endpoint must be active at 1.
    state={(a,b,max(a,b)):1 for a in labels for b in labels if min(a,b)==1}
    for i in range(repeats):
        for mode in (0,1,2):
            out=defaultdict(int)
            for key,n in state.items():
                for new,factor in transitions(mode,*key):
                    out[new]+=factor*n
            state=out
    # The two left endpoints are identified as the first terminal.
    return sum(n for (a,b,p),n in state.items() if a==b==1)

if __name__=='__main__':
    reference=Path(__file__).with_name('counts.txt')
    saved=dict(tuple(map(int,line.split())) for line in reference.read_text().splitlines())
    numbers=[]
    for j in range(20,25):
        n=count(j)
        if n!=saved[j]:
            raise ArithmeticError(f'Disagreement at j={j}')
        numbers.append(n)
        print(j,sha256(str(n).encode("ascii")).hexdigest(), 'OK', flush=True)
    if any(y <= 2**120*x for x,y in zip(numbers,numbers[1:])):
        raise ArithmeticError('Growth inequality failed')
    for i in (2,3):
        if 5*numbers[i]**2 >= 3*numbers[i-1]*numbers[i+1]:
            raise ArithmeticError('Ratio inequality failed')
    print("Independent table verified.")
