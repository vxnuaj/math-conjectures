"""Exact transfer for two-terminal multichain counts. Python 3.9+, standard library."""
from collections import defaultdict
from math import comb
from hashlib import sha256

TOP = (1,) * 10
BOTTOM = (1, 2, 1) * 4 + (1,1)
BRIDGE = 9
REPEATS = 100

def advance(table, side, width, j):
    # A key (s,b,c) means that side s is joined to the source at time 1.
    # The other side appears at b and first reaches the source at c.
    # Ties are allowed. Each history is stored just once.
    out = defaultdict(int)
    weights = [0] + [(j+1-t)**width - (j-t)**width for t in range(1, j+1)]
    for (s,b,c), n in table.items():
        if s == side and c > 1:
            out[s,b,c] += weights[1]*n
        else:
            for t in range(1, (j if b == c else b)+1):
                out[1-side, t, max(t,c)] += weights[t]*n
    return out

def bridge_table(j, h):
    ways = {}
    for b in range(1,j+1):
        for m in range(b,j+1):
            if m == b:
                ways[b,m] = comb(h+b-1,h)
            else:
                ways[b,m] = sum(comb(m-2+u,u)*comb(m-b+h-1-u,h-1-u)
                                for u in range(h))
    return ways

def bridge(table, j, ways):
    out = defaultdict(int)
    for (s,b,c), n in table.items():
        for m in range(b,j+1):
            out[s,b,min(m,c)] += ways[b,m]*n
    return out

def count(j, repeats=REPEATS, top=TOP, bottom=BOTTOM, h=BRIDGE):
    table = {(0,1,1):1}
    ways = bridge_table(j,h)
    for _ in range(repeats):
        for side, word in enumerate((top,bottom)):
            for width in word:
                table = advance(table,side,width,j)
        table = bridge(table,j,ways)
    # Attach the second terminal at time 1.
    return sum(table.values())

def describe(j,n):
    s = str(n)
    print(j, len(s), s[:16], sha256(s.encode('ascii')).hexdigest(), flush=True)

if __name__ == '__main__':
    from pathlib import Path
    values = []
    for j in range(20,25):
        x = count(j)
        describe(j,x)
        values.append(x)
    a,b,c,d,e = values
    if any(y <= (1<<120)*x for x,y in zip(values,values[1:])):
        raise ArithmeticError("Growth bound failed")
    if 5*c*c >= 3*b*d or 5*d*d >= 3*c*e:
        raise ArithmeticError("Ratio bound failed")
    print([10**12*y*y//(x*z) for x,y,z in ((b,c,d),(c,d,e))])
    print('Min growth exponent', min((y//x).bit_length()-1 for x,y in zip(values,values[1:])))
    ref = Path(__file__).with_name('counts.txt').read_text()
    if ref != ''.join(f'{j} {x}\n' for j,x in enumerate(values,20)):
        raise ArithmeticError('Different result from counts.txt')
    print("Both ratio bounds and all growth bounds verified.")
