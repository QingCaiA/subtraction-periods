"""Independent finite checks. No block data are used to generate the game or find its cycle."""
import json

def least_cycle(w):
    # A second occurrence of w in ww marks the first cyclic shift fixing w.
    return (w+w).index(w,1)

def properties(seq, a, b):
    p=least_cycle(seq[a:b])
    onset=max((i+1 for i in range(a) if seq[i]!=seq[i+p]), default=0)
    if seq[onset:-p]!=seq[onset+p:]:
        raise ValueError("transient or cyclic mismatch")
    return p,onset

def direct(m,k):
    moves=(k,k+m,3*k-1,3*k+m)
    g=bytearray()
    o=bytearray()
    states={}
    width=max(moves)
    for n in range(2000000):
        legal=[n-s for s in moves if s<=n]
        seen={g[i] for i in legal}
        g.append(next(x for x in range(5) if x not in seen))
        o.append(int(not any(o[i] for i in legal)))
        if o[n]!=(g[n]==0):raise ValueError("projection")
        if len(g)<width:continue
        i=len(g)-width
        window=bytes(g[i:])
        if window in states:
            a=states[window]
            p,left=properties(o,a,i)
            q,right=properties(g,a,i)
            return g,(p,q,left,right),[a,i,width]
        states[window]=i
    raise ValueError("no repeated state within the finite check cap")

def table(m,k,t):
    if t==0:
        return bytes([0]*k+[1]*k+[2]*m+[0]*(k-m-1)+[2]+[3]*m+[1]*(k-m-1)+[3]+[2]*(m-1))
    u=[2]*m
    u[(t-1)%m]=3
    v=[5-x for x in u]
    return bytes([4 if t==1 else u[0]]+[0]*(k-1)+[v[0]]+[1]*(k-1)+u+[0]*(k-m)+v+[1]*(k-m)+u[:-1])

def check(m,k):
    g,actual,windows=direct(m,k)
    p=4*k+m-1
    if k>=2*m:
        if actual!=(p,m*p,3*k,p+1):raise ValueError((m,k,actual))
        predicted=b"".join(table(m,k,t) for t in range(len(g)//p+1))
        if g!=predicted[:len(g)]:raise ValueError((m,k,"table"))
        a=tuple(g[4*k-1-s] for s in (k,k+m,3*k-1,3*k+m))
        b=tuple(g[p+2*k+m-1-s] for s in (k,k+m,3*k-1,3*k+m))
        if a!=(2,2 if k==2*m else 0,1,0) or b!=(1,0,3 if k==2*m else 1,3):
            raise ValueError(("edges",m,k,a,b))
    return dict(m=m,k=k,p_out=actual[0],p_sg=actual[1],mu_out=actual[2],mu_sg=actual[3],
                equal_SG_window_starts_and_width=windows,terms=len(g))

def main():
    cases=[check(m,k) for m in range(2,33) for k in range(2*m,2*m+17)]
    cases+=[check(50,100),check(64,129),check(99,198)]
    sample=[x for x in cases if (x["m"],x["k"]) in [(2,4),(2,5),(3,6),(4,8),(6,12),(99,198)]]
    print(json.dumps(dict(grid="2..32, k=2m..2m+16 plus (50,100), (64,129), (99,198)",
        cases=len(cases),boundary=sum(c["k"]==2*c["m"] for c in cases),
        terms=sum(c["terms"] for c in cases),examples=sample,
        outside=[check(3,5),check(4,6)],status="PASS"),indent=2))
if __name__=="__main__":
    main()
