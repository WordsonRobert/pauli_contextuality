import itertools, sys, numpy as np
n=6; k=int(sys.argv[1]); seed=int(sys.argv[2]); fname=sys.argv[3]
rng=np.random.default_rng(seed)
def vecs(d,nz=True): return [t for t in itertools.product([0,1],repeat=d) if (any(t) or not nz)]
qm=lambda p:(sum(p[i]*p[n+i] for i in range(n))+p[0]+p[n])%2
pts=[p for p in vecs(2*n) if qm(p)==0]
lines=np.loadtxt(fname,skiprows=1,dtype=np.int64)
lab=lambda t: int(''.join(map(str,t)),2)
i1=np.array([lab(p[0:k]+p[n:n+k]) for p in pts]); i2=np.array([lab(p[k:n]+p[n+k:2*n]) for p in pts])
A1=i1[lines[:,:3]]; A2=i2[lines[:,:3]]; sg=lines[:,3]
def cost(s1,s2):
    x1=s1[A1]; x2=s2[A2]
    return int(((x1[:,0]^x1[:,1]^x1[:,2]^x2[:,0]^x2[:,1]^x2[:,2]^sg)).sum())
best=None
for rep in range(int(sys.argv[4])):
    s1=rng.integers(0,2,4**k); s2=rng.integers(0,2,4**(n-k)); c=cost(s1,s2)
    improved=True
    while improved:
        improved=False
        for which,s in ((0,s1),(1,s2)):
            for j in rng.permutation(len(s)):
                s[j]^=1; c2=cost(s1,s2)
                if c2<c: c=c2; improved=True
                else: s[j]^=1
    print(rep,c,flush=True)
    if best is None or c<best[0]:
        best=(c,s1.copy(),s2.copy())
c,s1,s2=best
x=s1[i1]^s2[i2]
np.savetxt(f'prod_qm11_k{k}.txt',x,fmt='%d'); print('best',c)
