import itertools, numpy as np
n=6
allv=[t for t in itertools.product([0,1],repeat=12) if any(t)]
x=np.array([int(l) for l in open('tens_00.txt')])
qm=lambda p:(sum(p[i]*p[n+i] for i in range(n))+p[0]+p[n])%2
sel=[i for i,p in enumerate(allv) if qm(p)==0]
xq=x[sel]
lines=np.loadtxt('qm11.txt',skiprows=1,dtype=np.int64)
print((xq[lines[:,0]]^xq[lines[:,1]]^xq[lines[:,2]]^lines[:,3]).sum())
