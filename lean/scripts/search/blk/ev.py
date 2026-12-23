import sys, numpy as np, itertools, json
from functools import lru_cache
def load(fn):
    a=np.loadtxt(fn,skiprows=1,dtype=np.int64); return a
cache={}
def inst(n,kind):
    k=(n,kind)
    if k not in cache:
        import subprocess
        fn=f"/tmp/blk/i_{n}{kind}.txt"
        import os
        if not os.path.exists(fn): subprocess.run(["python3","/tmp/blk/gen.py",str(n),kind,"1","0",fn],check=True,capture_output=True)
        cache[k]=load(fn)
    return cache[k]
def q(n,kind,a):
    x,z=a>>n,a&((1<<n)-1); v=bin(x&z).count('1')
    if kind=='e': v+=((x>>(n-1))&1)+((z>>(n-1))&1)
    return v&1
def stats(n,kind,bits):
    A=inst(n,kind); b=np.array(bits)
    viol=(b[A[:,0]]^b[A[:,1]]^b[A[:,2]]^A[:,3])
    VW=int(viol.sum()); VQ=int((viol*A[:,4]).sum()); LW=len(A); LQ=int(A[:,4].sum())
    n0=sum(1 for a in range(4**n) if q(n,kind,a)==0)
    tau=6*LW-12*VW+3*4**n-2; sig=1+3*(n0-1)+6*LQ-12*VQ
    return tau,sig,n0,4**n-n0,VW,VQ
def join(a,b):
    t1,s1,n01,n11=a[:4]; t2,s2,n02,n12=b[:4]
    num=3*s1*s2+(t1-s1)*(t2-s2); assert num%3==0
    return (t1*t2,num//3,n01*n02+n11*n12,n01*n12+n11*n02)
def Vq(n,x):
    N=n-1; b=(4**N-2**N)//2; L=((4**N-1)*(4**N-4)+12*b*(b-1))//12
    num=1+3*(x[2]-1)+6*L-x[1]; assert num%12==0, num
    return num//12, L
