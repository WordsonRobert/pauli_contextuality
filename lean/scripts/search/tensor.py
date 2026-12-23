import itertools, sys
import numpy as np
def vecs(d): return [t for t in itertools.product([0,1],repeat=d) if any(t)]
p3=vecs(6); s1=[int(l) for l in open('tb_w5.txt')]
idx3={p:i for i,p in enumerate(p3)}
p6=vecs(12)
P,L=open('w11.txt').readline().split()
lines=np.loadtxt('w11.txt',skiprows=1,dtype=np.int64)
for e1 in (0,1):
  for e2 in (0,1):
    def bit(t,e):
      return e if not any(t) else s1[idx3[t]]
    x=np.array([ bit(p[0:3]+p[6:9],e1) ^ bit(p[3:6]+p[9:12],e2) for p in p6],dtype=np.int64)
    v=(x[lines[:,0]]^x[lines[:,1]]^x[lines[:,2]]^lines[:,3]).sum()
    print(e1,e2,v)
    np.savetxt(f'tens_{e1}{e2}.txt',x,fmt='%d')
