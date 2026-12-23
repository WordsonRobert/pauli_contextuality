import numpy as np, sys, itertools
from prodtrace import *
t3=[0]+[int(l) for l in open('/tmp/sa/tb_w5.txt')]
t4=[0]+[int(l) for l in open('w7bits.txt')]
# sanity: W-only tau via A blocks: violations of W on n qubits = (6L_W - tr(M^3)/D)/12, M = ⊗A - c I
def violW(blocks):
    n=sum(b.n for b in blocks); D=2**n; c=np.prod([b.g0 for b in blocks])
    t3_=np.prod([b.tr[('A','A','A')] for b in blocks]); t2=np.prod([b.tr[('A','A')] for b in blocks]); t1=np.prod([b.tr[('A',)] for b in blocks])
    tr3=t3_-3*c*t2+3*c*c*t1-c**3*D
    LW=(4**n-1)*(4**n-4)//12
    return (6*LW-tr3/D)/12, LW
specs={6:'e3 h3',7:'e3 h4',8:'e4 h4',9:'e3 h3 h3',10:'e4 h3 h3',11:'e4 h4 h3','11b':'e3 h4 h4',
       '7x':'e4 h3','10x':'e3 h4 h3','8x':'e3 h3 h2'}
for key,sp in specs.items():
    bl=[]
    for tok in sp.split():
        t,n=tok[0],int(tok[1])
        bits={3:t3,4:t4}.get(n)
        if bits is None: bits=[0]*(4**n)
        bl.append(Block(n,t,bits=list(bits)))
    v,L=viol(bl); vw,LW=violW(bl)
    print(key,sp,'Q- viol',v,'L',L,round(v/L,5),'| W viol',vw,LW,flush=True)
