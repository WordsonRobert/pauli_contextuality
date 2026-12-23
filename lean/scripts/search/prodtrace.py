import itertools, numpy as np, sys
X=np.array([[0,1],[1,0]],complex); Z=np.array([[1,0],[0,-1]],complex); I2=np.eye(2)
def pauli(x,z):
    n=len(x); M=np.array([[1]],complex)
    for i in range(n):
        m=I2
        if x[i] and z[i]: m=1j*X@Z
        elif x[i]: m=X
        elif z[i]: m=Z
        M=np.kron(M,m)
    return M
def labels(n): return list(itertools.product([0,1],repeat=2*n))  # (x..., z...) lex incl zero first
class Block:
    def __init__(s,n,kind,bits=None,rng=None):
        s.n=n; s.kind=kind; s.labs=labels(n)
        s.P=np.array([pauli(l[:n],l[n:]) for l in s.labs])
        def q(l):
            v=sum(l[i]*l[n+i] for i in range(n))
            if kind=='e': v+=l[0]+l[n]
            return v%2
        s.sq=np.array([(-1)**q(l) for l in s.labs])
        s.bits=np.array(bits if bits is not None else rng.integers(0,2,4**n))
        s.update()
    def update(s):
        g=(-1.0)**s.bits
        s.A=np.tensordot(g,s.P,1); s.B=np.tensordot(g*s.sq,s.P,1); s.g0=g[0]
        s.tr={}
        for w in itertools.product('AB',repeat=3):
            M=np.eye(2**s.n)
            for c in w: M=M@(s.A if c=='A' else s.B)
            s.tr[w]=np.trace(M).real
        for w in itertools.product('AB',repeat=2):
            s.tr[w]=np.trace((s.A if w[0]=='A' else s.B)@(s.A if w[1]=='A' else s.B)).real
        s.tr[('A',)]=np.trace(s.A).real; s.tr[('B',)]=np.trace(s.B).real
def total_q_kind(blocks):
    e=sum(1 for b in blocks if b.kind=='e')%2
    return 'e' if e else 'h'
def nlines(n,kind):
    # count lines of quadric on n qubits: use formula via points; Q-: (d^2-1)(2d+1)(d-2)/6 with d=2^(n-1)
    d=2**(n-1)
    if kind=='e': return (d*d-1)*(2*d+1)*(d-2)//6
    else: return (d*d-1)*(2*d-1)*(d+2)//6   # hyperbolic analogue
def trT(blocks,k):
    tot=0.0
    for w in itertools.product('AB',repeat=k):
        p=1.0
        for b in blocks: p*=b.tr[w]
        tot+=p
    return tot/2**k
def viol(blocks):
    n=sum(b.n for b in blocks); D=2**n
    c=np.prod([b.g0 for b in blocks])
    t3=trT(blocks,3); t2=trT(blocks,2); t1=trT(blocks,1)
    tr3=t3-3*c*t2+3*c*c*t1-c**3*D
    L=nlines(n,total_q_kind(blocks))
    return (6*L-tr3/D)/12, L
def optimize(blocks,rng,sweeps=50):
    v,L=viol(blocks)
    for sw in range(sweeps):
        imp=False
        for b in blocks:
            for j in rng.permutation(len(b.bits)):
                b.bits[j]^=1; b.update(); v2,_=viol(blocks)
                if v2<v-1e-6: v=v2; imp=True
                else: b.bits[j]^=1; b.update()
        if not imp: break
    return v,L
