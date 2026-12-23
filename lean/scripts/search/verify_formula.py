import numpy as np
from prodtrace import *
t3=[0]+[int(l) for l in open('/tmp/sa/tb_w5.txt')]
t4=[0]+[int(l) for l in open('w7bits.txt')]
def blockvals(n,kind,bits):
    b=Block(n,kind,bits=list(bits)); D=2**n
    A=b.A; B=b.B; S=(A+B)/2; T=(A-B)/2
    tau=np.trace(A@A@A).real/D; sig=np.trace(S@S@S).real/D
    return tau,sig, np.trace(T@T@T).real/D, np.trace(S@S@T).real/D
for (n,k,bits) in [(3,'e',t3),(3,'h',t3),(4,'h',t4),(4,'e',t4)]:
    print(n,k,blockvals(n,k,bits))
def join(v1,v2):
    (t1,s1),(t2,s2)=v1,v2
    return (t1*t2, s1*s2+(t1-s1)*(t2-s2)/3)
e3=blockvals(3,'e',t3)[:2]; h3=blockvals(3,'h',t3)[:2]; h4=blockvals(4,'h',t4)[:2]; e4=blockvals(4,'e',t4)[:2]
def Vq(n,sig):
    d=2**(n-1); L=(d*d-1)*(2*d+1)*(d-2)//6; X=(2*d+1)*(d-1)*... if False else None
    return L
# |Q-| on n qubits: 2^(2n-1) - 2^(n-1) - 1 nonzero singular points
for name,parts,n in [('6',[e3,h3],6),('7',[e4,h3],7),('8',[e4,h4],8),('9',[e3,h3,h3],9),('10',[e4,h3,h3],10),('11',[e4,h4,h3],11)]:
    v=parts[0]
    for p in parts[1:]: v=join(v,p)
    d=2**(n-1); L=(d*d-1)*(2*d+1)*(d-2)//6; X=2**(2*n-1)-2**(n-1)-1
    V=(1+3*X+6*L-v[1])/12
    print(name,V)
