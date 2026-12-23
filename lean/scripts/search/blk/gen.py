# gen.py n kind wQ wW out  -> W(2n-1,2) lines on n qubits, weight wQ+wW if line in quadric(kind) else wW
import sys, itertools
n=int(sys.argv[1]); kind=sys.argv[2]; wQ=int(sys.argv[3]); wW=int(sys.argv[4]); out=sys.argv[5]
N=4**n
def xz(a): return a>>n, a&((1<<n)-1)
def pc(v): return bin(v).count('1')
def y(a): x,z=xz(a); return pc(x&z)
def om(a,b): ax,az=xz(a); bx,bz=xz(b); return (pc(ax&bz)+pc(az&bx))&1
def q(a):
    x,z=xz(a); v=pc(x&z)
    if kind=='e': v+=((x>>(n-1))&1)+((z>>(n-1))&1)
    return v&1
lines=[]
for a in range(1,N):
    for b in range(a+1,N):
        c=a^b
        if c<=b or om(a,b): continue
        ax,az=xz(a); bx,bz=xz(b)
        e=(y(a)+y(b)-y(c)+2*pc(az&bx))%4
        assert e in (0,2)
        inq = q(a)==0 and q(b)==0 and q(c)==0
        lines.append((a,b,c,e//2, wW+(wQ if inq else 0)))
with open(out,'w') as f:
    f.write(f"{N} {len(lines)}\n")
    for l in lines: f.write("%d %d %d %d %d\n"%l)
print(len(lines))
