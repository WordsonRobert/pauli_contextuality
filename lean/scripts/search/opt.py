import sys, subprocess, os; sys.path.insert(0,'/tmp/blk'); from ev import *
def optblock(m,kind,partner,secs=20,seed=1,init=None,T0=None):
    tp,sp=partner[0],partner[1]
    assert (tp-sp)%3==0
    b=(tp-sp)//3; a=sp-b
    g=1
    import math
    g=math.gcd(abs(a),abs(b)) or 1
    a//=g; b//=g
    fn=f"/tmp/blk/w_{m}{kind}_{a}_{b}.txt"
    if not os.path.exists(fn): subprocess.run(["python3","/tmp/blk/gen.py",str(m),kind,str(a),str(b),fn],check=True,capture_output=True)
    out=f"/tmp/blk/b_{m}{kind}_{seed}.txt"
    T=T0 if T0 else 3.0*max(abs(a),abs(b))
    r=subprocess.run(["/tmp/blk/saw",fn,str(secs),str(seed),init or "-",out,str(T)],capture_output=True,text=True)
    bits=[int(l) for l in open(out)]
    return bits, stats(m,kind,bits)
if __name__=="__main__":
    m=int(sys.argv[1]);kind=sys.argv[2];tp=int(sys.argv[3]);sp=int(sys.argv[4])
    best=None
    for seed in range(1,4):
        bits,st=optblock(m,kind,(tp,sp),secs=float(sys.argv[5]),seed=seed)
        obj=st[1]*(sp-(tp-sp)/3)+st[0]*(tp-sp)/3
        print(seed,st,obj,flush=True)
