import numpy as np, sys, json
from prodtrace import *
combos={'7a':'e3 h3 h1','7b':'e3 h2 h2','7c':'e2 h3 h2','8a':'e3 h3 h2','8b':'e2 h3 h3','9a':'e3 h3 h3','10a':'e3 h3 h3 h1','10b':'e3 h3 h2 h2','11a':'e3 h3 h3 h2','6c':'e3 h2 h1','6d':'e2 h2 h2'}
keys=sys.argv[1].split(','); rng=np.random.default_rng(int(sys.argv[2]))
e3=np.load('e3_0.npy'); h3=np.load('h3_0.npy')
for key in keys:
    spec=[(t[0],int(t[1])) for t in combos[key].split()]
    best=None
    for rep in range(int(sys.argv[3])):
        bl=[]; used_h3=False
        for (t,n) in spec:
            if rep==0 and n==3 and t=='e': bl.append(Block(3,'e',bits=e3.copy()))
            elif rep==0 and n==3 and t=='h': bl.append(Block(3,'h',bits=h3.copy()))
            else: bl.append(Block(n,t,rng=rng))
        v,L=optimize(bl,rng)
        print(key,combos[key],rep,v,L,round(v/L,5),flush=True)
        if best is None or v<best[0]: best=(v,[b.bits.tolist() for b in bl])
    json.dump({'v':best[0],'L':L,'spec':spec,'bits':best[1]},open(f'best_{key}.json','w'))
