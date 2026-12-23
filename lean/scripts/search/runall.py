import numpy as np, sys, json
from prodtrace import *
combos={5:[('e',3),('h',2)],'5b':[('e',2),('h',3)],7:[('e',3),('h',4)],'7b':[('e',4),('h',3)],8:[('e',4),('h',4)],'8b':[('e',3),('h',3),('h',2)],
 9:[('e',3),('h',3),('h',3)],10:[('e',4),('h',3),('h',3)],'10b':[('e',3),('h',3),('h',4)],11:[('e',4),('h',4),('h',3)],'11b':[('e',3),('h',4),('h',4)]}
keys=sys.argv[1].split(',')
rng=np.random.default_rng(int(sys.argv[2]))
e3=np.load('e3_0.npy'); h3=np.load('h3_0.npy')
for key in keys:
    kk=int(key) if key.isdigit() else key
    best=None
    for rep in range(int(sys.argv[3])):
        bl=[]
        for (t,n) in combos[kk]:
            if rep==0 and n==3: bl.append(Block(3,t,bits=(e3 if t=='e' else h3).copy()))
            else: bl.append(Block(n,t,rng=rng))
        v,L=optimize(bl,rng)
        print(key,rep,v,L,v/L,flush=True)
        if best is None or v<best[0]: best=(v,[b.bits.tolist() for b in bl])
    json.dump({'v':best[0],'L':L,'blocks':combos[kk],'bits':best[1]},open(f'best_{key}.json','w'))
