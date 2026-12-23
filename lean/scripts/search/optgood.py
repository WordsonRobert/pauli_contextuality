import numpy as np, sys, json
from prodtrace import *
t3=[0]+[int(l) for l in open('/tmp/sa/tb_w5.txt')]
t4=[0]+[int(l) for l in open('w7bits.txt')]
specs={'6':'e3 h3','7':'e4 h3','8':'e4 h4','9':'e3 h3 h3','10':'e4 h3 h3','11':'e4 h4 h3'}
rng=np.random.default_rng(5)
for key in sys.argv[1].split(','):
    bl=[Block(int(t[1]),t[0],bits=list({3:t3,4:t4}[int(t[1])])) for t in specs[key].split()]
    v0,L=viol(bl); v,L=optimize(bl,rng)
    print(key,specs[key],v0,'->',v,L,flush=True)
    json.dump({'v':v,'spec':specs[key],'bits':[b.bits.tolist() for b in bl]},open(f'opt_{key}.json','w'))
