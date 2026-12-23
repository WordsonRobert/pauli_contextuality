import numpy as np, itertools
from prodtrace import *
# rebuild the 3+3 product found earlier from prod_qm11_k3 assignment (block bits are not saved) -> re-optimise directly
rng=np.random.default_rng(1)
for rep in range(3):
    bl=[Block(3,'e',rng=rng),Block(3,'h',rng=rng)]
    v,L=optimize(bl,rng); print(rep,v,L,flush=True)
    np.save(f'e3_{rep}.npy',bl[0].bits); np.save(f'h3_{rep}.npy',bl[1].bits)
