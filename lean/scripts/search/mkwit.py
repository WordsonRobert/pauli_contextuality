import sys, numpy as np
fname, wit, name, setname, cnt_expected = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], None
lines=np.loadtxt(fname,skiprows=1,dtype=np.int64)
x=np.array([int(l) for l in open(wit)],dtype=np.int64)
v=int((x[lines[:,0]]^x[lines[:,1]]^x[lines[:,2]]^lines[:,3]).sum())
print("violated",v, file=sys.stderr)
print("def %s : List Bool := [%s]" % (name, ", ".join("true" if b else "false" for b in x)))
