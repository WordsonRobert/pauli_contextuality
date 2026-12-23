import sys
sys.path.insert(0,'/mnt/project-files/pauli/repo/certificates')
import importlib.util
spec=importlib.util.spec_from_file_location('certify','/mnt/project-files/pauli/repo/certificates/certify.py')
c=importlib.util.module_from_spec(spec); spec.loader.exec_module(c)
kind,n,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]
pts,L,S=c.geometry(kind,n)
with open(out,'w') as f:
    f.write(f"{len(pts)} {len(L)}\n")
    for (a,b,cc),s in zip(L,S): f.write(f"{a} {b} {cc} {s}\n")
print(kind,n,len(pts),len(L))
