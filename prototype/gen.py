import sys, itertools
def out(path, nv, cls):
    with open(path,"w") as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls: f.write(" ".join(map(str,c))+" 0\n")
def schur(n,k):
    v=lambda i,c:(i-1)*k+c
    cls=[[v(i,c) for c in range(1,k+1)] for i in range(1,n+1)]
    for a in range(1,n+1):
        for b in range(a,n+1-a+1):
            if a+b<=n:
                for c in range(1,k+1): cls.append([-v(a,c),-v(b,c),-v(a+b,c)])
    cls.append([v(1,1)])  # symmetry: 1 gets colour 1
    return n*k,cls
def vdw(n,k):
    cls=[]
    for a in range(1,n+1):
        for d in range(1,n):
            ap=[a+j*d for j in range(k)]
            if ap[-1]<=n: cls.append(ap); cls.append([-x for x in ap])
    cls.append([1])
    return n,cls
def ramsey(n,k):
    e={}
    for i,j in itertools.combinations(range(n),2): e[(i,j)]=len(e)+1
    cls=[]
    for s in itertools.combinations(range(n),k):
        es=[e[p] for p in itertools.combinations(s,2)]
        cls.append(es); cls.append([-x for x in es])
    return len(e),cls
d=sys.argv[1]
for n,k in [(44,4),(45,4),(13,3),(14,3)]: out(f"{d}/schur-{k}-{n}.cnf",*schur(n,k))
for n in (34,35): out(f"{d}/vdw-2-4-{n}.cnf",*vdw(n,4))
for n in (17,18): out(f"{d}/ramsey-4-4-{n}.cnf",*ramsey(n,4))
