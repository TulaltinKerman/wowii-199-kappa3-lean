"""Two independent checks for the local relations used in COMPLETION.md.
No third-party dependencies. No global graph order cutoff. These checks are
separate from Audit.lean and do not create any Lean assumptions."""
from itertools import combinations
from pathlib import Path
import sys

base = "abdcpqrt"
edges = {''.join(sorted(e)) for e in ("ca","cb","cd","cp","cr","pq","pa","rt","rb","rd")}
pairs = "a bd acp bcr dcr acpq bdcr bdct abdpr bdcrt abdcpr abcprt adcprt bdcpqr".split()
def graph(U="",V="",link=0,n=1):
    W = base + "xy"[:n]
    E = edges | {''.join(sorted(k+i)) for k,L in zip("xy",(U,V)) for i in L}
    if link: E.add("xy")
    return {k:{v for v in W if ''.join(sorted(k+v)) in E} for k in W}

def find_bad(N):
    for x in N:
        for L in combinations(sorted(N[x]),4):
            if all(v not in N[w] for v,w in combinations(L,2)):
                return "S"+x+''.join(L)
    for K in combinations(N,6):
        S=set(K)
        if sum(len(N[x]&S) for x in K)!=10:continue
        T={K[0]}
        for _ in range(5):T |= set.union(*(N[x] for x in T))&S
        if T==S:return "T"+''.join(K)
    return "."

def independent_check(N):
    # Star test centred at each vertex, represented by a five-subset.
    # Six-tree test by recursive leaf removal, without using an edge count.
    def tree(K):
        if len(K)==1:return True
        for i in K:
            if sum(j in N[i] for j in K)==1:
                return tree([j for j in K if j!=i])
        return False
    for K in combinations(N,5):
        if sorted(sum(j in N[i] for j in K) for i in K)==[1,1,1,1,4]:
            return True
    return any(tree(K) for K in combinations(N,6))

records=[]
def check(U,V="",link=0,n=1):
    N=graph(U,V,link,n)
    cert=find_bad(N)
    assert (cert!=".")==independent_check(N)
    if cert!=".":records.append((U,V or "_",link if n==2 else "_",cert))
    return cert=="."

# An extra vertex hitting a leaf cannot hit both remote vertices:
# a gateway has a unique remote neighbour in the compressed graph.
# The other remote vertices are treated by groups, outside this table.
assert find_bad(graph(n=0))=="."
allowed=[]
for i in range(256):
    row=''.join(v for j,v in enumerate(base) if (i>>j)&1)
    if not set("abd")&set(row):continue
    if "q" in row and "t" in row: continue
    if check(row):allowed.append(row)
assert set(allowed)==set(pairs)
print("base order",base,"  rows tried",7*2*2*3*2,"  admissible",len(allowed))
print("star or tree witnesses for excluded single rows",len(records))
one=len(records)
print("rows",*enumerate(pairs))
table={}
for i,U in enumerate(pairs):
    for j,V in enumerate(pairs):
        c0=check(U,V,0,2)
        c1=check(U,V,1,2)
        table[i,j] = ("X","+", "-", "?")[c1+2*c0]
print("pair cases",2*len(allowed)**2,"excluded",len(records)-one)
print("+ required, - forbidden, ? either, X cannot coexist")
for i,U in enumerate(pairs):
    print(f"{i:2} {U:7}", ''.join(table[i,j] for j in range(14)))
def must(X,Y,rel="+"):
    for i in X:
        for j in Y:
            assert table[i,j]==table[j,i]==rel,(i,j,rel)
must([0],[0]);must([1],[1]);must([0],[13],"X")
must([2,5],[2,5]);must([2,5],[8,10,11,12])
must([3],[3]);must([4],[4])
must([3],[11]);must([4],[12])
must([1,6],[11,12],"X")
must([13],[11,12],"X")
must([3,4,6,13],[7,9]);must([13],[6])
must([8,10],[7,9,6,13])
print("All table entries used in the construction checked.")
if "--emit" in sys.argv:
    with Path("Witnesses.tsv").open("w") as out:
        print("x","y","xy","certificate",sep="\t",file=out)
        for item in records:print(*item,sep="\t",file=out)
if Path("Witnesses.tsv").exists():
    assert Path("Witnesses.tsv").read_text().splitlines()[1:]==['\t'.join(map(str,row)) for row in records]
    print("Witnesses.tsv matches all exclusions.")
