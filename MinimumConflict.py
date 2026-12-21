"""Minimum order among compressed claws with at least two remote vertices.
Checks a traceable example, not a counterexample to WOWII 199."""
from itertools import combinations
V=set("cabdqtPQRXYZ")
L=set("PQR")
D=set("XYZ")
C=set("c")
N={i:set() for i in V}
def join(A,B):
    for i in A:
        for j in B:
            if i!=j: N[i].add(j);N[j].add(i)
join(C,V-set("qt"))
join(L,L|set("qa"))
join(D,D|set("t"))
join('X','bd')
join('Y','abPQR')
join('Z','adPQR')
def component(S,i):
    T={i}
    while True:
        U=T|((set.union(*(N[j] for j in T)))&S)
        if U==T: return T
        T=U
def conn(S):return not S or component(S,min(S))==S
def indep(S):return all(not N[i]&S for i in S)
def tree(S):return sum(len(N[i]&S) for i in S)==2*(len(S)-1) and conn(S)
assert all(conn(V-set(d)) for k in range(3) for d in combinations(V,k))
assert not conn(V-L)
assert all(not indep(set(J)) for i in V for J in combinations(N[i],4))
assert all(not tree(set(J)) for J in combinations(V,6))
assert indep(set("abdqt"))
seen=set()
for x in sorted(V):
    for l in combinations(sorted(N[x]),3):
        X=set(l)
        if not indep(X):continue
        O=V-X-set.union(*(N[i] for i in X))
        if conn(O):continue
        seen.add((x,''.join(l)))
        assert len(O)==2 and indep(O)
        i,j=sorted(O)
        assert N[i].isdisjoint(N[j]) and min(len(N[i]),len(N[j]))>=3
        assert N[i]|N[j] <= N[x]
        assert all(1<=len(N[p]&X)<=2 for p in N[i]|N[j])
        assert any(N[r]&X==X-(N[p]&X) and r not in N[p]
                   for r in N[j] for p in N[i])
        print(x, ''.join(l), "remote", i+j, "masks",
              " ".join(y+"="+''.join(sorted(N[y]&X)) for y in sorted(N[i]|N[j])))
assert seen=={("c","abd"),("Y","abt"),("Z","adt")}
P="aPqQRZcbYtXd"
assert len(P)==len(V) and set(P)==V and all(j in N[i] for i,j in zip(P,P[1:]))
print("V =",''.join(sorted(V)), "edges =",sum(map(len,N.values()))//2)
for v in sorted(V):print(v,"".join(sorted(N[v])))
print("All disconnected-remote claws checked. kappa=3, K1,4-free, no induced six-tree, alpha >= 5")
print("Hamilton path"," ".join(P))
