"""Minimum order for an isolated, all-positive conflict in this setting.
Checks a traceable example, not a counterexample to WOWII 199."""
from itertools import combinations
V=set("cabdqtuvPQRXYZ")
L=set("PQR")
D=set("XYZ")
C=set("cuv")
N={i:set() for i in V}
def join(A,B):
    for i in A:
        for j in B:
            if i!=j: N[i].add(j);N[j].add(i)
join(C,V-set("qt"))
join(L,L|set("qa"))
join(D,D|set("tbd"))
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
assert not conn(V-C)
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
        assert X==set("abd") and O==set("qt")
        assert N["q"]==L and N["t"]==D
        assert L|D<=N[x]
        assert all(N[p]&X==set("a") and not N[p]&D for p in L)
        assert all(N[r]&X==set("bd") for r in D)
assert seen=={(x,"abd") for x in C}
P="aPqQRuvcXbYtZd"
assert len(P)==len(V) and set(P)==V and all(j in N[i] for i,j in zip(P,P[1:]))
print("V =",''.join(sorted(V)), "edges =",sum(map(len,N.values()))//2)
for v in sorted(V):print(v,"".join(sorted(N[v])))
print("All claws with disconnected remote set",sorted(seen))
print("kappa=3, K1,4-free, no induced six-tree, alpha >= 5")
print("Hamilton path"," ".join(P))
