"""Illustrate feasibility of the residual local conditions. Python 3, stdlib only."""
from itertools import combinations

W = set("abcde")
groups = {s: {s.upper() + str(j) for j in range(1, 4)} for s in "cde"}
C = set.union(*groups.values())
V = C | W
edges = list(combinations(sorted(C), 2))
for s, group in groups.items():
    edges.extend((x, y) for x in sorted(group) for y in ('a', 'b', s))
N = {x: set() for x in V}
for x, y in edges:
    N[x].add(y)
    N[y].add(x)
def conn(X):
    todo = [next(iter(X))]
    seen = set()
    while todo:
        v = todo.pop()
        seen.add(v)
        todo.extend((N[v] & X) - seen)
    return X == seen
def indep(X):
    return all(not (N[x] & X) for x in X)
def tree(X):
    return sum(len(N[x] & X) for x in X) == 2 * (len(X) - 1) and conn(X)

assert indep(W)
assert all(conn(V - set(D)) for n in range(3) for D in combinations(V, n))
assert not conn(V - groups['c'])
for v in V:
    assert not any(indep(set(X)) for X in combinations(N[v], 4))
assert not any(tree(set(X)) for X in combinations(V, 6))
assert all(W - N[x] - N[y] for x, y in edges)
claws = [(v, set(X)) for v in V for X in combinations(N[v], 3) if indep(set(X))]
assert all(any(len(N[z] & X) <= 1 for z in W - N[v]) for v, X in claws)
X = set("abc")
assert ('C1', X) in claws
R = V - X - set.union(*(N[x] for x in X))
assert R == set("de") and indep(R)
assert N['d'] == groups['d'] and N['e'] == groups['e']
assert all(N[p] & X == set("ab") and "C1" in N[p] for p in N['d'] | N['e'])
path = "c C1 C2 C3 a D1 d D2 D3 b E1 E2 E3 e".split()
assert len(path) == len(set(path)) == len(V) and set(path) == V
assert all(y in N[x] for x, y in zip(path, path[1:]))
print("14 vertices,", len(edges), "edges,", len(claws), "induced claws")
print("kappa = 3, no induced K1,4 or six-vertex tree.")
print("EdgeMisses, ClawMisses and two singleton remote components verified.")
print("Hamiltonian path:", *path)

# Additional checks use only Python's standard library. This is a regression
# test, independent of the Lean theorems and never used as a proof premise.
def verify_host(path):
    assert indep(W)
    assert all(conn(V - set(D)) for n in range(3) for D in combinations(V,n))
    assert not conn(V-groups["c"])
    assert not any(indep(set(A)) for v in V for A in combinations(N[v],4))
    assert not any(tree(set(A)) for A in combinations(V,6))
    assert all(W-N[v]-N[w] for v in V for w in N[v])
    assert all(any(len(N[z] & set(A)) <= 1 for z in W-N[v])
               for v in V for A in combinations(N[v],3) if indep(set(A)))
    assert len(path)==len(set(path))==len(V) and set(path)==V
    assert all(w in N[v] for v,w in zip(path,path[1:]))

def inspect():
    remote = V-X-set.union(*(N[v] for v in X))
    assert remote==set("de") and indep(remote)
    gates = set.union(*(N[v] for v in remote))
    rest = {v for v in V-remote-gates if gates-N[v]}
    core = rest | X | {"C1"}
    assert all("C1" in N[p] and "c" not in N[p] for p in gates)
    assert all(v=="C1" or v in N["C1"] for v in rest)
    assert not any(indep(set(T)) for T in combinations(core,4))
    return gates, rest

P, rest = inspect()
assert rest=={"c"}
print("Uniform pair, shared miss verified.")
N["D1"].remove("b")
N["b"].remove("D1")
verify_host(path)
P, rest = inspect()
assert rest=={"b","c"} and {frozenset(N[p]&X) for p in P}=={frozenset("a"),frozenset("ab")}
print("14 vertices with b-D1 removed, mixed compatible masks, centered core.")
N["D1"].add("b")
N["b"].add("D1")

# Full edge specification for the 16-vertex case is the base graph above
# together with the following incident edges at x and y. There is no xy edge.
V |= {"x","y"}
N["x"] = groups["c"] | groups["e"] | {"D1","a"}
N["y"] = groups["c"] | groups["e"] | {"D2","D3","b"}
for v in "xy":
    for w in N[v]:
        N[w].add(v)
path2 = "c C1 C2 C3 a x D1 d D2 D3 y b E1 e E2 E3".split()
verify_host(path2)
P, rest = inspect()
assert rest==set("cxy") and indep(rest)
assert all(N[p]&X==set("ab") for p in P)
assert not P-N["x"]-N["y"]
assert (P-N["x"])=={"D2","D3"} and (P-N["y"])=={"D1"}
print("16 vertices,",sum(map(len,N.values()))//2,"edges, Dispute realized, no shared miss for x,y.")
print("Centered core and Hamiltonian path:",*path2)

# 18 vertices. This time both x and y see a and b. Add v and z as specified.
for t in 'xy':
    for w in "ab":
        N[t].add(w)
        N[w].add(t)
V |= {"v","z"}
N["v"]=C|set("abxy")
N["z"]=set("abv")
for t in "vz":
    for w in N[t]:
        N[w].add(t)
path3 = "c C1 C2 C3 a z v x D1 d D2 D3 y b E1 e E2 E3".split()
verify_host(path3)
assert V-X-set.union(*(N[i] for i in X))==set("de")
assert N["d"]|N["e"]==P
assert all(N[i]&X==set("ab") and "C1" in N[i] for i in P)
assert {i for i in V-P-set("de") if P-N[i]}==set("cxyz")
assert indep(set("cxyz")) and "C1" not in N["z"]
assert (P-N["x"])=={"D2","D3"} and (P-N["y"])=={"D1"}
print("18 vertices,",sum(map(len,N.values()))//2,"edges, this claw fails Covered.")
print("Independent quartet c,x,y,z in the core and Hamiltonian path:",*path3)

# On exactly this graph change the claw, without changing any vertex or edge.
pivot = set("xyz")
assert indep(pivot) and pivot <= N["v"]
quiet = V-pivot-set.union(*(N[i] for i in pivot))
assert quiet==set("cde") and indep(quiet)
ports = set.union(*(N[i] for i in quiet))
assert ports==C
assert all("v" in N[i] and "z" not in N[i] for i in ports)
rest = {i for i in V-ports-quiet if ports-N[i]}
assert rest==pivot and rest <= N["v"]
print("Same 18 vertices with claw v-xyz, three singleton remotes, compatible and centered.")
