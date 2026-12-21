> Historical checkpoint. For the completed connectivity-three theorem see README.md and WowKappaThree.lean.

# WOWII 199 at vertex connectivity three

**Private Lean checkpoint. The full connectivity-three case remains open.** This package proves new sufficient conditions for a spanning path and a reduction that permits changing the claw after each compression.

## Reproduce

Use Lean 4.34.1, Mathlib v4.34.1 at `d13f23b723b8a846827a245b89c10fc7d3f11612`, and Git. Unpack the archive into a fresh directory and run

```sh
lake exe cache get
sh verify.sh
python3 -B Example.py
```

The second command runs `lake build` and `lake env lean -s65536 Audit.lean`. The optional last command uses only the Python standard library to check four examples. No Lean argument relies on Python. Keep the three res*.txt inputs unchanged. Editing them can require a fresh build because the Lean elaborator reads them separately. A cold project build can take tens of minutes. The default is four threads.

This check used a fresh project build directory, the locked third-party dependencies with their cached builds, and staged project builds as proofs were added. All 185 library modules have fresh build records. The final verification ran successfully with 1391 Lake jobs including dependencies and replays. Each of the 168 axiom reports used a subset of `propext`, `Classical.choice`, `Quot.sound`. See BUILD.txt, AXIOMS.txt and EXAMPLE.txt for the recorded results. The archive excludes build caches. There are nonfatal linter warnings.

## Mathematical interface

The hypotheses on the original finite simple graph are `G.vertexConnectivity = 3` and `G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity`. The latter is equivalent here to an induced tree size bound of five. The goal is `∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian`. The result concerns a path. Upstream definitions with their revision and license are described in NOTICE.

Fix an induced claw with center c and leaves a,b,d. A remote vertex is distinct from all three leaves and adjacent to none. A gateway is adjacent to a leaf and to a remote vertex. A clean claw has at least two remote components and each component is a clique whose incident gateways see the whole component. In the reduction the graph is induced-four-leaf-star-free, and a remote vertex also misses c. Compression keeps one representative per component. Each representative has its own group of at least three gateways. The leaf mask of a gateway is its set of neighboring leaves. An exterior vertex is neither remote nor a gateway. Rest consists of exterior vertices missed by at least one gateway, and Core is Rest together with the four claw vertices.

### Verified sufficient conditions

`Wow199.MathlibBridge.conjecture199_kappaThree_joinedClaw` in WowJoining.lean takes a clean claw on the original graph, with its component separation and regularity given explicitly, and the predicate `Wow199.Isle.Covered`. Any one of the following is sufficient.

1. All gateways miss c. The proof derives a common two-leaf mask in the compressed graph.
2. All gateways have the same one-leaf mask.
3. All gateways see c and have the same leaf mask. In addition, either there are at least four remote components, or every nonadjacent pair in Rest has some gateway missing both. The quantified pair condition allows repetitions, which hold by the definition of Rest.
4. All gateways see c and there is a leaf missed by all of them. Also Core has independence number at most three. This covers mixed masks. A sufficient local test for the width condition is that every vertex of Rest other than c sees c.

The first three alternatives are called JoinedClass. The fourth uses Compatible and CoreBound or Centered. For an application to a single selected claw the graph hypotheses alone do not supply these alternatives.

### How the pieces are joined

* PortSpace, PortSpur and PortCrown prove that a path with many ports can be cut at actual consecutive port pairs. If the hub initially contains m representatives and at least 3m ports, the excess of ports over other vertices is at least 2m. For m ≥ 2 there is room to insert a two-path cover of the exterior vertices complete to all gateways, while retaining prescribed ends. A separate construction inserts a clique via two actual contacts, using connectivity to avoid a forbidden endpoint.
* NegativeDocks, DarkPath, NarrowDocks, NarrowPath and SingleLift handle the first two alternatives. In the one-leaf case a pocket touching only that leaf among the claw vertices is a clique. Its external neighbors see all gateways. The proof inserts the pocket and bounds the remainder.
* BrightDocks, BrightWidth and BrightPath analyze the uniformly positive two-leaf case. Leaving one of the common leaves outside the hub, chosen according to the available edges, gives at most two remaining components. A common missed gateway for each independent triple supplies the induced-tree and neighborhood arguments for width at most three. Dispute proves that pairwise common misses suffice for triples. When common misses fail, two independent vertices together see every gateway. Each misses at least one gateway in the same exceptional group, and both see every gateway in all other groups. Their contacts in the exceptional group may overlap.
* DeepCore proves that an independent triple of vertices each missing gateways in at least two groups has a common miss. Incomparable incidence rows across distinct groups give an induced double star. A smallest row then proves the assertion. The other exterior vertices, each complete to all groups with at most one exception, have independence number at most two when there are at least four groups. Batches, BatchFill, BatchJoin and NearHub fit their one or two paths inside actual gateway-group traversals. Prescribed exterior endpoints are first set aside. The first gateway group is kept intact for prescribed same-group endpoints. If two paths have adjacent ends, they are oriented to merge. Otherwise a missed contact of one endpoint confines the possible exceptions of both opposite ends to that group by `Docks.transfer`. This permits distinct available groups even at four groups. SelectDocks and HostLift give the graph-level applications.
* CoreJoin and MixedLift leave the entire claw outside. The common omitted leaf gives the within-group independence bound and rules out missing cross edges. The claw connects Core. In all these constructions, the proved longest-path argument in `Islands.glue` handles the last two arms with real contacts. See also `Islands.virtualContact`, `Islands.Groups.prescribed` and `Docks.layout`.

## Reduction and precise gap

`Wow199.MathlibBridge.residual_joining` strengthens the previous `residual_compressed`. For a potential counterexample there is a clean claw for which every choice of representatives yields a nontraceable induced graph satisfying Docks and Pending. It preserves the independent-five, edge and claw conditions on the original selected configuration.

`Wow199.MathlibBridge.residual_all_claws` in AllClaws.lean gives a second reduction. A counterexample has a finite induced subgraph H with no Hamiltonian path and `Stuck`. This includes Ground (connectivity after deleting at most two vertices, no induced six-vertex tree or four-leaf star), existence of a clean claw and a condition on **every clean claw of H**. All its remote components are singletons, it satisfies Pending, and it fails Covered. Indeed, whenever a clean claw still has a nonsingleton remote component, compression strictly lowers the order. A path would lift, and the selected claw stays clean. Strong induction permits selecting another claw at the next step. The theorem asserts an induced embedding. It does not require equality of the connectivity of H with three, or transfer every independent-five condition from the original witness.

It suffices to prove traceability under Stuck. For each clean claw at least one gateway sees the center. A uniform leaf mask must have size two. If all gateways with that mask see the center, only two or three groups can remain, with the explicit dispute described above. Any compatible case also requires an independent four-set in Core. Mixed center adjacency, nonuniform and exceptional groups remain possible. Neither the existence nor the impossibility of a nontraceable Stuck graph is asserted.

## Checks on examples

Example.py gives complete edge constructions and explicit paths for the original 14 vertices, a mixed-mask modification, a 16-vertex failure of an automatic common miss, and an 18-vertex failure of automatic Covered for the specified claw. In the last graph, the claw centered at C1 with leaves a,b,c fails the test. On the same graph, v with leaves x,y,z has three singleton remote components and satisfies the compatible centered case. For each graph the script checks all deletions of size at most two, a three-cut, all four-leaf stars and induced six-vertex trees, and the ancillary edge and claw conditions. These checks concern only the stated instances. They provide no counterexample to the conjecture or claim of minimality.

## Provenance

The previous reduction is documented in SEPARATED.md and SEPARATED.zh.md, with earlier stages in BASELINE.md and BASELINE.zh.md. The 13 modules in Islands come from the prior private project WOWII199-kappa3-Islands-Lean-4.34.1. The joined project compiles these from source. The prior separated archive SHA-256 is recorded in BUILD.txt. This is AI-assisted work by OpenAI Codex and Dot. Codex developed the new proofs and example checks. There is no claim of human peer review or priority. No public submission is part of this checkpoint.
