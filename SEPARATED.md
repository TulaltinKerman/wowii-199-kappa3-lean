> Historical checkpoint. For the completed connectivity-three theorem see README.md and WowKappaThree.lean.

# WOWII 199 at vertex connectivity three — separated claws

**Partial formal result, private checkpoint.** The full conjecture at connectivity three remains open here. The main new theorem is `Wow199.MathlibBridge.residual_compressed` in `WowIsles.lean`. All assertions below about forced structure are necessary conditions under the absence of a Hamiltonian **path**. No assumption about Hamiltonian cycles is made.

## Verification

Use Lean 4.34.1 and Mathlib v4.34.1 at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Unpack into a fresh directory with elan and Git available. Keep the manifest and all three certificate files.

```sh
lake exe cache get
sh verify.sh
python3 -B Example.py
```

The first command obtains third-party dependencies. The second runs `lake build` followed by `lake env lean -s65536 Audit.lean`. The optional Python command checks the illustrative example only. The Lean proofs do not use it. The shell script defaults to four Lean threads. A cold project build can take tens of minutes. After editing certificate text, build from a clean project directory. The text is elaborator input and changes to it alone may escape Lake's cache invalidation.

The project was built in stages, starting with an empty project build directory and cached pinned dependencies. The final entry point and all checks ran successfully. `BUILD.txt` records the modules, certificate hashes and job counts. `AXIOMS.txt` contains the output from the audit with the complete statements of the main theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Linter warnings are nonfatal.

## Exact scope

Use a finite `SimpleGraph V` with `[Fintype V]` and `[DecidableEq V]`. The hypotheses are

```lean
(hk : G.vertexConnectivity = 3)
(hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
```

A solution means `∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`. The numerical definitions in `Wow/Upstream.lean` come from Formal Conjectures commit `3bc39c3ca064f803f3c959ece04039846e6b3b33`. See `NOTICE` and `LICENSE`.

* `Wow199.MathlibBridge.conjecture199_kappaThree_noExtendedClaw` proves the result if there is no induced claw together with two isolated vertices on the same six vertices.
* `Wow199.MathlibBridge.conjecture199_kappaThree_clawRemote` proves it whenever **every** claw has at most one remote component. For a claw with center c and leaves a,b,d, the remote set R is the complement of the three closed leaf neighborhoods. In the four-leaf-star-free branch it also misses c in the sense that no remote vertex sees c. The hypothesis uses `Preconnected`, permitting an empty remote set.
* `Wow199.MathlibBridge.residual_isles` produces a specially chosen claw in any counterexample. `residual_compressed` additionally establishes a reduction to singletons, together with a classification of the port neighborhoods. For this claw there are at least two components of R. **All** of them are cliques and every port of a component sees every vertex in it. A port is a vertex meeting the leaves and the component. Each component has at least three distinct ports. No port meets two components. The chosen leaves together with remote vertices in two different components form an independent five W. Every edge misses a member of W at both ends. For every claw in the graph some member of W misses its center and sees at most one of its leaves.
* `Selection` keeps all vertices outside R and exactly one vertex from each component of R. Such selections exist. For **every** selection K, the surviving remote vertices are independent, deleting any list of at most two vertices from K leaves a connected induced graph, and the absence of a Hamiltonian path descends to K. We assert the deletion property, not equality of the compressed graph's numerical connectivity to three. The extension and connectivity theorems even allow keeping multiple vertices of any component.

## Proof guide for the six new files

1. **FivePath.** Say a pair is supported when it is contained in an independent five. Suppose no vertex sees three members of any independent five. Let x see h,u,v where h is nonadjacent to u,v and the two pairs containing h are supported. Distinct u,v must be adjacent. Otherwise v sees at least two of the three remaining witnesses for h,u, since two misses would complete h,u,v to an independent five. The symmetric conclusion holds for u. A missing cross edge between the two pairs of witnesses gives an induced tree with edges xh,xu,xv,ui,vj. Consequently a witness i seeing u also sees two members j of the five containing h,u. This contradicts the assumption on that five. This is `Five.Setup.supportedJoin`.
   
   If a longest path misses a component, it has at least three contacts with that component. The start and the successors of three contacts, together with any one vertex of the component, form an independent five. Reverse the path to handle predecessors. The supported-pair lemma then joins the predecessor and successor of a contact. `Plane.skip` proves only the reordered prefix. `Plane.shiftSupport` proves support for the second successor by testing actual detours. `swapBest` requires the extra edge before using a full swap. For two ordered contacts, moving either right decreases the intervening length plus twice the suffix length. When neither move is possible, the four forbidden cross edges in `jumps`, the support constraints and the six-tree test in `blocked` rule out the position. This yields `Five.allLongest`. The prior four-leaf-star theorem turns a supported triple into an induced claw plus two isolated vertices whenever the graph still lacks a solution.
2. **ClawIsles.** If those isolated vertices are in a single remote component Q, then Q is not complete. A port meeting Q must see c and exactly two leaves, say a,b. Some port p sees a vertex q in Q with a nonneighbor r there. Otherwise two nonadjacent vertices would both be adjacent to q, and if both miss p they complete the six-tree along q,p,c,d. The remaining cases switch to one of those two vertices. With center p and leaves a,b,q the vertices r and d are in distinct remote components. Leaving Q from r through the new remote set would require an old port of Q missing both a and b. The module also proves `Duo.law` for ports of different components, the clique condition on the remote neighbors of a port, and uniqueness of a component admitting a partial port.
3. **CleanClaw.** A partial port yields a tail p–q–r with p missing r. Relabel so that p sees a,b,c but misses d. Switch to center p and leaves a,b,q. Another old component survives, separated from d. A new remote vertex adjacent to an old remote must itself be old remote. Otherwise it is a d-only port, which would either see q throughout Q or violate the cross-component rule. A new tail v–x–y outside the old remote set must have v adjacent to a,b,p and missing q by comparison with a surviving foreign port. The four-leaf-star bound at v prevents vr, so r,q,p,v,x,y induce a forbidden path. Thus every new tail lies in the old exceptional component, and its whole new component omits q. `Pivot.smaller` and `Ground.descent` erase q from a finite list covering every possible exceptional component. This proves simultaneous regularity, retaining at least two remote components.
4. **ClawTrim.** Two nonadjacent ports of one component with disjoint leaf sets force each foreign port to meet both leaf sets. In `Duo.crossing`, if w misses all leaves seen by p, the cross rule makes the masks complementary. For a second port v of p's component and foreign island t of w, the forbidden paths are t–w–j–v–q–p or t–w–v–q–p–i according as w misses or sees v, with i seen by p and j by v. This gives a bypass when both the center and a sole representative are deleted. If the center survives and the entire retained part of a component is deleted, at most one leaf is lost and each surviving port can still reach the center. `Trim.linked` transfers reachability along an original path using surviving ports. `Ground.select` chooses representatives. `Ground.extend` inserts each omitted twin immediately after a selected vertex, checking the edge to the next vertex when present. Only this direction is needed.
5. **ClawMasks.** A port has a nonempty proper leaf mask. `rankTwo` distinguishes a pair from a singleton. For different components unequal masks force both ports to see the center and have different mask sizes. If a port misses c, every foreign mask equals its mask. If equally sized unequal masks occur, they occur in one component and all exterior ports have the other size. A second such conflict forces exactly two components. `System.classify` proves the following alternatives, which may overlap.
   * All masks are identical.
   * Outside one component every port sees the center and all those exterior masks are identical.
   * Every port sees the center, and within each size all masks agree.
   * There are exactly two components, all ports see the center, and the two groups have opposite sizes of leaf masks.
6. **WowIsles.** The Mathlib bridge transfers the separation, connectivity, and spanning-path statements. In the compressed graph the original claw is retained. Port sets and their masks are unchanged since all contacts were complete to their components. The absence of an induced six-vertex tree or four-leaf star is hereditary.

## Remaining lemma and example

It would suffice to prove traceability for the resulting induced graphs with a fixed claw, at least two independent remote vertices, the port rules above, connectivity after any two deletions and the two induced prohibitions. Vertices seeing leaves but no remote vertex still need to be included. The reduction supplies no assumption that the core is complete, and there is no theorem here closing that final path construction.

The local constraints coexist. In `Example.py` take an independent set a,b,c,d,e and a nine-vertex clique in three triples C,D,E. Each clique vertex sees a,b and the lowercase vertex for its triple. The claw at C1 has leaves a,b,c and remote vertices d,e. The script checks all deletions of at most two vertices, a three-cut, all six-subsets and all claws, plus the independent-five conditions and the path

```
c C1 C2 C3 a D1 d D2 D3 b E1 E2 E3 e
```

This graph satisfies the original numerical hypotheses and has a Hamiltonian path. It witnesses the need for further reasoning beyond a contradiction from local feasibility.

The earlier checkpoint is documented in `BASELINE.md` and `BASELINE.zh.md`. The work is AI-assisted mathematical research with OpenAI Codex and Dot. The new Lean proofs, example and notes were developed by Codex. No independent human audit or priority claim is made. No public submission is part of this package.
