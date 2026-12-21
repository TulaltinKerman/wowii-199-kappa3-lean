[简体中文](README.zh-CN.md)

# WOWII #199 for vertex connectivity three

This Lean 4 project proves the vertex-connectivity-three case of Written on the Wall II, Conjecture 199. It makes no claim about higher connectivities. The result includes complete graphs satisfying the hypotheses. No extra assumption about claws, degree, independent sets, neighborhoods, cut structure or selected paths appears in the final theorem.

## Entry point

Import `WowKappaThree`. The exported theorem in `Wow199.MathlibBridge` is

```lean
theorem conjecture199_kappaThree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian
```

`Wow199.MathlibBridge.conjecture199_kappaThree_five` instead takes `G.largestInducedTreeSize ≤ 5`. At connectivity three the two numerical bounds are equivalent, including natural-number subtraction. The theorem is for finite undirected simple graphs on a vertex type in Lean's `Type` with decidable equality. This is a spanning path, with free ends. `Client.lean` checks both exact uses from a separate importing file.

## Reproduce

Use Lean 4.34.1, Git and Mathlib v4.34.1 at `d13f23b723b8a846827a245b89c10fc7d3f11612`. In a fresh directory containing the extracted files run

```sh
lake exe cache get
sh verify.sh
lake env lean -s65536 Client.lean
```

The verification script prints the versions and runs `lake build` and `lake env lean -s65536 Audit.lean`. The default uses four threads. Keep res3.txt, res4.txt and res5.txt unchanged, since these earlier Lean certificate inputs are read at elaboration time and modifying them can require rebuilding. A cold project build may take tens of minutes. The ZIP omits dependencies and caches.

We compiled the 225 project modules in stages from an empty project build directory, with cached, pinned third-party dependencies. The final stage used a private copy of the earlier build after a byte check of all 211 preceding module sources. The remaining 14 modules were compiled there. The final build completed with 1,431 Lake jobs, including dependencies and replays. `Audit.lean` checked 239 named declarations, with the order and axiom lists checked programmatically. Both final declarations depend on exactly

```text
[propext, Classical.choice, Quot.sound]
```

There are no admitted goals, extra axioms, unsafe proofs or native_decide calls in the project. `BUILD.txt` records the build evidence and `AXIOMS.txt` contains the audit output. Nonfatal linter warnings are omitted. Both client applications were compiled. No solver, Python program or external certificate is trusted as a mathematical oracle.

## Proof map

1. The earlier star, edge and claw reductions lead to `residual_isles`. A claw has center c and leaves a,b,d. Remote vertices lie outside the leaves and miss all three. Compression of regular remote components retains one representative each and a path in the retained graph lifts to the larger graph. The induction in `residual_all_claws` makes the necessary conditions simultaneous for all eligible claws in one induced graph.
2. The rival, split, stripe and sweep arguments through `residual_all_conflicts` leave a nontraceable induced graph only if all such claws have a complementary pair of nonadjacent ports at different representatives. All ports see c. After relabeling, one of the pair sees just a among the leaves, the other sees b,d. All singleton ports see a. Either every doubleton is bd or all doubletons occupy a single group.
3. `ConflictTable`, `ConflictSingle`, `ConflictDouble` and `ConflictBase` prove the finite local implications directly from the forbidden subgraphs. `Frame8.single` branches on all incidences to eight actual vertices. `Frame8.pair` handles the fourteen by fourteen row choices and their possible edge. Rejections invoke explicit Lean theorems for an induced four-leaf star or six-vertex tree. The files contain the proof terms and need no generator.
4. `ConflictMark`, `ConflictLinks`, `ConflictPivot`, `ConflictDeck` classify all vertices and derive the contact rules. In particular `Board.Bcontact` applies the single-vertex theorem with a different port as anchor for each required adjacency. It does not assume that a row for one fixed port determines adjacency to all other ports.
5. `ConflictRun`, `ConflictGroups`, `ConflictLeft`, `ConflictRight`, `ConflictNarrow` construct paths with exact vertex sets. The right-hand group with the designated doubleton has separate constructions for one, two and at least three such ports. `Deck.combine` checks disjointness, coverage and the joining edge. `WowKappaThree` applies this to the terminal induced graph and discharges the alternative of the reduction.

COMPLETION.md gives the mathematical argument for step 3 onward. The examples and independent local-table checks use standard Python 3, optionally

```sh
python3 -B Example.py
python3 -B LocalConflict.py
python3 -B MinimumConflict.py
python3 -B OpposedExample.py
```

LocalConflict.py and Witnesses.tsv are explanatory cross-checks only. The twelve-vertex example demonstrates that a change of claw need not remove a complementary pair. Assertions about the examples, including their orders, are separate from the Lean theorem.

## Provenance and scope

See LICENSE, NOTICE and Wow/Upstream.lean for the source definitions and license. The two numerical definitions are from the cited Formal Conjectures revision. This project is independent of the public connectivity-two repository. The older documents CONFLICTS.md, JOINING.md, SEPARATED.md and BASELINE.md describe historical checkpoints. Their open cases have since been addressed for connectivity three. The current README and the final Lean entry point describe the current scope.

Research and implementation were AI-assisted by OpenAI Codex and Dot. Codex developed the additional constructions, case proofs, final assembly and checks on top of the earlier joint work. The results have been checked locally with Lean. There is no claim of independent human peer review, priority, upstream acceptance.
