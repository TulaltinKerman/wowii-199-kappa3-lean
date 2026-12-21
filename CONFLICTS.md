> Historical checkpoint. For the completed connectivity-three theorem see README.md and WowKappaThree.lean.

# WOWII 199 at connectivity three

Private checkpoint. The Lean result is a reduction to two complementary nonadjacent ports. The argument for the last case is a **paper proof for review** in COMPLETION.md, with executable local certificates. The unconditional final Lean theorem has not been proved in this package.

## Reproduce

Use Lean 4.34.1, Mathlib v4.34.1 at `d13f23b723b8a846827a245b89c10fc7d3f11612`, Git, and optionally Python 3 with its standard library. In a fresh extraction run

```sh
lake exe cache get
sh verify.sh
python3 -B Example.py
python3 -B LocalConflict.py
python3 -B MinimumConflict.py
python3 -B OpposedExample.py
```

The verification script runs `lake build` and `lake env lean -s65536 Audit.lean`. Keep the three res*.txt inputs unchanged, as changing them can require a fresh build. Four threads are the default. The cold project build can take tens of minutes. The Python checks are separate. No Lean declaration uses their output.

We used an empty project build directory, cached pinned third-party dependencies and staged builds. The 185 baseline modules and all 26 new modules have fresh build records. The final verification reported 1,417 Lake jobs including dependencies and replays. The 215 audit entries were checked against the expected names in order. Each uses a subset of `propext`, `Classical.choice`, `Quot.sound`. BUILD.txt and AXIOMS.txt contain build and audit evidence. EXAMPLE.txt and CONFLICT.txt record the checks on the examples and local tables. Linter warnings are nonfatal. No build caches are included.

## Verified results

All three top-level theorems are in `Wow199.MathlibBridge`. They use the original Mathlib graph, vertex connectivity three, and `G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity`. A clean claw means the hypotheses f,u,v,diff,reg shown by the first two theorem statements. The remote set consists of non-leaves missing the three leaves. At least two components must occur. Each is a clique complete to every incident port. These are supplied hypotheses for the sufficient conditions. The reduction itself requires no chosen claw or extra hypotheses.

* `conjecture199_kappaThree_gateways` in WowGateways.lean proves the spanning-path conclusion when a clean claw has a uniform port leaf mask, some port misses the center, or some leaf is missed by every port.
* `conjecture199_kappaThree_noConflict` in AllConflicts.lean proves it when some clean claw lacks nonadjacent ports of different components whose masks are a singleton and its complementary pair.
* `residual_all_conflicts` in AllConflicts.lean returns the requested spanning path or an induced nontraceable graph with `AllConflicts`. In the latter graph there exists at least one eligible compressed claw. Every such claw simultaneously satisfies `Obstruction`. After a cyclic relabeling all ports see the center, all singleton masks are a, and a port with mask bd in another group misses a specified singleton port. Either all doubletons have mask bd or all doubletons belong to one group with multiple masks. The second alternative can also have singleton ports in that group. The reduction to a smaller graph uses only the lifting direction for paths.

## New proof modules

* RivalBarrier, RivalClaw, BlankClique, RivalFringe and RivalPath give a direct construction for the uniform positive case, including two or three groups with a conflicting independent pair. No change of claw or extra independence bound is needed. Vertices anticomplete to the ports separate from the partially adjacent remainder. A clique can be inserted and the remaining vertices attached using the verified outside-path argument.
* SplitColors through SplitAssembly and ColorsLift handle every negative port. If both colors occur, at most one group is mixed. Other positive ports in that group may have a singleton leaf mask. They are assigned to the part complete to the pure positive ports. The proof uses exact-set paths and reserves the two main leaves and the center explicitly.
* StripeEnd, StripeWidth, StripePath, PaleClaw and WowGateways cover a commonly missed leaf. A clique at that leaf can be inserted. Two further leaves dominate the rest, which has independence number at most three.
* SoloChoice, ClawProfiles, SweepStart, SweepContact, SweepWidth, SweepPath, ForceConflict and AllConflicts handle classification and the final cross-joined alternative. The universal quantifier across compressed claws comes from applying the new results to the same nontraceable induced graph supplied by `residual_all_claws`.

COMPLETION.md gives the remaining construction and the scope of the finite checks. MinimumConflict.py demonstrates that changing claws need not eliminate this remaining condition, in a graph of minimum order for the compressed setup. No claim is made that a global graph satisfying the local conditions is nontraceable.

## Provenance

JOINING.md, SEPARATED.md and BASELINE.md document earlier stages and their original limits. See LICENSE, NOTICE and Wow/Upstream.lean for the definition sources. This private archive extends the previous private checkpoint with SHA-256 recorded in BUILD.txt. Codex developed the new Lean proofs, the proposed final argument and the example and certificate checks, building on work by Dot and Codex. This is AI-assisted research with no claim of priority or independent human review. No publication or change to the connectivity-two repository was made.
