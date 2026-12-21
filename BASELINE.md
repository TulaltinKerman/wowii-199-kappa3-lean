> Historical checkpoint. For the completed connectivity-three theorem see README.md and WowKappaThree.lean.

# WOWII 199 at vertex connectivity three

**Verified scope.** This private checkpoint proves the entire case with an induced four-leaf star, including arbitrarily many remote components. It also handles every graph with a dominating edge and every graph of independence number at most four under the two numerical hypotheses below. It also proves the claw-free case and a sufficient condition on a single claw. Graphs containing a claw but no four-leaf star remain open in general.

Use `WowResidual.lean` for the combined reduction and `WowStar.lean`, `WowEdge.lean` and `WowClaw.lean` as entry points. With `G : SimpleGraph V`, `[Fintype V]` and `[DecidableEq V]`, the two numerical hypotheses are

```lean
(hk : G.vertexConnectivity = 3)
(hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
```

`Wow199.MathlibBridge.conjecture199_kappaThree_star` adds exactly
`∃ c l, Wow199.ZeroBridge.IsStar G.Adj c l 4`. This means four distinct independent neighbors of one vertex. The conclusion is `∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`. No assumption about the vertices beyond the star, path covers, certificate validity or finite enumeration is supplied. The two numerical definitions come from Formal Conjectures revision `3bc39c3ca064f803f3c959ece04039846e6b3b33`. See `NOTICE`, `LICENSE` and `Wow/Upstream.lean`.

## Verify in a fresh directory

Use Lean **4.34.1** and Mathlib **v4.34.1** at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep the manifest. With elan and Git available, run from the unpacked root

```sh
lake exe cache get
sh verify.sh
```

The first command obtains the Mathlib cache. The second runs `lake build` with `-s65536` in the Lake configuration, then `lake env lean -s65536 Audit.lean`. The script defaults to four Lean threads. Allow tens of minutes for the first build. For a smaller machine use `LEAN_NUM_THREADS=2 sh verify.sh`. For a targeted first replay use `lake build Resolve3`. The certificate text is read by the elaborator, so after changing any input use a fresh project build directory. Lake may reuse an earlier result if only a text file changes.

See `BUILD.txt` and `AXIOMS.txt` for the verification record. The files contain no project build cache. The certificate checker constructs ordinary kernel proofs and uses no native decision oracle. Search software is unnecessary for verification.

## Proof map

1. **Closing the finite gap.** `Wow199.Resolution.frameOfCandidate` turns any candidate lacking an ordering into a Boolean frame. `NormalizePackets`, `Rolled` and `MapBits` relabel two distinct leaf contacts as 0 and 1, orient the other pieces and sort them by the first five bits. Reversal and permutation are transported both for orders and selected representatives. `ChooseRows` uses positions, so equal endpoint masks and repeated pieces are safe. `GrowFree` verifies the six-vertex tree test by peeling vertices with exactly one later neighbor. `PathPull` decodes each successful walk, including the direction of each piece. `FramePull` proves the exhaustive split into sizes 3, 4 and 5.

2. **Compressed certificates.** `CubeKernel` proves the resolution step on forbidden partial assignments. Bit 2i fixes variable i to false and 2i+1 fixes it to true. `CubeTests` proves each initial test valid on the whole subcube, using its lower and upper bounds. These tests cover incompatible masks, ordering and contact restrictions, a forced induced tree or an explicit ordering. `CubeReplay` reads the untrusted data and produces checked proof terms ending in the forbidden empty assignment. The files `res3.txt`, `res4.txt`, `res5.txt` contain 11,571, 54,522 and 30,614 records. C++ and SAT tools helped discover the data. They have no role in accepting the proofs. The coverage argument works over arbitrary Boolean functions, independent of any external count of families. In `WowSingle`, the resulting theorems are `Wow199.Packets.noFiniteGap`, `Wow199.Packets.candidateHasOrder` and `Wow199.MathlibBridge.singleRemote_from_graph`.

3. **Several remote components.** A remote vertex is outside the star and adjacent to none of its vertices. When two gateways of a single remote clique jointly see at least three leaves, reserve that clique. `PortedCover` threads each other clique between distinct gateways. `VisibleCover` and `VisiblePicks` minimize a cover whose tips stay outside the remote set. Independence and rotation then apply to these tips. `MultiWide` and `WowMulti` use the same finite theorem. Otherwise each group has one common pair of leaves. `GroupTours` and the generalized common-pair construction cover arbitrarily many groups sharing a pair.

4. **Two complementary pairs.** `OppositePairs` leaves only two complementary pairs if the groups differ. `Zones`, `ClassifyZone` and `ZoneGroups` classify the vertices and provide two sides with one- or two-path covers. Their tips see every vertex of a nonempty middle set containing the center. That set has independence number at most three. `TwoSides` interleaves its one, two or three paths with respectively two, three or four side paths. `WowStar` combines this with the previous cases and the earlier dominating-stars theorem.

5. **Beyond four-leaf stars.** `Wow199.MathlibBridge.boundary_edges` proves that a counterexample has no induced four-leaf star and has five distinct independent vertices W. Every edge misses some member of W at both ends. Indeed each endpoint sees at most three members, so covering all five would leave at most one shared neighbor and at least four private neighbors, giving a forbidden induced double star. This yields `Wow199.MathlibBridge.conjecture199_kappaThree_dominatingEdge`. The edge argument applies to each independent five.

6. **Claw condition.** `Wow199.MathlibBridge.boundary_claws` adds a simultaneous requirement on the same W for every induced claw with center c and leaves a, b, d. Some vertex of W misses c and sees at most one leaf. Thus `Wow199.MathlibBridge.conjecture199_kappaThree_claw` proves traceability whenever one claw has every vertex adjacent to its center or at least two leaves. The condition covers the center itself through its three leaves.

   In `ClawFive` partition W into P seeing c and D missing it. For each leaf let p and x be its numbers of neighbors in P and D. The four-star and double-star exclusions give p+x ≤ 3 and x+|P| ≤ 3+p. The proof handles empty parts explicitly. If every member of D sees at least two leaves, summing forces |P|=2, |D|=3, x=2 and p=1 at every leaf. No member of P is a leaf, since each leaf sees two members of D. Every member of P sees a leaf or completes a four-leaf star. One therefore sees just one leaf, say a. Take a member of D missing d and one missing a. They see respectively a,b and b,d. The six vertices in alternating order form an induced path. Even possible vertex coincidences are excluded by the checked adjacency pattern in `Wow199.Claw.chordless`.

7. **Claw-free graphs.** `Wow199.AvoidClaw.Rules.boundaryUnique` states that a connected set H outside a longest path touches at most one vertex on it under the two forbidden induced subgraph conditions. It requires no connectivity condition on the host. Three-connectivity then forces every longest path to span in `Wow199.AvoidClaw.allLongest`, yielding `Wow199.MathlibBridge.conjecture199_kappaThree_clawFree`.

   Here is the argument in the code. Suppose a longest path has two contacts x and y in that order, with neighbors in H. Contacts cannot be consecutive. A contact cannot be at the end, or one step before it, since its predecessor sees its successor by claw-freeness. The latter assertion also follows by moving the successor before the contact. Two contacts cannot be two steps apart. Their successors are independent by a detour through H and reversal of the intervening block, so at the second contact the two path neighbors and a neighbor in H would form a claw.

   Write the path as A, x, M, y, C with M starting u,r and C starting v,t. Choose the arrangement minimizing |M|+2|C|. If x sees r, swap x,u using the predecessor edge. Swapping y,v works if y sees t. Both would lower the measure. For each contact independently, either keep its successor in place or insert that successor before the contact. Use a detour from x through H to y and reverse the block up to y. Any of the four edges between {u,r} and {v,t} would complete a longer path. This is `Rules.jumps`. Neither successor nor second successor touches H. Claw-freeness at x and y now excludes any extra cross edges to the opposite two vertices.

   If x sees y the ordered list r,u,x,y,v,t is an induced six-vertex path. Otherwise a shortest x-to-y path internal to H extended by r,u and v gives an induced path on at least six vertices. `Rules.blocked` formalizes this last step by reachability induction. If no such six-vertex path exists, every member of H is adjacent to x or adjacent inside H to a neighbor of x. Both possibilities give the required forbidden path at an H-neighbor of y.

**Precise remaining target.** `Wow199.MathlibBridge.residual` derives a Hamilton path or all of the following from the two numerical hypotheses. There is no four-leaf star. There is an induced claw. A single independent five obeys all edge and claw restrictions simultaneously. These are necessary conditions on a counterexample. The project does not establish that they are contradictory.

This extends the private finite-reduction checkpoint. OpenAI Codex contributed mathematical arguments, Lean source, proof search and validation, building on the Dot's prior modules and checks. No claim of priority or independent human review is made.
