# Completing the complementary case

**Verification.** The reduction is formalized through AllConflicts.lean. The remaining proof, including all local implications and all joins, is checked by Lean in the modules from ConflictTable through WowKappaThree. The independent Python reproduction is optional. No Python result is used as an assumption.

## Claim and starting point

For a finite graph with vertex connectivity three and largest induced tree at most five, the desired conclusion is a spanning path. By `residual_all_conflicts`, failure implies there is a nontraceable finite induced graph H with `AllConflicts`. We work entirely in H. The `Stuck` part supplies at least one clean claw and guarantees `Docks` there. The `Obstruction` part permits a cyclic relabeling giving the profile below. In particular the same graph H is three-vertex-connected in the deletion sense, contains no induced four-leaf star and has no induced tree on six vertices.

The claw has center c and leaves a,b,d. Call the vertices outside those leaves with no neighbor among them remote. They are independent, all miss c, and each has at least three neighbors. Its neighbors are its ports. Each port belongs to exactly one group, the neighborhood of a remote vertex. Indeed `Docks.distinct` gives uniqueness, and all neighbors are ports by isolation and `Ground.offGate`. The claw vertices are neither remote nor ports. Every port sees c and either one or two leaves, by positivity, the definition of entry and the four-leaf-star prohibition.

We have different remote vertices q,t and nonadjacent ports p of q and r of t. Port p sees exactly a among the leaves. Port r sees exactly b,d. Every singleton mask is a. Either every doubleton mask is bd, or **all** doubleton ports are in the group of t. These facts are exactly `Profile` and `ConflictAt`, with the following clarification. In the concentrated alternative the group in the profile contains every doubleton, hence contains the r of the conflict. The p in the conflict needs no identification with the p in the profile. There are eight distinct base vertices. On them the exact edge list is

    ca cb cd cp cr pq pa rt rb rd

The missing cross-edges pt and rq also follow from unique group membership. No conditions are imposed on the number or size of other groups.

## Local certificate

For a vertex outside the eight, record its neighbors among the eight in order **a b d c p q r t**. We only need rows meeting at least one of a,b,d. All other vertices outside the eight are remote and will be covered by their groups. No row meets both q and t. This leaves 7 × 2 × 2 × 3 × 2 = 168 possibilities. The following list, indexed from zero, is exhaustive after testing the two forbidden subgraphs.

    0 a       1 bd      2 acp      3 bcr      4 dcr
    5 acpq    6 bdcr    7 bdct     8 abdpr    9 bdcrt
    10 abdcpr 11 abcprt 12 adcprt 13 bdcpqr

For two distinct extra vertices there are 14 × 14 × 2 = 392 choices, including whether they are adjacent. The row/column order is the list above.

    + forced edge, - forced nonedge, ? both allowed, X cannot coexist
     0 a       +-?----------X
     1 bd      -+-++-?----XX-
     2 acp     ?-+--+--+-+++-
     3 bcr     -+-+?-?+++++-+
     4 dcr     -+-?+-?++++-++
     5 acpq    --+--+--+-++++
     6 bdcr    -?-??-?++++XX+
     7 bdct    ---++-+++?++++
     8 abdpr   --++++++++?+++
     9 bdcrt   ---++-+?+?++++
    10 abdcpr  --++++++?+?+++
    11 abcprt  -X++-+X++++?+X
    12 adcprt  -X+-++X+++++?X
    13 bdcpqr  X--++++++++XX?

To verify the finite part, form the indicated graph by adding x or x,y to the ten listed edges. For each five-set test if its internal degrees sorted are 1,1,1,1,4. For each six-set, repeatedly remove a degree-one vertex while possible. Reaching one vertex means the six-set is a tree, by induction removing or adding a pendant vertex. Reject in either event. This is the entire test. `LocalConflict.py` independently tests for four independent neighbors and for connectivity with five edges as a cross-check. `Witnesses.tsv` gives one forbidden subset per exclusion, all 154 single exclusions and 190 pair exclusions. An S is followed by the center and four leaves, a T by the six vertices of the tree. The script checks both tests and reproduces the file. An allowed row makes no global existence claim.

## Partition and contacts

Write S for all a-ports. Write M for the bd-ports of q, D for all other bd-ports, and F for all ab- and ad-ports. Throughout, a word like bd refers to the exact leaf mask. We use the following consequences of the table.

* S contains p and otherwise has rows 2 or 5. M has row 13. D contains r and otherwise has rows 6,7,9. F has rows 11,12, all at t. The groups of q and t respectively have port sets contained in S ∪ M and D ∪ F, since a port at either one sees the corresponding base vertex. If F is nonempty, all doubletons are at t, M is empty, and all other groups have only S-ports.
* If M is nonempty, no singleton can belong to any group other than q. For suppose s is a singleton in a different group u. Take m in M. By the cross-group law `Duo.law`, s and m cannot be adjacent since their masks are incomparable. Use the same eight-vertex template again with (s,u,m,q) replacing (p,q,r,t). The old p would be a singleton in the group of the new t. No such row exists. Also row 0 cannot occur with row 13.
* Thus when M is empty every group is either a group of S-ports, or a group of D-ports possibly also containing F at t. When M is nonempty q is the only group with S-ports, and every other group consists of D-ports. Denote by left representatives the remotes having an S-port, and by right representatives all others. In particular t is on the right and q on the left. Every right group contains a D-port. The D-ports of different groups are completely joined by `Duo.law` since they are positive and have identical leaf masks. In one group their independence number is at most two. An independent triple and a would be four independent neighbors of c.
* Partition the remaining vertices, those neither remote nor ports, as follows. A and B include actual leaves.

    A0 = row 0                  B0 = row 1
    A  = a and row 2            B  = b,d and rows 3,4,6
    U  = c and rows 8,10

  Only nonports are included here. In particular a row 2 or 6 may instead be a port of a third group. This is an exhaustive disjoint partition by the row list.
* A0 is a clique touching a at every vertex. B0 is a clique touching b at every vertex. A ∪ S is a clique by rows 2,5 and the base incidences. Every vertex of U ∪ F sees every vertex of A ∪ S and also p. No member of U ∪ F sees q. Therefore its independence number is at most two by the star at p with q as fourth leaf. Here and below clique assertions refer to distinct vertices.
* Every vertex of B ∪ M sees every D-port. For B this deserves care. For each D-port r' with representative t', the pair p,r' is nonadjacent by `Duo.law`, and q differs from t'. Reapply the single-row test at (p,q,r',t'). A nonport of B still sees c, misses a, and hits b or d. It misses q and t'. The only possible rows are 3,4,6, all seeing r'. The leaves b,d see r' by definition. For M use row 13 against 6,7,9 and its adjacency to r. No vertex of B ∪ M sees t, so this union has independence number at most two by the star at r with fourth leaf t.
* When F is nonempty, rows 1 and 6 are impossible by the X entries. Thus B0 is empty and B is the disjoint union of two nonempty cliques B_b and B_d, given by b with row 3 and d with row 4. Every ab-port sees all of B_b and every ad-port sees all of B_d. All B-vertices see c.

## Path tools

We use paths in the ambient graph with exact vertex sets. Extra edges cause no problem.

1. A nonempty collection of disjoint groups with at least three ports each, independence number at most two within each port group, and all cross-group port edges, admits a spanning path between ports when the representatives are included. Their total set H and port set P satisfy |H| + 2 ≤ 2|P|. This is `Islands.Groups.openVisit`. For a single group one may also use `Islands.oneIsland` with two or more ports, since the representative joins the two pieces of an at-most-two-path cover.
2. Given a port-ended path on H, P ⊆ H as above, and a disjoint set L nonempty, of independence number at most two and complete to P, one can extend to L ∪ H starting at a prescribed vertex of L and keeping the final port. This is `Islands.openPrefix`. Indeed split L into at most two paths, one beginning at the prescribed vertex, using `Islands.twoPaths` if necessary. The inequality guarantees an adjacent port pair on the H path. Insert the other path into that edge and prepend the first at a port. This works also for H=P a clique of size at least two with any prescribed last vertex.

## Construction

First reserve at most one port f from F. Reserve one exactly if the D-part of the group of t has size one. In that case F is nonempty by the three-port bound. Put L = U ∪ (F minus any reserved f), so c belongs to L.

**Left path ending at c.** If M is empty, apply tool 1 to the left groups. Then apply tool 2 with L, starting at c. Reverse this path, so it starts at an S-port and ends at c. Prepend the clique A beginning at a, and before a place a path through A0 if nonempty. These joins use the complete A–S adjacency and the edges to a. If M is nonempty, A0 is empty and q is the only left representative. Use tool 2 with H=P=A ∪ S, a clique containing both a and p. Choose p as final vertex and start L at c. Reverse and prepend q via qp. This path has the same end c, and M remains on the right.

**Right path.** If each right group has at least three D-ports, apply tool 1 to these groups using only D as ports. Apply tool 2 with B ∪ M, prescribing b. Prepend the clique B0 via b when nonempty. This path ends at a D-port, adjacent to c. Its reversal follows the left path.

Otherwise t has one or two D-ports. All other groups have only S-ports since F is nonempty. M and B0 are empty. For two ports u,v use

    c — B_b — u — t — v — B_d.

For one port r the reserved f has mask ai where i is b or d. Let j be the other leaf. Use

    c — B_i — f — t — r — B_j.

Each clique is traversed in any order. Its indicated outside neighbors see every vertex of the clique. The c in either display is the existing left endpoint of the join, used exactly once. The reserved port and the representative t occur exactly once. Nothing else is omitted or repeated.

This constructs a spanning path in H, contradicting its nontraceability. Together with the verified reduction this proves the connectivity-three case. The formal entry point is `Wow199.MathlibBridge.conjecture199_kappaThree`. The Lean case proofs establish all the necessary restrictions in the table. Only the optional Python code tests local feasibility for the entries that were allowed.

## Why changing claws alone need not work

`MinimumConflict.py` checks a twelve-vertex graph. Its only claws with disconnected remote set have centers c,Y,Z and leaves abd,abt,adt respectively. Each still has a complementary cross-group pair, yet a P q Q R Z c b Y t X d is a spanning path. This order is minimal for the compressed setting, since the claw and two distinct remotes with their disjoint groups already require 4 + 2 + 2×3 vertices. `OpposedExample.py` gives the complementary-only profile on fourteen vertices. It claims no minimality. Both scripts test connectivity after every deletion of at most two vertices, exhibit a three-cut, inspect the forbidden subgraphs and check the paths. Neither example is a counterexample to the conjecture.
