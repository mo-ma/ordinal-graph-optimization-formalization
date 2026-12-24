import OrdinalMST

/-!
# Ordinal Kruskal · Statements and definitions

In the Lean Infoview, select a #check line for the statement, or a #print
line for the definition or structure fields. Each query reads the current
declaration in the project. The sections can be read independently.
-/

open OrdinalMST

/-! ## 1. Which guarantees does the draft need?

The first applies to every legal order in a given metric.
The second names the actual tree computed mathematically from the profile.
The third puts the choice of one tree before the quantifier over metrics.
-/

#check Scan.general_approximation
#check Profile.guarantee
#check Profile.simultaneous

/-! ## 2. Which edge orders qualify?

Scan lists each unordered pair once. Its rank has to respect strict
incident comparisons. Disjoint pairs can also be ordered indirectly by
chains of such comparisons. Equal lengths need not have equal ranks.
-/

#print Scan
#print LegalOrder
#print DistinctRanks

/-! ## 3. What is included in the output?

Read "Before rank p x y" as "x and y are connected below rank p".
ReflTransGen allows a path of zero or more steps.
-/

#print Scan.output
#print Accepted
#print Before

-- Cross-check against Kruskal's usual test using only earlier accepted edges.
#print ForestConnected
#check Scan.mem_output

/-! ## 4. What does the bound measure?

EdgesReach uses both directions. A spanning tree is connected with
no duplicates and every edge a bridge. IsMST compares against all such
lists. The diameter is the maximum over the full set of site pairs.
-/

#print EdgesReach
#print IsSpanningTree
#print IsMST
#print edgeCost
#print diameter

-- Further checks on the scope of the statements.
#check Scan.output_length
#check Scan.exists_mst
#check Scan.comparison

/-! ## 5. How do the rankings determine one tree?

Profile requires comparability of distinct neighbors. Every reported
comparison is a weak distance inequality in a compatible metric.
Profile.output takes a profile and a finite site type. Its type has
no metric argument. Follow the definitions below from output to input.
-/

#print Profile
#print Profile.Compatible
#check Profile.output
#print Profile.output
#print Profile.order
#check enumerate_pairs
#print Profile.rank
-- The private tie function in Rank.lean uses the smaller index of the
-- two orientations in a fixed enumeration of V × V.
#print Profile.predecessors
#print Profile.Reaches
#print Profile.Arc
#check Profile.Compatible.legal

/-! ## 6. Trust check for these specific statements -/

#print axioms OrdinalMST.Scan.general_approximation
#print axioms OrdinalMST.Profile.guarantee
#print axioms OrdinalMST.Profile.simultaneous

/-! ## 7. The strictly convex plane and its Euclidean specialization

The site map preserves distances. No assumptions about the shape of
either tree, general position or how ties are resolved are needed.
The last statement chooses a single output before the metric.
-/

#check Scan.strict_plane
#check Scan.euclidean_plane
#check Profile.strict_plane
#check Profile.euclidean_plane

/-! ## 8. Planar networks

The graph has a crossing-free straight-line drawing with arbitrary
positive network lengths. Shortest specifies that no edge beats its
endpoint distance and that a walk realizes every pairwise distance.
Read the Route constructors to check that edges work in both directions.

The all-vertices statement has no tie condition. In the subset statement,
StrictRows applies only to the sites. Profile.planar_network chooses its
tree before the metric, network, and placement of sites are supplied.
-/

#print Plane.Planar
#print Plane.Straight
#print Plane.mix
#print Plane.Shortest
#print Plane.Route
#print Plane.StrictRows
#check Scan.planar_all
#check Scan.planar_sites
#check Scan.planar_network
#check Profile.planar_network

#print axioms OrdinalMST.Scan.strict_plane
#print axioms OrdinalMST.Scan.euclidean_plane
#print axioms OrdinalMST.Scan.planar_network
#print axioms OrdinalMST.Profile.planar_network

/-! ## 9. Fixed priorities and the binary lower bound

Smaller numbers have higher priority. The priority p is fixed before
the metric is chosen. Ready checks one endpoint, and Follows checks
both. Strict compares all unordered pairs, including disjoint ones.
Hard includes existence of both a scan and an MST. Its last clause
is universal over every scan following p and every optimal tree.
-/

#print Priority.Fixed
#print Priority.Ready
#print Priority.Follows
#print Priority.Strict
#print Priority.Hard
#check Priority.exists_scan
#check Priority.binary_bound
#check Priority.approaching_two
#print axioms Priority.approaching_two

/-! ## 10. Five arms and the 118/55 lower bound

Read lower_bound together with Fixed, Follows and Hard in Section 9.
The only numerical hypothesis is ε > 0. The priority can depend on
the number of labels and is chosen before the metric.

Forcing is the finite assertion about the two canonical priorities.
The theorem forcing proves it at all depths. The final theorem applies
lower_of_forcing to this proof.
-/

#check Priority.canonical_labels
#print Priority.Canonical
#check Priority.precedes_of_guard
#print Priority.Arms.Design
#print Priority.Arms.design
#check Priority.Arms.gap
#print Priority.score
#print Priority.OpenAt
#print Priority.Local
#print Priority.Arms.Arrangement
#check Priority.Local.before
#check Priority.accepted_of_cut
#check Priority.Arms.Arrangement.extend
#check Priority.Arms.FirstSeed.arrangement
#print Priority.Arms.Forcing
#check Priority.Arms.lower_of_forcing
#check Priority.Arms.Force.devices
#check Priority.Arms.Force.toArrangement
#check Priority.Arms.forcing
#check Priority.Arms.lower_bound
#print axioms Priority.Arms.forcing
#print axioms Priority.Arms.lower_bound
