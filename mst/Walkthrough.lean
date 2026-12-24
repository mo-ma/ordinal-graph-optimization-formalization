import OrdinalMST

/-!
# Reading the ordinal MST theorem, one proof at a time

Open the lean directory as a project and open this file in the Lean editor.
Put the cursor after each tactic in a block beginning with "by". The Infoview
shows what is known above the ⊢ symbol and what remains to prove below it.
"No goals" means that example is complete. Ctrl+click a name to read its source.

Each example is checked, just like a theorem, but is left unnamed. The
commands starting with # ask Lean for information. You can also run
    lake env lean Walkthrough.lean
from the directory containing this file.
-/

open OrdinalMST
namespace Walkthrough

/-! ## 1. Read the conclusion first

A proposition has type Prop. A term of type P is a proof of P.
To prove P ∧ Q, supply proofs of P and Q in that order. Here is the
whole logical pattern of the last line of the MST theorem.
-/

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq

-- The same proof written as one expression.
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

-- Find the ∧ in the conclusion. What are P and Q in this instance?
#check Scan.general_approximation

/-! ## 2. Read the input

Type* lets V be any type of sites. Braces tell Lean to infer V from
uses such as σ. Square brackets ask Lean to find the specified structure
in the current context. The variables below are arbitrary.
-/

variable {V : Type*}

section ScanBasics
variable [PseudoMetricSpace V] (σ : Scan V)

-- The two orientations of an edge have the same rank.
example (a b : V) : σ.rank a b = σ.rank b a := by
  exact σ.legal.symm a b

-- Function application uses spaces. Read "dist a b" as d(a,b).
-- The three hypotheses are the inputs to the strict comparison rule.
example (a b c : V) (hab : a ≠ b) (hac : a ≠ c)
    (h : dist a b < dist a c) : σ.rank a b < σ.rank a c := by
  exact σ.legal.earlier hab hac h

-- In Merges.lean, inspect Scan.full, Scan.noLoops and Scan.ordered.
-- Strictly increasing ranks and symmetry prevent a repeated pair.
#check Scan.full
#check Scan.ordered

/-! ## 3. Test the acceptance rule on four sites

Take AB = CD = BD = 1 and AC = AD = BC = 2. All triangle inequalities
hold. A legal order is AB, CD, AC, BD, AD, BC. The only inversion of
lengths is AC before BD. These two edges have no common endpoint.

After accepting AB, CD and AC, the path B to A to C to D already
exists. Here is a checked argument for rejecting BD. It only needs
the three earlier ranks, so it applies to many more examples.
-/

#print Before
#print Accepted

example (a b c d : V)
    (hab : σ.rank a b < σ.rank b d)
    (hac : σ.rank a c < σ.rank b d)
    (hcd : σ.rank c d < σ.rank b d) :
    ¬ Accepted σ.rank b d := by
  -- We prove a negation by assuming acceptance and deriving False.
  intro accepted
  -- Use symmetry because the path starts by following AB backwards.
  have hba : σ.rank b a < σ.rank b d := by
    rw [σ.legal.symm b a]
    exact hab
  -- Start at B. Each use of tail appends one earlier edge.
  have start : Before σ.rank (σ.rank b d) b b := Before.refl _ _ _
  have toA := start.tail hba
  have toC := toA.tail hac
  have toD := toC.tail hcd
  -- accepted asserts that no such path exists. Apply it to our path.
  exact accepted toD

-- Before uses every earlier pair. ForestConnected uses accepted ones.
-- The project proves these tests equivalent at every rank.
#check before_iff_forestConnected
#check Scan.mem_output

-- The sum uses the lengths of the listed pairs. simp unfolds the
-- definition and simplifies the list. norm_num checks the arithmetic.
example (a b c d : V) (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 2) (hbd : dist b d = 1) :
    edgeCost [(a,b), (c,d), (a,c)] = 4 ∧
    edgeCost [(a,b), (c,d), (b,d)] = 3 := by
  norm_num [edgeCost, hab, hcd, hac, hbd]

end ScanBasics

/-! ## 4. Expand the whole proof of the main theorem

IsMST es means "es is a spanning tree AND it has minimum cost".
The first projection .1 takes the tree proof. The second projection
.2 would take the minimality proof. Watch which one we actually use.
-/

#print IsMST
#check IsSpanningTree.connected
#check Scan.spanning
#check Scan.comparison

section MainResult
variable [Fintype V] [PseudoMetricSpace V] [Nonempty V]
variable (σ : Scan V) {es : List (V × V)}

example (mst : IsMST es) :
    IsSpanningTree σ.output ∧
    edgeCost σ.output ≤
      563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  constructor
  · exact σ.spanning
  · have tree : IsSpanningTree es := mst.1
    have conn : ∀ i j, EdgesReach es i j := tree.connected
    exact σ.comparison conn

-- Here is the proof as written in GeneralMetric.lean.
example (mst : IsMST es) :
    IsSpanningTree σ.output ∧
    edgeCost σ.output ≤
      563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V :=
  ⟨σ.spanning, σ.comparison mst.1.connected⟩

-- Try predicting the type of (σ.general_approximation mst).2.
-- This example extracts just the cost statement, then writes it
-- using the paper's decimal notation. These are exact real numbers.
example (mst : IsMST es) :
    edgeCost σ.output ≤ 5.63255 * edgeCost es - 2.30649 * diameter V := by
  have bound := (σ.general_approximation mst).2
  norm_num at bound ⊢
  linarith only [bound]

end MainResult

/-! ## 5. Check that the tree uses only the rankings

Look at the arguments of Profile.output. There is no metric there.
The profile p records comparisons. Compatibility says that every
reported comparison holds as a weak inequality in the chosen metric.
-/

#check Profile.output
#print Profile.Compatible
#check Profile.Compatible.legal
#check Profile.guarantee

section OrdinalInput
variable [Fintype V] [Nonempty V] (p : Profile V)

example :
    ∃ out : List (V × V), ∀ m : PseudoMetricSpace V,
      letI := m
      p.Compatible → IsSpanningTree out ∧
        ∀ es : List (V × V), IsMST es →
          edgeCost out ≤
            563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  -- Supply the witness for ∃. The ?_ is the remaining goal.
  refine ⟨p.output, ?_⟩
  -- Only now does the metric enter the proof.
  intro m
  letI := m
  -- This makes m the distance structure for the rest of the proof.
  intro compatible
  exact p.guarantee compatible

end OrdinalInput

/-! ## 6. Look inside the comparison inequality

The hard geometric step is RootedTree.refined. M is the rooted
comparison tree's cost, B the sum of chain chord lengths and A the
sum of first-step lengths. The next proof derives the bound for
any connected graph from that theorem. It is an alternative route
through the final few steps of Main.lean and General.lean.
-/

#check RootedTree.refined
#check RootedTree.diameter_le_B
#check RootedTree.A_nonneg

section Comparison
variable [Fintype V] [PseudoMetricSpace V] [Nonempty V] (σ : Scan V)

example {es : List (V × V)} (conn : ∀ i j, EdgesReach es i j) :
    edgeCost σ.output ≤
      563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  -- obtain unpacks an existence proof into witnesses and facts.
  obtain ⟨r, t, hd⟩ := diameter_attained (V := V)
  -- Select a tree S rooted at r and costing at most the given graph.
  obtain ⟨S, hr, hcost⟩ := orient_connected r conn
  -- Apply the geometric theorem and record two simpler inequalities.
  have bound := S.refined σ t
  have chord := S.diameter_le_B t
  have first := S.A_nonneg
  -- Replace S.root by r, then dist r t by the diameter.
  rw [hr, hd] at bound chord
  -- Inspect the four hypotheses below. B ≥ Δ and A ≥ 0 let us
  -- combine 0.21199 with 2.09450. The coefficient of M is positive.
  linarith only [bound, chord, first, hcost]

end Comparison

-- Follow these three names to inspect where the geometric work lives.
-- The first consumes two inputs. The next two supply them.
#check RootedTree.refined_of_realized
#check Window.oneArm
#check RootedTree.realized

-- These commands show the transitive axiom dependencies of the results.
#print axioms OrdinalMST.Scan.general_approximation
#print axioms OrdinalMST.Profile.simultaneous

end Walkthrough
