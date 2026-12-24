import OrdinalMST.General.Runs.Assembly

/-!
# Realizing a packet join by a geometric update

Even when the two runs were shortened independently, the splice
constructs a common coordinate system before looking for violations.
-/

noncomputable section
namespace OrdinalMST.Shortening.Active

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]
    {site : I → V} {att : V → ℝ} {xs ys : List I} {a b c d : I} {L R w H K : ℝ}

def packet (x : Active site att xs a b L R H) (i : I) (hi : i ≤ a)
    (q : V) (bottom : Bool) : Packet V :=
  ⟨x.run,x.piece i hi q bottom,fun v => ∃ j ∈ xs, site j = v⟩

/-- A concrete instance of the regrouping step for two adjacent runs.
The merged run is exhausted and sound in the new component. -/
theorem repack_two [Fintype I] [Fintype V] {T : RootedTree V}
    (x : Active site T.attachment xs a b L w H)
    (y : Active site T.attachment ys c d w R K)
    (hinj : Function.Injective site)
    (in_x : InRange xs a b) (in_y : InRange ys c d)
    (sep : b < c) (next : ∀ j, b < j → c ≤ j)
    (hw : dist (site b) (site c) = w) (edge : y.geom.left c - y.geom.left b = w)
    {C : V → Prop} (i : I) (hi : i ≤ a) (q : V) (bottom : Bool)
    (left : ¬ C (site i) ∧ x.geom.left a - x.geom.left i = L)
    (right : ∀ v ∈ xs ++ ys, T.chord (T.owner (site v)) / 2 ≤ R ∨
      ∃ j, d ≤ j ∧ ¬ C (site j) ∧ y.geom.right j - y.geom.left d = R)
    (nonempty : ∃ v, v ∈ xs ++ ys)
    (same : ∀ v ∈ xs ++ ys, q = T.top (site v))
    (marker : (y.piece b sep.le q bottom).mark ≤ 2*R) :
    ∃ z : Active site T.attachment (xs ++ ys) a d L R (max H K),
      z.Exhausted ∧ T.Sound C (z.packet i hi q bottom) ∧
        ∀ ps, Packet.Repack (x.packet i hi q false :: y.packet b sep.le q bottom :: ps)
          (z.packet i hi q bottom :: ps) := by
  obtain ⟨z,cs,done,all,tr,fl⟩ := join_exhaust x y hinj in_x in_y sep next hw edge
    ⟨i,hi,left⟩ right
  refine ⟨z,done,?_,?_⟩
  · refine ⟨?_,marker,?_,?_⟩
    · obtain ⟨v,hv⟩ := nonempty
      exact ⟨site v,v,hv,rfl⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact same v hv
    · rintro _ ⟨v,hv,rfl⟩
      exact all v hv
  · intro ps
    refine .step (cs.map Cut.δ).sum ?_ (fun rank P r => tr rank P r _ []) (fl i hi q bottom _)
    intro v
    simp [packet, or_and_right, exists_or]

end OrdinalMST.Shortening.Active
end
