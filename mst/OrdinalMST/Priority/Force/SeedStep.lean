import OrdinalMST.Priority.Force.SeedData

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

variable {h : ℕ} {e : Cost} {D : Design e}

def freeLine (free : A → Prop) : Line A A A → Prop
  | .inl x | .inr (.inl x) | .inr (.inr x) => free x

theorem SeedData.good (U : SeedData D) {u o : ℕ} (lt : u < o)
    {a b c : U.Lab → ℕ}
    (x : Play U.X U.R U.s low o (o+1) a)
    (y : Play U.X U.R U.s low u (o+1) b)
    (z : Play U.X U.R U.s low u (o+1) c) :
    Good U.X U.X U.X U.X.tip U.s U.s U.s U.k a b c := by
  refine ⟨D.pos,U.tags,U.tags,U.tags,x.front,y.front,z.front,?_,?_,?_,?_⟩
  · rw [x.tip,y.base]; omega
  · rw [y.tip,x.base]; omega
  · rw [y.tip,z.base]; omega
  · rw [z.tip,y.base]; omega

theorem SeedData.tripleFlex (U : SeedData D) :
    Flexible (line U.X U.X U.X) (lineReq U.X U.X U.X.tip U.R U.R U.R)
      (lineTag U.X U.X U.X U.X.tip U.s U.s U.s U.k) (fun _ => freeLine U.free) := by
  intro low u o lt
  obtain ⟨a,ha⟩ := U.flex low o (o+1) (by omega)
  obtain ⟨b,hb⟩ := U.flex low u (o+1) (by omega)
  refine ⟨lineW a b b,?_⟩
  intro w hw
  let f : U.Lab → ℕ := fun x => w (first x)
  let g : U.Lab → ℕ := fun x => w (second x)
  let j : U.Lab → ℕ := fun x => w (last x)
  have x := ha f (fun i hi => hw (first i) hi)
  have y := hb g (fun i hi => hw (second i) hi)
  have z := hb j (fun i hi => hw (last i) hi)
  have G := U.good lt x y z
  have eq : w = lineW f g j := by funext i; rcases i with _|_|_ <;> rfl
  rw [eq]
  exact ⟨G.front (by rw [z.tip,x.tip];exact lt), z.tip, x.tip,G.works x.works y.works z.works⟩

def tripleData {D : Design (seed h)} (U : SeedData D) : SeedData (triple D) where
  Lab := Line U.Lab U.Lab U.Lab
  finite := by letI := U.finite; exact inferInstance
  X := line U.X U.X U.X
  R := lineReq U.X U.X U.X.tip U.R U.R U.R
  cov := lineCover U.cov U.cov U.cov U.cov.tip
  free := freeLine U.free
  spare := by
    rintro (x|x|x) <;> obtain ⟨i,rfl,hi⟩ := U.spare x
    · exact ⟨first i,rfl,hi⟩
    · exact ⟨second i,rfl,hi⟩
    · exact ⟨last i,rfl,hi⟩
  s := lineTag U.X U.X U.X U.X.tip U.s U.s U.s U.k
  k := U.k + 14
  tags := by
    obtain ⟨a,ha⟩ := U.flex true 1 2 (by decide)
    obtain ⟨b,hb⟩ := U.flex true 0 2 (by decide)
    exact (U.good (by decide : 0 < 1) (ha a (fun _ _ => rfl))
      (hb b (fun _ _ => rfl)) (hb b (fun _ _ => rfl))).tags
  flex := U.tripleFlex

def seeds : (h : ℕ) → SeedData (seedDesign h)
  | 0 => pairData
  | h+1 => tripleData (seeds h)


end OrdinalMST.Priority.Arms.Force
end
