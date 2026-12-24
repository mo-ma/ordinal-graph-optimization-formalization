import OrdinalMST.Priority.Force.Frame
import OrdinalMST.Priority.Force.Scale

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

namespace Frame
variable {E : Piece A (2*L)} {D : Piece B L} {R : Rel A} {S : Rel B}
  {s : Matrix A} {t : Matrix B} {k : ℕ}
  (F : Frame E D R S s t k)

/-- The ordinary levels realize the recursive plays. Only the three
special copies and the inherited spare need exceptions to the cut-off J. -/
structure Grade (low : Bool) (u o J : ℕ) (a : Fin 5 → B → ℕ) (b : B → ℕ)
    (e : Fin 5 → A → ℕ) (d : B → ℕ) : Prop where
  lt : u < o
  x : ∀ i, Play D S t low (if i = 0 then o else u) (o+1) (a i)
  y : Play D S t low u (o+1) b
  seed : ∀ i, Play E R s low u (o+1) (e i)
  small : Play D S t low u (o+1) d
  xbound : ∀ i j, a i j < J ∨ low = true ∧ i = 4 ∧ j = F.u
  ybound : ∀ j, b j < J
  zlevel : ∀ i, e i F.z = mid low J i
  qlevel : ∀ i, e i F.q = bridge low J i
  ebound : ∀ i j, j ≠ F.z → j ≠ F.q → e i j < J
  dlevel : low = true → d F.u = J
  dbound : ∀ j, d j < J ∨ low = true ∧ j = F.u

variable {F : Frame E D R S s t k} {u o J : ℕ} {a : Fin 5 → B → ℕ} {b d : B → ℕ} {e : Fin 5 → A → ℕ}
  (g : Grade F low u o J a b e d)
include g

theorem Grade.hub (i) : Hub E D F.z F.q F.u s t k (e i) d low where
  pos := F.pos
  center := F.center
  same := F.same
  diff := F.diff
  near := F.near
  sx := F.sx
  sy := F.sy
  level := by rw [(g.seed i).tip,g.small.base]; have := g.lt; omega
  win := by
    apply innerWin (u := Sum.elim (e i) d) (z := .inl F.z) (v := .inr F.u)
      (q := .inl F.q) (i := i) (J := J) (g.zlevel i) (show Sum.elim (e i) d (.inl F.q) = _ from g.qlevel i) g.dlevel
    rintro (j|j) nz nq nu
    · exact g.ebound i j (fun eq => nz (congrArg Sum.inl eq)) (fun eq => nq (congrArg Sum.inl eq))
    · exact (g.dbound j).resolve_right (fun h => nu (congrArg Sum.inr h.2))

theorem Grade.bands : Bands (levels a b e d) F.Q F.Ctr F.extra low J where
  top := g.qlevel
  center := g.zlevel
  rest := by
    rintro i (j|j|j|j) nq nz
    · rcases g.xbound i j with lt|⟨hl,eq,hj⟩
      · exact .inl lt
      · exact .inr ⟨hl,.inr ⟨eq,congrArg first hj⟩⟩
    · exact .inl (g.ybound _)
    · exact .inl (g.ebound i j (fun h => nz (congrArg last (congrArg Sum.inl h)))
        (fun h => nq (congrArg last (congrArg Sum.inl h))))
    · rcases g.dbound j with lt|⟨hl,rfl⟩
      · exact .inl lt
      · exact .inr ⟨hl,.inl (g.dlevel hl)⟩

theorem Grade.good (i) :
    Good (D.scale 2) (D.scale 2) F.W (.inl E.tip) t t F.htag (k+6)
      (a i) b (Sum.elim (e i) d) := by
  have H := g.hub i
  have p := F.pos
  have lt := g.lt
  have X := (g.x i).scale (by decide : 0 < 2)
  have Y := g.y.scale (by decide : 0 < 2)
  refine ⟨by omega,F.sy.up (by omega),F.sy.up (by omega),H.tags,X.front,Y.front,H.front,?_,?_,?_,?_⟩
  · rw [X.tip,Y.base]; split <;> omega
  · rw [Y.tip,X.base]; omega
  · change b D.tip < d D.origin
    rw [g.y.tip,g.small.base]; omega
  · change e i E.tip < b D.origin
    rw [(g.seed i).tip,g.y.base]; omega

theorem Grade.result : Play (five F.P) F.req F.tag low u o (railW (levels a b e d)) ∧
    Tags F.tag (2*(k+6)+40) := by
  have T := F.rail g.hub g.good g.bands
  have tip : a 4 D.tip = u := by simpa using (g.x 4).tip
  have ori : a 0 D.tip = o := by simpa using (g.x 0).tip
  refine ⟨⟨T.front ?_,tip,ori,?_⟩,T.tagsAll⟩
  · change a 4 D.tip < a 0 D.tip
    rw [tip,ori]; exact g.lt
  · exact F.works g.hub g.good g.bands (fun i => (g.x i).works.scale (by decide : 0 < 2))
      (g.y.works.scale (by decide : 0 < 2)) (fun i => (g.seed i).works) g.small.works

end Frame

end OrdinalMST.Priority.Arms.Force
end
