import OrdinalMST.Priority.Force.Rail

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {P : Piece A (4*L)} {s : Matrix A} {q c : A} {k : ℕ}
  {w : Fin 5 → A → ℕ} {r : Matrix (Fin 5 × A)} {i j : Fin 5}

def around (i j : Fin 5) := i.val + 1 = j.val ∨ j.val + 1 = i.val

def prefixEdge (P : Piece A (4*L)) (s : Matrix A) (k : ℕ) (j : Fin 5)
    (x y : Fin 5 × A) :=
  x.1.val ≤ j.val ∧ y.1.val ≤ j.val ∧
  ((x.1 = y.1 ∧ stage P s k x.2 y.2) ∨
   (around x.1 y.1 ∧ x.2 = P.origin ∧ y.2 = P.origin))

theorem gap_large (L : ℕ) {i j : Fin 5} (ne : i ≠ j) (far : ¬around i j) :
    2*L ≤ gapCost L i j := by
  unfold around at far
  unfold gapCost
  rcases (show i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val by omega) with t|t
  · have := Nat.mul_le_mul_right L t
    rw [Nat.add_mul] at this
    omega
  · have := Nat.mul_le_mul_right L t
    rw [Nat.add_mul] at this
    omega

variable (G : Rail P s k q c w low)
  (h : Run (fiveDist P) (railTag P s k q) (railW w) low r)
include G h

omit h G in
theorem bridgeTag (adj : around i j) :
    railTag P s k q (i,P.origin) (j,P.origin) = k + 14 + max i.val j.val := by
  unfold around at adj
  have n : i ≠ j := by omega
  have nx : ¬(min i.val j.val = 0 ∧ max i.val j.val = 4) := by omega
  simp only [railTag,railKey,n,if_false,and_self,if_true,nx]

omit h G in
theorem bridgeLength (P : Piece A (4*L)) (adj : around i j) :
    fiveDist P (i,P.origin) (j,P.origin) = 3*L := by
  rcases adj with a|a
  · exact (bridge_costs P a).1
  · rw [five_comm]; exact (bridge_costs P a).1

theorem Rail.onlyEarlier {b : Fin 5} (adj : around i j) (ib : i ≠ b) (x : A)
    (lt : r (i,P.origin) (b,x) < r (i,P.origin) (j,P.origin)) :
    around i b ∧ x = P.origin ∧ b.val ≤ max i.val j.val := by
  have ij : i ≠ j := by unfold around at adj; omega
  have dij := bridgeLength P adj
  have near : around i b := by
    by_contra far
    have d := gap_large L ib far
    have := G.pos
    apply lt.not_ge
    apply le_of_lt
    apply h.lt (by simp [ij]) (by simp [ib])
    rw [dij]; simp only [fiveDist,ib,if_false,P.zero,P.span]
    omega
  have d := no_short_exit P ib x
  have le := dij.trans_le d
  have key : railTag P s k q (i,P.origin) (b,x) ≤ k + 14 + max i.val j.val := by
    rw [← bridgeTag (s := s) (q := q) (k := k) (P := P) adj]
    exact le_of_not_gt fun excess =>
      lt.not_ge (h.tie (by simp [ij]) (by simp [ib]) le excess).le
  by_cases eq : x = P.origin
  · subst x; rw [bridgeTag near] at key; exact ⟨near,rfl,by omega⟩
  simp [railTag,railKey,eq,ib,G.ne] at key
  omega

theorem Rail.closedPrefix {x y z : Fin 5 × A} (mem : prefixEdge P s k j x y)
    (ne : x ≠ y) (nz : x ≠ z) (lt : r x z < r x y) :
    prefixEdge P s k j x z := by
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  obtain ⟨d,t⟩ := z
  simp only [prefixEdge] at mem ⊢
  obtain ⟨ha,hb,⟨rfl,st⟩|⟨adj,rfl,rfl⟩⟩ := mem
  · have uv : u ≠ v := fun eq => ne (by rw [eq])
    by_cases ad : a = d
    · subst d
      refine ⟨ha,ha,Or.inl ⟨rfl,?_⟩⟩
      by_contra out
      have sub := G.arm h a
      apply lt.not_ge
      apply le_of_lt
      apply sub.row uv (fun e => nz (by rw [e]))
      unfold stage at *
      omega
    · exact (lt.not_ge (G.earlierInside h a uv st ad t).le).elim
  · by_cases ad : a = d
    · subst d
      refine ⟨ha,ha,Or.inl ⟨rfl,?_⟩⟩
      by_contra out
      have dd := G.prior t out
      have ab : a ≠ b := by unfold around at adj; omega
      have bound := G.tags.small P.origin t
      apply lt.not_ge
      apply le_of_lt
      apply h.row ne nz
      rw [bridgeLength P adj,bridgeTag adj]
      simp only [fiveDist,railTag,if_true]
      rcases lt_or_eq_of_le dd with q|q
      · exact .inl q
      · exact .inr ⟨q, by rw [if_pos q.symm]; omega⟩
    · obtain ⟨near,eq,size⟩ := G.onlyEarlier h adj ad t lt
      exact ⟨ha,by omega,.inr ⟨near,rfl,eq⟩⟩

omit h in
theorem Rail.flip {x y : Fin 5 × A} (mem : prefixEdge P s k j x y) :
    prefixEdge P s k j y x := by
  refine ⟨mem.2.1,mem.1,?_⟩
  rcases mem.2.2 with ⟨e,st⟩|⟨adj,a,b⟩
  · left; refine ⟨e.symm,?_⟩
    unfold stage; rw [P.comm,G.tags.sym]; exact st
  · exact .inr ⟨Or.symm adj,b,a⟩

theorem Rail.beforeCheap (adj : i.val + 1 = j.val) (nc : c ≠ P.origin)
    {y} (mem : prefixEdge P s k j (j,c) y) (ne : (j,c) ≠ y) :
    r (j,c) y < r (i,q) (j,q) := by
  obtain ⟨b,v⟩ := y
  obtain ⟨_,_,⟨e,st⟩|⟨_,eq,_⟩⟩ := mem
  · change j = b at e
    subst b
    obtain ⟨z,hz,cost,l⟩ := G.before _ j (G.arm h j) v (fun t => ne (by rw [t])) st
    apply lt_trans l
    rw [h.sym (i,q)]
    have ij : j ≠ i := by omega
    apply h.tie (by simp [hz]) (by simp [ij])
    · have hq := gap_pos L ij
      simp only [fiveDist,ij,if_true,if_false]
      omega
    · have := G.tags.small q z
      have pos := G.pos
      have n : P.d q z ≠ 3*L := by omega
      simp only [railTag,ij,if_true,if_false,n]
      omega
  · exact (nc eq).elim

theorem Rail.forced (adj : i.val + 1 = j.val) (nc : c ≠ P.origin) :
    r (i,P.origin) (j,P.origin) < r (i,q) (j,q) := by
  have ij : i ≠ j := by omega
  refine h.guard (by simp [ij]) (by simp [ij]) (prefixEdge P s k j)
    ⟨(show i.val ≤ j.val by omega),le_rfl,.inr ⟨.inl adj,rfl,rfl⟩⟩
    (fun e => G.flip e) ?_ (fun p ne nz lt _ => G.closedPrefix h p ne nz lt) ?_
  · intro mem
    exact G.ne (mem.2.2.resolve_left (fun e => ij e.1)).2.1.symm
  · intro x y mem ne xa xb ya yb lt
    refine G.wins i j adj x y mem.1 mem.2.1 ne xa xb ya yb ?_ ?_
    · rintro rfl
      exact lt.not_ge (G.beforeCheap h adj nc mem ne).le
    · rintro rfl
      rw [h.sym x] at lt
      exact lt.not_ge (G.beforeCheap h adj nc (G.flip mem) ne.symm).le

end OrdinalMST.Priority.Arms.Force
end
