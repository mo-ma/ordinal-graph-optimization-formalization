import OrdinalMST.Priority.Force.Blocks

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ} {r : Matrix (Line A B C)}

theorem beats {i j u v : ℕ} (low : Bool)
    (a : i < u) (b : i < v) (_c : j < u) (d : j < v) :
    price low i j < price low u v := by
  cases low <;> simp [price] <;> omega

variable (G : Good X Y Z v s t p k a b c)
  (h : Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low r
    (early X Y Z v s t p k))
include G h

theorem Good.doneX {x : A} {y : Line A B C} (out : y ∉ Set.range first)
    (ne : X.tip ≠ x) : r (first X.tip) (first x) < r (first X.origin) y := by
  have done := G.sealX h X.origin X.tip y G.fx.ne.symm out
  rw [h.sym (first X.origin) (first X.tip)] at done
  by_cases eq : x = X.origin
  · rwa [eq]
  apply lt_trans _ done
  apply h.row (firstInj.ne ne) (firstInj.ne G.fx.ne)
  have le : X.d X.tip x ≤ X.rad X.tip := (X.bound _ _).trans_eq G.fx.far.symm
  exact (lt_or_eq_of_le le).imp_right (fun e => ⟨e,G.fx.last _ eq e.symm⟩)

theorem Good.doneY {x : B} {y : Line A B C} (out : y ∉ Set.range second)
    (ne : Y.tip ≠ x) : r (second Y.tip) (second x) < r (second Y.origin) y := by
  have done := G.sealY h Y.origin Y.tip y G.fy.ne.symm out
  rw [h.sym (second Y.origin) (second Y.tip)] at done
  by_cases eq : x = Y.origin
  · rwa [eq]
  apply lt_trans _ done
  apply h.row (secondInj.ne ne) (secondInj.ne G.fy.ne)
  have le : Y.d Y.tip x ≤ Y.rad Y.tip := (Y.bound _ _).trans_eq G.fy.far.symm
  exact (lt_or_eq_of_le le).imp_right (fun e => ⟨e,G.fy.last _ eq e.symm⟩)

theorem Good.doneZ {x : C} {y : Line A B C} (out : y ∉ Set.range last)
    (ne : v ≠ x) : r (last v) (last x) < r (last Z.origin) y := by
  have done := G.sealZ h Z.origin v y G.fz.ne.symm out
  rw [h.sym (last Z.origin) (last v)] at done
  by_cases eq : x = Z.origin
  · rwa [eq]
  apply lt_trans _ done
  apply h.row (lastInj.ne ne) (lastInj.ne G.fz.ne)
  have le : Z.d v x ≤ Z.rad v := (Z.bound _ _).trans_eq G.fz.far.symm
  exact (lt_or_eq_of_le le).imp_right (fun e => ⟨e,G.fz.last _ eq e.symm⟩)

omit h in
theorem Good.xyEarly (x : A) (y : B) : early X Y Z v s t p k (first x) (second y) := by
  have le : L + max (X.rad x) (Y.rad y) ≤ 2*L := by
    rw [two_mul]
    exact Nat.add_le_add_left (max_le (X.radius x) (Y.radius y)) _
  have hk := G.pos
  refine (lt_or_eq_of_le le).imp_right (fun e => ⟨e,?_⟩)
  simp only [first,second,lineTag,leftTag,linkTag]
  split_ifs <;> omega

omit h in
theorem Good.yzEarly : early X Y Z v s t p k (second Y.tip) (last v) := by
  right
  simp [second,last,lineDist,lineTag,rightTag,G.fy.far,G.fz.far,two_mul]

theorem Good.firstLink :
    r (Arms.first X.tip) (second Y.tip) < r (Arms.first X.origin) (second Y.origin) := by
  apply h.first (a := Arms.first X.origin) (b := second Y.origin) (G.xyEarly _ _) (by simp [Arms.first,second]) (by simp [Arms.first,second])
    (firstInj.ne G.fx.ne) (by simp [Arms.first,second]) (beats low G.fx.cheap G.xy G.yx G.fy.cheap)
  · rintro (x|y|z) ne lt
    · exact G.doneX h (by simp [Set.mem_range,Arms.first,second]) (fun eq => ne (congrArg Arms.first eq))
    · by_cases eq : y = Y.tip
      · subst y; exact (lt_irrefl _ lt).elim
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [Arms.first,second]) ne
      · simp only [Arms.first,second,lineDist,G.fx.far,G.fy.far]; omega
      · simp [Arms.first,second,lineTag,leftTag,linkTag,eq,G.fx.ne]; split <;> decide
    · exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.lt (by simp [Arms.first,second]) ne
      simp only [Arms.first,second,lineDist,G.fx.far,G.fy.far]
      have := G.pos
      omega
  · rintro (x|y|z) ne lt
    · by_cases eq : x = X.tip
      · subst x; exact (lt_irrefl _ lt).elim
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [Arms.first,second]) ne
      · simp only [Arms.first,second,lineDist,G.fy.far,G.fx.far]
        omega
      · simp [Arms.first,second,lineTag,leftTag,linkTag,eq,G.fy.ne]; split <;> decide
    · rw [h.sym (Arms.first X.origin)]
      exact G.doneY h (by simp [Set.mem_range,Arms.first,second]) (fun eq => ne (congrArg second eq))
    · exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [Arms.first,second]) ne
      · simp only [Arms.first,second,lineDist,G.fy.far,G.fx.far]
        omega
      · simp [Arms.first,second,lineTag,leftTag,rightTag,linkTag]
        split_ifs <;> omega

theorem Good.chain : r (Arms.first X.origin) (second Y.origin) < r (second Y.origin) (last Z.origin) := by
  rw [h.sym (Arms.first X.origin)]
  apply h.tie (by simp [Arms.first,second]) (by simp [second,last])
  · simp [Arms.first,second,last,lineDist,Piece.rad,X.zero,Y.zero,Z.zero]
  · simp [Arms.first,second,last,lineTag,leftTag,rightTag,linkTag,G.fx.ne.symm,G.fy.ne.symm]

theorem Good.secondLink :
    r (second Y.tip) (last v) < r (second Y.origin) (last Z.origin) := by
  apply h.first (a := second Y.origin) (b := last Z.origin) G.yzEarly (by simp [second,last]) (by simp [second,last])
    (secondInj.ne G.fy.ne) (by simp [second,last]) (beats low G.fy.cheap G.yz G.zy G.fz.cheap)
  · rintro (x|y|z) ne lt
    · by_cases eq : x = X.tip
      · subst x
        exact (h.sym _ _).trans_lt ((G.firstLink h).trans (G.chain h))
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [second,last]) ne
      · simp only [second,last,lineDist,G.fy.far,G.fz.far]
        omega
      · simp [second,last,lineTag,leftTag,rightTag,linkTag,eq,G.fy.ne]; split <;> decide
    · exact G.doneY h (by simp [Set.mem_range,second,last]) (fun eq => ne (congrArg second eq))
    · by_cases eq : z = v
      · subst z; exact (lt_irrefl _ lt).elim
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [second,last]) ne
      · simp only [second,last,lineDist,G.fy.far,G.fz.far]
        omega
      · simp [second,last,lineTag,rightTag,eq]; omega
  · rintro (x|y|z) ne lt
    · exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.lt (by simp [second,last]) ne
      simp only [second,last,lineDist,G.fy.far,G.fz.far]
      have := G.pos
      omega
    · by_cases eq : y = Y.tip
      · subst y; exact (lt_irrefl _ lt).elim
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp [second,last]) ne
      · simp only [second,last,lineDist,G.fy.far,G.fz.far]
        omega
      · simp [second,last,lineTag,rightTag,eq]; omega
    · rw [h.sym (second Y.origin)]
      exact G.doneZ h (by simp [Set.mem_range,second,last]) (fun eq => ne (congrArg last eq))

end OrdinalMST.Priority.Arms.Force
end
