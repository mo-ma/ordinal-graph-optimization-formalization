import Band00
import Band01
import Band02
import Band03
import Band04
import Band05
import Band06
import Band07
import Band08
import Band09
import Band10
import Band11
import Band12
import Band13
import Band14
import Band15
import Band16
import Band17

/-!
# The complete four-interval Max-Cut guarantee

The comparisons for all 18 consecutive intervals have been proved
inside Lean using native_decide on the executable verifier. The
verification trusts Lean's native-code evaluation via Lean.ofReduceBool.
The construction, the checker's soundness and the lower bounds use only
the ordinary logical axioms of mathlib.
-/

set_option autoImplicit false
namespace OrdinalMaxCut
namespace Blocks

/-- One of the closed intervals contains the smaller-side mass.
Its vector is chosen once for the entire comparator. -/
theorem certificate65 : Certificate65 := by
  intro α hlo hhi
  have h00 : (band00.lo : ℝ) / S65 ≤ α := by
    rw [show (band00.lo : ℝ) / S65 = 1/128 by norm_num [band00, S65]]
    exact hlo
  rcases le_total α ((band00.hi : ℝ) / S65) with u00 | h01
  · exact ⟨affineQ band00 α, good00 α h00 u00⟩
  rcases le_total α ((band01.hi : ℝ) / S65) with u01 | h02
  · exact ⟨affineQ band01 α, good01 α h01 u01⟩
  rcases le_total α ((band02.hi : ℝ) / S65) with u02 | h03
  · exact ⟨affineQ band02 α, good02 α h02 u02⟩
  rcases le_total α ((band03.hi : ℝ) / S65) with u03 | h04
  · exact ⟨affineQ band03 α, good03 α h03 u03⟩
  rcases le_total α ((band04.hi : ℝ) / S65) with u04 | h05
  · exact ⟨affineQ band04 α, good04 α h04 u04⟩
  rcases le_total α ((band05.hi : ℝ) / S65) with u05 | h06
  · exact ⟨affineQ band05 α, good05 α h05 u05⟩
  rcases le_total α ((band06.hi : ℝ) / S65) with u06 | h07
  · exact ⟨affineQ band06 α, good06 α h06 u06⟩
  rcases le_total α ((band07.hi : ℝ) / S65) with u07 | h08
  · exact ⟨affineQ band07 α, good07 α h07 u07⟩
  rcases le_total α ((band08.hi : ℝ) / S65) with u08 | h09
  · exact ⟨affineQ band08 α, good08 α h08 u08⟩
  rcases le_total α ((band09.hi : ℝ) / S65) with u09 | h10
  · exact ⟨affineQ band09 α, good09 α h09 u09⟩
  rcases le_total α ((band10.hi : ℝ) / S65) with u10 | h11
  · exact ⟨affineQ band10 α, good10 α h10 u10⟩
  rcases le_total α ((band11.hi : ℝ) / S65) with u11 | h12
  · exact ⟨affineQ band11 α, good11 α h11 u11⟩
  rcases le_total α ((band12.hi : ℝ) / S65) with u12 | h13
  · exact ⟨affineQ band12 α, good12 α h12 u12⟩
  rcases le_total α ((band13.hi : ℝ) / S65) with u13 | h14
  · exact ⟨affineQ band13 α, good13 α h13 u13⟩
  rcases le_total α ((band14.hi : ℝ) / S65) with u14 | h15
  · exact ⟨affineQ band14 α, good14 α h14 u14⟩
  rcases le_total α ((band15.hi : ℝ) / S65) with u15 | h16
  · exact ⟨affineQ band15 α, good15 α h15 u15⟩
  rcases le_total α ((band16.hi : ℝ) / S65) with u16 | h17
  · exact ⟨affineQ band16 α, good16 α h16 u16⟩
  have u17 : α ≤ (band17.hi : ℝ) / S65 := by
    rw [show (band17.hi : ℝ) / S65 = 1/2 by norm_num [band17, S65]]
    exact hhi
  exact ⟨affineQ band17 α, good17 α h17 u17⟩

end Blocks

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Unrestricted upper bound for every compatible finite pseudometric.
The supplied vertex v is used only as a fallback for a trivial assignment. -/
theorem maxcut65 (r : Profile V) (d : V → V → ℝ) (hd : MetricData d)
    (hr : ∀ p i j, r p i ≤ r p j → d p j ≤ d p i) (v : V) (hv : ∃ u, u ≠ v) :
    (∀ a, Proper (repair v a)) ∧ ∀ b,
      42/65 * cut d b ≤ ∑ a, (rule65 r).w a * cut d (repair v a) :=
  proper_upper65 Blocks.certificate65 r d hd hr v hv

#print axioms Blocks.accepted65
#print axioms Blocks.certificate65
#print axioms maxcut65
#print axioms maxcut_lower
#print axioms proper_sharp
end OrdinalMaxCut
