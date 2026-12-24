import Verifier65

namespace OrdinalMaxCut.Blocks

def band06 : Band := ⟨171756748800, 175846195200, ![167475022, -11226384, -185153969, 135350878, 83948033, -267008300, -43675255], ![168560080, -14049204, -172956004, 138936343, 87956492, -256759633, -29442101]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good06 : Good65 band06 := by
  apply accepted65 band06 (include_str "data/s06.txt")
  native_decide

end OrdinalMaxCut.Blocks
