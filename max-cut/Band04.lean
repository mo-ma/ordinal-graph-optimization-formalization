import Verifier65

namespace OrdinalMaxCut.Blocks

def band04 : Band := ⟨147220070400, 163577856000, ![259665523, -8733166, -397419256, 177994869, -481114751, -77518116, -258023571], ![187925920, -6640322, -337027210, 174437094, -37888344, -126013381, -252411159]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good04 : Good65 band04 := by
  apply accepted65 band04 (include_str "data/s04.txt")
  native_decide

end OrdinalMaxCut.Blocks
