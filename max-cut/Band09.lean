import Verifier65

namespace OrdinalMaxCut.Blocks

def band09 : Band := ⟨188114534400, 196293427200, ![172254615, -22361456, -211704090, 193788296, 93526628, -43265898, -102697998], ![179544456, -28110147, -111918768, 243093903, 66779765, 151101678, 46815990]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good09 : Good65 band09 := by
  apply accepted65 band09 (include_str "data/s09.txt")
  native_decide

end OrdinalMaxCut.Blocks
