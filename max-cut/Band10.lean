import Verifier65

namespace OrdinalMaxCut.Blocks

def band10 : Band := ⟨196293427200, 204472320000, ![191191572, -27345435, -160682587, 207099711, 28930902, -197769, -30900402], ![178894404, -32900829, -107521310, 217429667, 103120433, 39312871, 35970272]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good10 : Good65 band10 := by
  apply accepted65 band10 (include_str "data/s10.txt")
  native_decide

end OrdinalMaxCut.Blocks
