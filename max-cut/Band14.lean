import Verifier65

namespace OrdinalMaxCut.Blocks

def band14 : Band := ⟨229008998400, 237187891200, ![185926312, -51978199, -97949709, 192245131, 135036980, -20498504, -409513], ![189208825, -58626386, -116221183, 194037558, 82213755, 19800989, -45827314]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good14 : Good65 band14 := by
  apply accepted65 band14 (include_str "data/s14.txt")
  native_decide

end OrdinalMaxCut.Blocks
