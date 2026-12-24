import Verifier65

namespace OrdinalMaxCut.Blocks

def band07 : Band := ⟨175846195200, 179935641600, ![168560080, -14049204, -186405804, 225706208, 87956492, 62714860, -49695906], ![169586105, -16784911, -185583177, 210280304, 92091064, 94567096, -52951392]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good07 : Good65 band07 := by
  apply accepted65 band07 (include_str "data/s07.txt")
  native_decide

end OrdinalMaxCut.Blocks
