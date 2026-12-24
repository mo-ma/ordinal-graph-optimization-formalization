import Verifier65

namespace OrdinalMaxCut.Blocks

def band02 : Band := ⟨65431142400, 130862284800, ![15409953, 89818118, -310554413, 236868775, -856386713, 1011327018, 48474907], ![156519337, 7973069, -226387629, 192887617, -121397198, 262714309, -19260540]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good02 : Good65 band02 := by
  apply accepted65 band02 (include_str "data/s02.txt")
  native_decide

end OrdinalMaxCut.Blocks
