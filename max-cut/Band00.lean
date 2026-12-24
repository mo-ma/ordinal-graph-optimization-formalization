import Verifier65

namespace OrdinalMaxCut.Blocks

def band00 : Band := ⟨4089446400, 32715571200, ![-200564273, 3325894, -1105000000, 10437102, -259442469, -438059583, -732076150], ![-11497005, 81655587, -1105000000, 75504273, -1105000000, -410740369, -1105000000]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good00 : Good65 band00 := by
  apply accepted65 band00 (include_str "data/s00.txt")
  native_decide

end OrdinalMaxCut.Blocks
