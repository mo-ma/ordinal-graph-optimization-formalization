import Verifier65

namespace OrdinalMaxCut.Blocks

def band01 : Band := ⟨32715571200, 65431142400, ![-193769667, 28687113, -1105000000, 88770682, -249249039, -259150008, -785113550], ![-17768205, 139732099, -1105000000, 174040009, -1105000000, -161258526, -1105000000]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good01 : Good65 band01 := by
  apply accepted65 band01 (include_str "data/s01.txt")
  native_decide

end OrdinalMaxCut.Blocks
