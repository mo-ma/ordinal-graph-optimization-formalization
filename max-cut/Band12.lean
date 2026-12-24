import Verifier65

namespace OrdinalMaxCut.Blocks

def band12 : Band := ⟨212651212800, 220830105600, ![181603799, -39171379, -96476471, 182062270, 121127045, -19340828, 36053095], ![185124446, -45207578, -110623357, 169774306, 131694615, -134096963, -6894290]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good12 : Good65 band12 := by
  apply accepted65 band12 (include_str "data/s12.txt")
  native_decide

end OrdinalMaxCut.Blocks
