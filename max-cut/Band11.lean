import Verifier65

namespace OrdinalMaxCut.Blocks

def band11 : Band := ⟨204472320000, 212651212800, ![182818441, -32946368, -108683250, 236915679, 86454823, 81756805, 33314216], ![182324298, -38844078, -108066725, 238189783, 118421082, 108493034, 15523248]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good11 : Good65 band11 := by
  apply accepted65 band11 (include_str "data/s11.txt")
  native_decide

end OrdinalMaxCut.Blocks
