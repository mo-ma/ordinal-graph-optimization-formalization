import Verifier65

namespace OrdinalMaxCut.Blocks

def band17 : Band := ⟨253545676800, 261724569600, ![201893991, -85045376, -100177194, 199123327, 34765718, -19224413, -7124728], ![202312175, -92713322, -92425450, 202882602, 24415703, -22880858, 749476]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good17 : Good65 band17 := by
  apply accepted65 band17 ((include_str "data/s17a.txt") ++ (include_str "data/s17b.txt"))
  native_decide

end OrdinalMaxCut.Blocks
