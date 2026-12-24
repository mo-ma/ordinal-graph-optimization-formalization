import Verifier65

namespace OrdinalMaxCut.Blocks

def band08 : Band := ⟨179935641600, 188114534400, ![169043004, -17033315, -122890755, 242008481, 93864797, 132339740, 43102878], ![191152741, -20477262, -110198478, 245532911, 14987934, 133065478, 51132666]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good08 : Good65 band08 := by
  apply accepted65 band08 (include_str "data/s08.txt")
  native_decide

end OrdinalMaxCut.Blocks
