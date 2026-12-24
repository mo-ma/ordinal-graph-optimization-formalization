import Verifier65

namespace OrdinalMaxCut.Blocks

def band16 : Band := ⟨245366784000, 253545676800, ![196658839, -71628947, -107441217, 196599104, 49999417, 5856994, -25243400], ![201167226, -84763666, -99962733, 199535011, 33575737, -12737712, -7265583]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good16 : Good65 band16 := by
  apply accepted65 band16 ((include_str "data/s16a.txt") ++ (include_str "data/s16b.txt"))
  native_decide

end OrdinalMaxCut.Blocks
