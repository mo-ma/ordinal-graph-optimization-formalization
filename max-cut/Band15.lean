import Verifier65

namespace OrdinalMaxCut.Blocks

def band15 : Band := ⟨237187891200, 245366784000, ![199796012, -62165298, -101681775, 192558704, 77714572, -39763828, -9802299], ![196417520, -71528678, -107740347, 196792219, 51031279, 5965843, -26179478]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good15 : Good65 band15 := by
  apply accepted65 band15 (include_str "data/s15.txt")
  native_decide

end OrdinalMaxCut.Blocks
