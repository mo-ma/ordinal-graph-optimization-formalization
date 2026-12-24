import Verifier65

namespace OrdinalMaxCut.Blocks

def band05 : Band := ⟨163577856000, 171756748800, ![156635700, -16239236, -113202037, 208419107, 108508062, -42647995, 104436358], ![167356098, -11392355, -191039758, 214033885, 83903235, 130619229, -51918243]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good05 : Good65 band05 := by
  apply accepted65 band05 (include_str "data/s05.txt")
  native_decide

end OrdinalMaxCut.Blocks
