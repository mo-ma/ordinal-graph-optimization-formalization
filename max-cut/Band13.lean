import Verifier65

namespace OrdinalMaxCut.Blocks

def band13 : Band := ⟨220830105600, 229008998400, ![184677961, -45568835, -138426262, 186112394, 132226016, 12218596, -54186743], ![188679985, -51356370, -92090492, 188427148, 127899018, -44547685, 7161622]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good13 : Good65 band13 := by
  apply accepted65 band13 (include_str "data/s13.txt")
  native_decide

end OrdinalMaxCut.Blocks
