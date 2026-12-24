import Verifier65

namespace OrdinalMaxCut.Blocks

def band03 : Band := ⟨130862284800, 147220070400, ![177606507, 169182, -157155570, 266882759, 17372056, 314526719, 80595359], ![144578538, -4895202, -123182761, 280658898, 77028991, 339087905, 105584102]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem good03 : Good65 band03 := by
  apply accepted65 band03 (include_str "data/s03.txt")
  native_decide

end OrdinalMaxCut.Blocks
