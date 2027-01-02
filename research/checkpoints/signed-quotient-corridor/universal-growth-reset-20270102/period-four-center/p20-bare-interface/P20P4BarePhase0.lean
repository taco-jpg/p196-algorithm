import P20P4BareCore
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Fusion196.P20P4BareInterface
theorem rows00 : rowCertificate 0 0 = cert 0 0 := by decide +kernel
theorem certOK00 : certLayerOK 0 0 = true := by decide +kernel
theorem rows01 : rowCertificate 0 1 = cert 0 1 := by decide +kernel
theorem certOK01 : certLayerOK 0 1 = true := by decide +kernel
theorem rows02 : rowCertificate 0 2 = cert 0 2 := by decide +kernel
theorem certOK02 : certLayerOK 0 2 = true := by decide +kernel
theorem rows03 : rowCertificate 0 3 = cert 0 3 := by decide +kernel
theorem certOK03 : certLayerOK 0 3 = true := by decide +kernel
end Fusion196.P20P4BareInterface
