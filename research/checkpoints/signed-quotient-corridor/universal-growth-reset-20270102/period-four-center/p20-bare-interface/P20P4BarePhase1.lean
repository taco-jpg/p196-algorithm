import P20P4BareCore
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Fusion196.P20P4BareInterface
theorem rows10 : rowCertificate 1 0 = cert 1 0 := by decide +kernel
theorem certOK10 : certLayerOK 1 0 = true := by decide +kernel
theorem rows11 : rowCertificate 1 1 = cert 1 1 := by decide +kernel
theorem certOK11 : certLayerOK 1 1 = true := by decide +kernel
theorem rows12 : rowCertificate 1 2 = cert 1 2 := by decide +kernel
theorem certOK12 : certLayerOK 1 2 = true := by decide +kernel
theorem rows13 : rowCertificate 1 3 = cert 1 3 := by decide +kernel
theorem certOK13 : certLayerOK 1 3 = true := by decide +kernel
end Fusion196.P20P4BareInterface
