import P20P4BareCore
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Fusion196.P20P4BareInterface
theorem rows20 : rowCertificate 2 0 = cert 2 0 := by decide +kernel
theorem certOK20 : certLayerOK 2 0 = true := by decide +kernel
theorem rows21 : rowCertificate 2 1 = cert 2 1 := by decide +kernel
theorem certOK21 : certLayerOK 2 1 = true := by decide +kernel
theorem rows22 : rowCertificate 2 2 = cert 2 2 := by decide +kernel
theorem certOK22 : certLayerOK 2 2 = true := by decide +kernel
theorem rows23 : rowCertificate 2 3 = cert 2 3 := by decide +kernel
theorem certOK23 : certLayerOK 2 3 = true := by decide +kernel
end Fusion196.P20P4BareInterface
