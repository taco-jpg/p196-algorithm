import P20P4BareCore
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Fusion196.P20P4BareInterface
theorem rows30 : rowCertificate 3 0 = cert 3 0 := by decide +kernel
theorem certOK30 : certLayerOK 3 0 = true := by decide +kernel
theorem rows31 : rowCertificate 3 1 = cert 3 1 := by decide +kernel
theorem certOK31 : certLayerOK 3 1 = true := by decide +kernel
theorem rows32 : rowCertificate 3 2 = cert 3 2 := by decide +kernel
theorem certOK32 : certLayerOK 3 2 = true := by decide +kernel
theorem rows33 : rowCertificate 3 3 = cert 3 3 := by decide +kernel
theorem certOK33 : certLayerOK 3 3 = true := by decide +kernel
end Fusion196.P20P4BareInterface
