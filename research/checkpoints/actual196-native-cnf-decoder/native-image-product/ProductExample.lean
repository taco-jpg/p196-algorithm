import ProductSmoke
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
theorem safe_monitor_image_clash :
    checkCounter safeMonitor safeMonitor ⟨[3],some 0⟩ [.row 12 1] = true := by decide +kernel
theorem safe_monitor_not_closed :
    ¬ FinitePrefixCertificate.Closed safeMonitor := by
  intro hc
  have hn := (checkCounter_sound safeMonitor safeMonitor _ _ safe_monitor_image_clash)
  have hseed : safeMonitor.accepts ⟨[7],some 18⟩ := rfl
  exact hn.2 (((image_inclusion safeMonitor).2 ⟨hc,hseed⟩) _ hn.1)
#print axioms safe_monitor_image_clash
#print axioms safe_monitor_not_closed
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
