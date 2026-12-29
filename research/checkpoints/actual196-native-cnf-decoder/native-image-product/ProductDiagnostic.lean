import ProductSmoke
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
#eval (sparseReached rejectAll rejectAll).length
#eval checkSparse rejectAll rejectAll
#eval (sparseReached rejectAll safeMonitor).length
#eval checkSparse rejectAll safeMonitor
#eval (sparseReached acceptAll safeMonitor).length
#eval checkSparse acceptAll safeMonitor
#eval (sparseReached safeMonitor safeMonitor).length
#eval checkSparseRepair safeMonitor
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
