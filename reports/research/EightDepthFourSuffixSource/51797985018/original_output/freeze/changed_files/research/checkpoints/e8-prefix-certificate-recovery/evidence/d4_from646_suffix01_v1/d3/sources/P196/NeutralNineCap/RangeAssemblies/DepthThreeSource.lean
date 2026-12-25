import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthThreeSource

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 14656 :=
  NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000.valid hI

private theorem leaf_000001 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 14656 16384 :=
  NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001.valid hI

private theorem leaf_000002 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 31040 16384 :=
  NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002.valid hI

private theorem leaf_000003 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 47424 16384 :=
  NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003.valid hI

private theorem leaf_000004 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 63808 15156 :=
  NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004.valid hI

private theorem join_000000_000002 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 31040 :=
  ValidRange.join (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 14656 16384
    (leaf_000000 hI) (leaf_000001 hI)

private theorem join_000003_000005 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 47424 31540 :=
  ValidRange.join (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 47424 16384 15156
    (leaf_000003 hI) (leaf_000004 hI)

private theorem join_000002_000005 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 31040 47924 :=
  ValidRange.join (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 31040 16384 31540
    (leaf_000002 hI) (join_000003_000005 hI)

private theorem join_000000_000005 (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 78964 :=
  ValidRange.join (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 31040 47924
    (join_000000_000002 hI) (join_000002_000005 hI)

theorem full_range (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) : ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) 0 78964 :=
  join_000000_000005 hI

theorem full_fin (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) :
    ∀ i : Fin 78964, (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) i.val=true :=
  ValidRange.fin (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI) (full_range hI)

#print axioms full_range
#print axioms full_fin
end NeutralNineCap.RangeAssemblies.DepthThreeSource
