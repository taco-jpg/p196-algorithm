import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051264Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051328Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051392Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051456Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051520Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051584Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051648Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051712Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051776Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051840Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051904Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051968Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052032Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052096Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052160Count000064
import P196.NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052224Count000064

namespace NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source051264Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem join_0_0 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51264 128 :=
  ValidRange.join (sourceCheck5 hI) 51264 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051264Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051328Count000064.valid hI)

private theorem join_0_1 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51392 128 :=
  ValidRange.join (sourceCheck5 hI) 51392 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051392Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051456Count000064.valid hI)

private theorem join_0_2 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51520 128 :=
  ValidRange.join (sourceCheck5 hI) 51520 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051520Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051584Count000064.valid hI)

private theorem join_0_3 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51648 128 :=
  ValidRange.join (sourceCheck5 hI) 51648 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051648Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051712Count000064.valid hI)

private theorem join_0_4 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51776 128 :=
  ValidRange.join (sourceCheck5 hI) 51776 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051776Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051840Count000064.valid hI)

private theorem join_0_5 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51904 128 :=
  ValidRange.join (sourceCheck5 hI) 51904 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051904Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051968Count000064.valid hI)

private theorem join_0_6 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 52032 128 :=
  ValidRange.join (sourceCheck5 hI) 52032 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052032Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052096Count000064.valid hI)

private theorem join_0_7 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 52160 128 :=
  ValidRange.join (sourceCheck5 hI) 52160 64 64
    (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052160Count000064.valid hI) (NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source052224Count000064.valid hI)

private theorem join_1_0 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51264 256 :=
  ValidRange.join (sourceCheck5 hI) 51264 128 128
    (join_0_0 hI) (join_0_1 hI)

private theorem join_1_1 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51520 256 :=
  ValidRange.join (sourceCheck5 hI) 51520 128 128
    (join_0_2 hI) (join_0_3 hI)

private theorem join_1_2 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51776 256 :=
  ValidRange.join (sourceCheck5 hI) 51776 128 128
    (join_0_4 hI) (join_0_5 hI)

private theorem join_1_3 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 52032 256 :=
  ValidRange.join (sourceCheck5 hI) 52032 128 128
    (join_0_6 hI) (join_0_7 hI)

private theorem join_2_0 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51264 512 :=
  ValidRange.join (sourceCheck5 hI) 51264 256 256
    (join_1_0 hI) (join_1_1 hI)

private theorem join_2_1 (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51776 512 :=
  ValidRange.join (sourceCheck5 hI) 51776 256 256
    (join_1_2 hI) (join_1_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51264 1024 :=
  ValidRange.join (sourceCheck5 hI) 51264 512 512
    (join_2_0 hI) (join_2_1 hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source051264Count001024
