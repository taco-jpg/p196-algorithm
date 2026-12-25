import P196.NeutralNineCap.DepthTwoProduction.Retained000000Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000064Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000128Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000192Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000256Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000320Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000384Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000448Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000512Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000576Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000640Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000704Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000768Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000832Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000896Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained000960Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001024Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001088Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001152Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001216Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001280Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001344Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001408Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001472Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001536Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001600Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001664Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001728Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001792Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001856Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001920Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained001984Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002048Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002112Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002176Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002240Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002304Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002368Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002432Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002496Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002560Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002624Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002688Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002752Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002816Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002880Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained002944Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003008Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003072Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003136Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003200Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003264Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003328Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003392Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003456Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003520Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003584Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003648Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003712Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003776Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003840Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003904Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained003968Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained004032Count000064
import P196.NeutralNineCap.DepthTwoProduction.Retained004096Count000060
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of existing accepted interval endpoints.
No finite predicate is evaluated in this module. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoRetained

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000000Count000064.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 64 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000064Count000064.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 128 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000128Count000064.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 192 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000192Count000064.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 256 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000256Count000064.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 320 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000320Count000064.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 384 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000384Count000064.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 448 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000448Count000064.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000512Count000064.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 576 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000576Count000064.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 640 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000640Count000064.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 704 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000704Count000064.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 768 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000768Count000064.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 832 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000832Count000064.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 896 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000896Count000064.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 960 64 :=
  NeutralNineCap.DepthTwoProduction.Retained000960Count000064.valid

private theorem leaf_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001024Count000064.valid

private theorem leaf_000017 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1088 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001088Count000064.valid

private theorem leaf_000018 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1152 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001152Count000064.valid

private theorem leaf_000019 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1216 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001216Count000064.valid

private theorem leaf_000020 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1280 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001280Count000064.valid

private theorem leaf_000021 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1344 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001344Count000064.valid

private theorem leaf_000022 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1408 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001408Count000064.valid

private theorem leaf_000023 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1472 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001472Count000064.valid

private theorem leaf_000024 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001536Count000064.valid

private theorem leaf_000025 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1600 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001600Count000064.valid

private theorem leaf_000026 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1664 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001664Count000064.valid

private theorem leaf_000027 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1728 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001728Count000064.valid

private theorem leaf_000028 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1792 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001792Count000064.valid

private theorem leaf_000029 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1856 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001856Count000064.valid

private theorem leaf_000030 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1920 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001920Count000064.valid

private theorem leaf_000031 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1984 64 :=
  NeutralNineCap.DepthTwoProduction.Retained001984Count000064.valid

private theorem leaf_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002048Count000064.valid

private theorem leaf_000033 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2112 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002112Count000064.valid

private theorem leaf_000034 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2176 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002176Count000064.valid

private theorem leaf_000035 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2240 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002240Count000064.valid

private theorem leaf_000036 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2304 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002304Count000064.valid

private theorem leaf_000037 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2368 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002368Count000064.valid

private theorem leaf_000038 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2432 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002432Count000064.valid

private theorem leaf_000039 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2496 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002496Count000064.valid

private theorem leaf_000040 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002560Count000064.valid

private theorem leaf_000041 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2624 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002624Count000064.valid

private theorem leaf_000042 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2688 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002688Count000064.valid

private theorem leaf_000043 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2752 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002752Count000064.valid

private theorem leaf_000044 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2816 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002816Count000064.valid

private theorem leaf_000045 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2880 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002880Count000064.valid

private theorem leaf_000046 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2944 64 :=
  NeutralNineCap.DepthTwoProduction.Retained002944Count000064.valid

private theorem leaf_000047 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3008 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003008Count000064.valid

private theorem leaf_000048 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003072Count000064.valid

private theorem leaf_000049 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3136 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003136Count000064.valid

private theorem leaf_000050 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3200 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003200Count000064.valid

private theorem leaf_000051 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3264 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003264Count000064.valid

private theorem leaf_000052 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3328 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003328Count000064.valid

private theorem leaf_000053 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3392 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003392Count000064.valid

private theorem leaf_000054 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3456 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003456Count000064.valid

private theorem leaf_000055 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3520 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003520Count000064.valid

private theorem leaf_000056 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003584Count000064.valid

private theorem leaf_000057 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3648 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003648Count000064.valid

private theorem leaf_000058 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3712 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003712Count000064.valid

private theorem leaf_000059 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3776 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003776Count000064.valid

private theorem leaf_000060 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3840 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003840Count000064.valid

private theorem leaf_000061 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3904 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003904Count000064.valid

private theorem leaf_000062 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3968 64 :=
  NeutralNineCap.DepthTwoProduction.Retained003968Count000064.valid

private theorem leaf_000063 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 4032 64 :=
  NeutralNineCap.DepthTwoProduction.Retained004032Count000064.valid

private theorem leaf_000064 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 4096 60 :=
  NeutralNineCap.DepthTwoProduction.Retained004096Count000060.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 64 64
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 128 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 128 64 64
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 128 128
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 256 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 256 64 64
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 384 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 384 64 64
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 256 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 256 128 128
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 256 256
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 64 64
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 640 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 640 64 64
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 128 128
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 768 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 768 64 64
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 896 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 896 64 64
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 768 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 768 128 128
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 512 256 256
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 512 512
    (join_000000_000008) (join_000008_000016)

private theorem join_000016_000018 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 64 64
    (leaf_000016) (leaf_000017)

private theorem join_000018_000020 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1152 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1152 64 64
    (leaf_000018) (leaf_000019)

private theorem join_000016_000020 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 128 128
    (join_000016_000018) (join_000018_000020)

private theorem join_000020_000022 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1280 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1280 64 64
    (leaf_000020) (leaf_000021)

private theorem join_000022_000024 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1408 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1408 64 64
    (leaf_000022) (leaf_000023)

private theorem join_000020_000024 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1280 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1280 128 128
    (join_000020_000022) (join_000022_000024)

private theorem join_000016_000024 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 256 256
    (join_000016_000020) (join_000020_000024)

private theorem join_000024_000026 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 64 64
    (leaf_000024) (leaf_000025)

private theorem join_000026_000028 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1664 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1664 64 64
    (leaf_000026) (leaf_000027)

private theorem join_000024_000028 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 128 128
    (join_000024_000026) (join_000026_000028)

private theorem join_000028_000030 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1792 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1792 64 64
    (leaf_000028) (leaf_000029)

private theorem join_000030_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1920 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1920 64 64
    (leaf_000030) (leaf_000031)

private theorem join_000028_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1792 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1792 128 128
    (join_000028_000030) (join_000030_000032)

private theorem join_000024_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1536 256 256
    (join_000024_000028) (join_000028_000032)

private theorem join_000016_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 1024 512 512
    (join_000016_000024) (join_000024_000032)

private theorem join_000000_000032 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 1024 1024
    (join_000000_000016) (join_000016_000032)

private theorem join_000032_000034 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 64 64
    (leaf_000032) (leaf_000033)

private theorem join_000034_000036 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2176 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2176 64 64
    (leaf_000034) (leaf_000035)

private theorem join_000032_000036 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 128 128
    (join_000032_000034) (join_000034_000036)

private theorem join_000036_000038 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2304 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2304 64 64
    (leaf_000036) (leaf_000037)

private theorem join_000038_000040 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2432 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2432 64 64
    (leaf_000038) (leaf_000039)

private theorem join_000036_000040 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2304 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2304 128 128
    (join_000036_000038) (join_000038_000040)

private theorem join_000032_000040 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 256 256
    (join_000032_000036) (join_000036_000040)

private theorem join_000040_000042 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 64 64
    (leaf_000040) (leaf_000041)

private theorem join_000042_000044 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2688 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2688 64 64
    (leaf_000042) (leaf_000043)

private theorem join_000040_000044 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 128 128
    (join_000040_000042) (join_000042_000044)

private theorem join_000044_000046 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2816 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2816 64 64
    (leaf_000044) (leaf_000045)

private theorem join_000046_000048 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2944 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2944 64 64
    (leaf_000046) (leaf_000047)

private theorem join_000044_000048 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2816 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2816 128 128
    (join_000044_000046) (join_000046_000048)

private theorem join_000040_000048 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2560 256 256
    (join_000040_000044) (join_000044_000048)

private theorem join_000032_000048 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 512 512
    (join_000032_000040) (join_000040_000048)

private theorem join_000048_000050 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 64 64
    (leaf_000048) (leaf_000049)

private theorem join_000050_000052 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3200 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3200 64 64
    (leaf_000050) (leaf_000051)

private theorem join_000048_000052 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 128 128
    (join_000048_000050) (join_000050_000052)

private theorem join_000052_000054 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3328 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3328 64 64
    (leaf_000052) (leaf_000053)

private theorem join_000054_000056 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3456 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3456 64 64
    (leaf_000054) (leaf_000055)

private theorem join_000052_000056 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3328 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3328 128 128
    (join_000052_000054) (join_000054_000056)

private theorem join_000048_000056 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 256 256
    (join_000048_000052) (join_000052_000056)

private theorem join_000056_000058 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 64 64
    (leaf_000056) (leaf_000057)

private theorem join_000058_000060 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3712 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3712 64 64
    (leaf_000058) (leaf_000059)

private theorem join_000056_000060 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 128 128
    (join_000056_000058) (join_000058_000060)

private theorem join_000060_000062 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3840 128 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3840 64 64
    (leaf_000060) (leaf_000061)

private theorem join_000063_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 4032 124 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 4032 64 60
    (leaf_000063) (leaf_000064)

private theorem join_000062_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3968 188 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3968 64 124
    (leaf_000062) (join_000063_000065)

private theorem join_000060_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3840 316 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3840 128 188
    (join_000060_000062) (join_000062_000065)

private theorem join_000056_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 572 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3584 256 316
    (join_000056_000060) (join_000060_000065)

private theorem join_000048_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 1084 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 3072 512 572
    (join_000048_000056) (join_000056_000065)

private theorem join_000032_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 2108 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 2048 1024 1084
    (join_000032_000048) (join_000048_000065)

private theorem join_000000_000065 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 4156 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 2048 2108
    (join_000000_000032) (join_000032_000065)

theorem full_range : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck 0 4156 :=
  join_000000_000065

theorem full_fin :
    ∀ i : Fin 4156, NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck i.val=true :=
  ValidRange.fin NeutralNineCap.EightBulkDepthTwoProduction.retainedCheck (full_range)

#print axioms full_range
#print axioms full_fin
end NeutralNineCap.RangeAssemblies.DepthTwoRetained
