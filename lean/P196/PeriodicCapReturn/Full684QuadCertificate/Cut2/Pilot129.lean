import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Periods
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

/-! Same row129 pilot, partitioned into independently checked source-entry ranges.
The original data, full row statement, options and physical checker are unchanged.
Every range calls the original nodeAtB, including all 38 physical witnesses.
A generic range-union proof joins all 1473 entries; no numerical result is assumed.
This repaired source remains uncompiled until its official gate accepts it. -/
namespace PeriodicCapReturn.Full684QuadCertificate.Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def pilotRows : Nat → Array SparseEntry
  | 129 => Phase129.entries
  | 130 => Phase130.entries
  | _ => #[]

def pilotCertificate : Certificate :=
  sparseCertificate pilotRows periodEntries

private def pilotEntryCheck (e : SparseEntry) : Bool :=
  nodeAtB pilotCertificate 2 129
    (PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.unpackedCode e.code)

private theorem all_range_join {α : Type} (xs : Array α) (p : α → Bool)
    (lo mid hi : Nat)
    (hleft : xs.all p lo mid=true) (hright : xs.all p mid hi=true) :
    xs.all p lo hi=true := by
  apply Array.all_iff_forall.mpr
  intro i hiSize hbetween
  by_cases hmid : i<mid
  · exact (Array.all_iff_forall.mp hleft) i hiSize ⟨hbetween.1,hmid⟩
  · have hmid' : mid≤i := by omega
    exact (Array.all_iff_forall.mp hright) i hiSize ⟨hmid',hbetween.2⟩

private theorem pilotEntries_size : Phase129.entries.size=1473 := rfl

private theorem pilot_block_000 :
    Phase129.entries.all pilotEntryCheck 0 32=true := by decide

private theorem pilot_block_001 :
    Phase129.entries.all pilotEntryCheck 32 64=true := by decide

private theorem pilot_block_002 :
    Phase129.entries.all pilotEntryCheck 64 96=true := by decide

private theorem pilot_block_003 :
    Phase129.entries.all pilotEntryCheck 96 128=true := by decide

private theorem pilot_block_004 :
    Phase129.entries.all pilotEntryCheck 128 160=true := by decide

private theorem pilot_block_005 :
    Phase129.entries.all pilotEntryCheck 160 192=true := by decide

private theorem pilot_block_006 :
    Phase129.entries.all pilotEntryCheck 192 224=true := by decide

private theorem pilot_block_007 :
    Phase129.entries.all pilotEntryCheck 224 256=true := by decide

private theorem pilot_block_008 :
    Phase129.entries.all pilotEntryCheck 256 288=true := by decide

private theorem pilot_block_009 :
    Phase129.entries.all pilotEntryCheck 288 320=true := by decide

private theorem pilot_block_010 :
    Phase129.entries.all pilotEntryCheck 320 352=true := by decide

private theorem pilot_block_011 :
    Phase129.entries.all pilotEntryCheck 352 384=true := by decide

private theorem pilot_block_012 :
    Phase129.entries.all pilotEntryCheck 384 416=true := by decide

private theorem pilot_block_013 :
    Phase129.entries.all pilotEntryCheck 416 448=true := by decide

private theorem pilot_block_014 :
    Phase129.entries.all pilotEntryCheck 448 480=true := by decide

private theorem pilot_block_015 :
    Phase129.entries.all pilotEntryCheck 480 512=true := by decide

private theorem pilot_block_016 :
    Phase129.entries.all pilotEntryCheck 512 544=true := by decide

private theorem pilot_block_017 :
    Phase129.entries.all pilotEntryCheck 544 576=true := by decide

private theorem pilot_block_018 :
    Phase129.entries.all pilotEntryCheck 576 608=true := by decide

private theorem pilot_block_019 :
    Phase129.entries.all pilotEntryCheck 608 640=true := by decide

private theorem pilot_block_020 :
    Phase129.entries.all pilotEntryCheck 640 672=true := by decide

private theorem pilot_block_021 :
    Phase129.entries.all pilotEntryCheck 672 704=true := by decide

private theorem pilot_block_022 :
    Phase129.entries.all pilotEntryCheck 704 736=true := by decide

private theorem pilot_block_023 :
    Phase129.entries.all pilotEntryCheck 736 768=true := by decide

private theorem pilot_block_024 :
    Phase129.entries.all pilotEntryCheck 768 800=true := by decide

private theorem pilot_block_025 :
    Phase129.entries.all pilotEntryCheck 800 832=true := by decide

private theorem pilot_block_026 :
    Phase129.entries.all pilotEntryCheck 832 864=true := by decide

private theorem pilot_block_027 :
    Phase129.entries.all pilotEntryCheck 864 896=true := by decide

private theorem pilot_block_028 :
    Phase129.entries.all pilotEntryCheck 896 928=true := by decide

private theorem pilot_block_029 :
    Phase129.entries.all pilotEntryCheck 928 960=true := by decide

private theorem pilot_block_030 :
    Phase129.entries.all pilotEntryCheck 960 992=true := by decide

private theorem pilot_block_031 :
    Phase129.entries.all pilotEntryCheck 992 1024=true := by decide

private theorem pilot_block_032 :
    Phase129.entries.all pilotEntryCheck 1024 1056=true := by decide

private theorem pilot_block_033 :
    Phase129.entries.all pilotEntryCheck 1056 1088=true := by decide

private theorem pilot_block_034 :
    Phase129.entries.all pilotEntryCheck 1088 1120=true := by decide

private theorem pilot_block_035 :
    Phase129.entries.all pilotEntryCheck 1120 1152=true := by decide

private theorem pilot_block_036 :
    Phase129.entries.all pilotEntryCheck 1152 1184=true := by decide

private theorem pilot_block_037 :
    Phase129.entries.all pilotEntryCheck 1184 1216=true := by decide

private theorem pilot_block_038 :
    Phase129.entries.all pilotEntryCheck 1216 1248=true := by decide

private theorem pilot_block_039 :
    Phase129.entries.all pilotEntryCheck 1248 1280=true := by decide

private theorem pilot_block_040 :
    Phase129.entries.all pilotEntryCheck 1280 1312=true := by decide

private theorem pilot_block_041 :
    Phase129.entries.all pilotEntryCheck 1312 1344=true := by decide

private theorem pilot_block_042 :
    Phase129.entries.all pilotEntryCheck 1344 1376=true := by decide

private theorem pilot_block_043 :
    Phase129.entries.all pilotEntryCheck 1376 1408=true := by decide

private theorem pilot_block_044 :
    Phase129.entries.all pilotEntryCheck 1408 1440=true := by decide

private theorem pilot_block_045 :
    Phase129.entries.all pilotEntryCheck 1440 1472=true := by decide

private theorem pilot_block_046 :
    Phase129.entries.all pilotEntryCheck 1472 1473=true := by decide

private theorem sparse_row129_checked :
    PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.sparseRowB
      pilotRows periodEntries 2 129=true := by
  change Phase129.entries.all pilotEntryCheck 0 Phase129.entries.size=true
  rw [pilotEntries_size]
  exact
    (all_range_join Phase129.entries pilotEntryCheck 0 736 1473
      (all_range_join Phase129.entries pilotEntryCheck 0 352 736
        (all_range_join Phase129.entries pilotEntryCheck 0 160 352
          (all_range_join Phase129.entries pilotEntryCheck 0 64 160
            (all_range_join Phase129.entries pilotEntryCheck 0 32 64
              pilot_block_000
              pilot_block_001)
            (all_range_join Phase129.entries pilotEntryCheck 64 96 160
              pilot_block_002
              (all_range_join Phase129.entries pilotEntryCheck 96 128 160
                pilot_block_003
                pilot_block_004)))
          (all_range_join Phase129.entries pilotEntryCheck 160 256 352
            (all_range_join Phase129.entries pilotEntryCheck 160 192 256
              pilot_block_005
              (all_range_join Phase129.entries pilotEntryCheck 192 224 256
                pilot_block_006
                pilot_block_007))
            (all_range_join Phase129.entries pilotEntryCheck 256 288 352
              pilot_block_008
              (all_range_join Phase129.entries pilotEntryCheck 288 320 352
                pilot_block_009
                pilot_block_010))))
        (all_range_join Phase129.entries pilotEntryCheck 352 544 736
          (all_range_join Phase129.entries pilotEntryCheck 352 448 544
            (all_range_join Phase129.entries pilotEntryCheck 352 384 448
              pilot_block_011
              (all_range_join Phase129.entries pilotEntryCheck 384 416 448
                pilot_block_012
                pilot_block_013))
            (all_range_join Phase129.entries pilotEntryCheck 448 480 544
              pilot_block_014
              (all_range_join Phase129.entries pilotEntryCheck 480 512 544
                pilot_block_015
                pilot_block_016)))
          (all_range_join Phase129.entries pilotEntryCheck 544 640 736
            (all_range_join Phase129.entries pilotEntryCheck 544 576 640
              pilot_block_017
              (all_range_join Phase129.entries pilotEntryCheck 576 608 640
                pilot_block_018
                pilot_block_019))
            (all_range_join Phase129.entries pilotEntryCheck 640 672 736
              pilot_block_020
              (all_range_join Phase129.entries pilotEntryCheck 672 704 736
                pilot_block_021
                pilot_block_022)))))
      (all_range_join Phase129.entries pilotEntryCheck 736 1120 1473
        (all_range_join Phase129.entries pilotEntryCheck 736 928 1120
          (all_range_join Phase129.entries pilotEntryCheck 736 832 928
            (all_range_join Phase129.entries pilotEntryCheck 736 768 832
              pilot_block_023
              (all_range_join Phase129.entries pilotEntryCheck 768 800 832
                pilot_block_024
                pilot_block_025))
            (all_range_join Phase129.entries pilotEntryCheck 832 864 928
              pilot_block_026
              (all_range_join Phase129.entries pilotEntryCheck 864 896 928
                pilot_block_027
                pilot_block_028)))
          (all_range_join Phase129.entries pilotEntryCheck 928 1024 1120
            (all_range_join Phase129.entries pilotEntryCheck 928 960 1024
              pilot_block_029
              (all_range_join Phase129.entries pilotEntryCheck 960 992 1024
                pilot_block_030
                pilot_block_031))
            (all_range_join Phase129.entries pilotEntryCheck 1024 1056 1120
              pilot_block_032
              (all_range_join Phase129.entries pilotEntryCheck 1056 1088 1120
                pilot_block_033
                pilot_block_034))))
        (all_range_join Phase129.entries pilotEntryCheck 1120 1312 1473
          (all_range_join Phase129.entries pilotEntryCheck 1120 1216 1312
            (all_range_join Phase129.entries pilotEntryCheck 1120 1152 1216
              pilot_block_035
              (all_range_join Phase129.entries pilotEntryCheck 1152 1184 1216
                pilot_block_036
                pilot_block_037))
            (all_range_join Phase129.entries pilotEntryCheck 1216 1248 1312
              pilot_block_038
              (all_range_join Phase129.entries pilotEntryCheck 1248 1280 1312
                pilot_block_039
                pilot_block_040)))
          (all_range_join Phase129.entries pilotEntryCheck 1312 1408 1473
            (all_range_join Phase129.entries pilotEntryCheck 1312 1344 1408
              pilot_block_041
              (all_range_join Phase129.entries pilotEntryCheck 1344 1376 1408
                pilot_block_042
                pilot_block_043))
            (all_range_join Phase129.entries pilotEntryCheck 1408 1440 1473
              pilot_block_044
              (all_range_join Phase129.entries pilotEntryCheck 1440 1472 1473
                pilot_block_045
                pilot_block_046))))))

theorem row129_checked : rowB pilotCertificate 2 129=true := by
  exact PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.rowB_of_sparseRowB
    pilotRows periodEntries 2 129 sparse_row129_checked

#print axioms row129_checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2
