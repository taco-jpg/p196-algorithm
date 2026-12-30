{
  "schema": "p196.source-scope-and-checks.v1",
  "owner": "/root/frontier_audit",
  "native_owner": "/root",
  "module": "P196.W20ScalarT240.Terminal33NineFourClosed",
  "logical_root": "frontier_pending/phase33_nine_four_closed",
  "source": {
    "git_blob": "a86a0f34fab41a0a0a34beb88dedb5cff11ec1ad",
    "bytes": 6121,
    "sha256": "74d5aecaea309c0ab21b5b383438c3d3567ca80284058b1a4f22992a11c8d147"
  },
  "api": {
    "git_blob": "b116504d31d92bd352a2690f4d2027f182fc8e67",
    "bytes": 170043,
    "sha256": "1fdc6d0c2386bcb4d24ae76b7cef2d87a1742e80130219935af75ba1b5c2686d"
  },
  "status": "SOURCE_ONLY_NEVER_INVOKED",
  "scope": "Whole actual Q33.take6=[10,1,2,11,9,4] at width>=6 is excluded. The original low11/13 return-seven caller with actual25 seventh14 is excluded through the unchanged full Fourteen profile.",
  "actual_ports": {
    "time": "base+36, with base in {0,80,160}",
    "source_A": "actual35, [6,4,8,7,12,9], low6=1, high6=0",
    "source_B": "actual36, [13,8,16,15,4,9], low6=0, high6=0, previous high digit5=9",
    "target_C": "actual37, high5=0",
    "endpoint": "MovingColumnDeadEnds.moving_no_low_dead_end"
  },
  "mathematical_checks": [
    "The source35 low exit is one for either exterior binary low carry: coefficient12 supplies carry1 to the final9.",
    "The unchanged Future low36_exit supplies low36cut6zero for either exterior low bit.",
    "The retained RefinedProfile supplies actual35cut6zero, actual36cut6zero, actual37cut5zero; no independent carry replacement is used.",
    "The same retained Transport.selected supplies both literal actual35/36 prefixes.",
    "Actual36 previous high digit index5 is (9+H36cut6)%10=9.",
    "The moving endpoint uses destination index5, with actual scalarCarry(base+37) normalized to the same modulo240 target.",
    "The original endpoint derives width>=11 from the unchanged Fourteen profile and uses its same-row Q33 literal. All original and additional caller premises are retained."
  ],
  "audits": [
    "W20ScalarT240.Terminal33NineFourClosed.low35_exit",
    "W20ScalarT240.Terminal33NineFourClosed.caps_phase36_nine_low_dead_excluded",
    "W20ScalarT240.Terminal33NineFourClosed.caps_phase33_nine_four_excluded",
    "W20ScalarT240.Terminal33NineFourClosed.caps_original_seven_fourteen_excluded"
  ],
  "expected_audit_count": 4,
  "checks": [
    {
      "name": "source_identity",
      "ok": true
    },
    {
      "name": "no_placeholder",
      "ok": true
    },
    {
      "name": "four_audits",
      "ok": true
    },
    {
      "name": "own_span:phase_lt",
      "ok": true
    },
    {
      "name": "own_rejoin:phase_lt",
      "ok": true
    },
    {
      "name": "own_span:actual_edge",
      "ok": true
    },
    {
      "name": "own_rejoin:actual_edge",
      "ok": true
    },
    {
      "name": "own_span:take_value",
      "ok": true
    },
    {
      "name": "own_rejoin:take_value",
      "ok": true
    },
    {
      "name": "own_span:moving36_phases",
      "ok": true
    },
    {
      "name": "own_rejoin:moving36_phases",
      "ok": true
    },
    {
      "name": "own_span:low35_exit",
      "ok": true
    },
    {
      "name": "own_rejoin:low35_exit",
      "ok": true
    },
    {
      "name": "own_span:caps_phase36_nine_low_dead_excluded",
      "ok": true
    },
    {
      "name": "own_rejoin:caps_phase36_nine_low_dead_excluded",
      "ok": true
    },
    {
      "name": "own_span:caps_phase33_nine_four_excluded",
      "ok": true
    },
    {
      "name": "own_rejoin:caps_phase33_nine_four_excluded",
      "ok": true
    },
    {
      "name": "own_span:caps_original_seven_fourteen_excluded",
      "ok": true
    },
    {
      "name": "own_rejoin:caps_original_seven_fourteen_excluded",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:capsB",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:edgeB",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:norm",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:leftLow",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:cut",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:scalarCarry",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:clock",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Spec:advance",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.ColumnNormalization:edge_ports",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.ColumnNormalization:highDigitAt_eq",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.ColumnNormalization:lowCarryAt",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.ColumnNormalization:highCarryAt",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.ColumnNormalization:highDigitAt",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Tail:leftLow_le_one",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.MovingColumnDeadEnds:moving_no_low_dead_end",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureAlgebra:Profile",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureAlgebra:low36_exit",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureActual:Transport",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureActual:Route",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureActual:RefinedProfile",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal33NineFourFutureActual:caps_phase33_nine_four_profile",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal17ReturnSevenFourteenActual:OriginalProfile",
      "ok": true
    },
    {
      "name": "called_span:P196.W20ScalarT240.Terminal17ReturnSevenFourteenActual:caps_original_seven_fourteen_profile",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.Spec",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.ColumnNormalization",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.Tail",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.MovingColumnDeadEnds",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.Terminal17ReturnSevenFourteenActual",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.Terminal33NineFourFutureAlgebra",
      "ok": true
    },
    {
      "name": "whole:P196.W20ScalarT240.Terminal33NineFourFutureActual",
      "ok": true
    },
    {
      "name": "binder_inverse",
      "ok": true
    }
  ],
  "check_pass": 50,
  "check_fail": 0,
  "copied_helpers": [
    "phase_lt",
    "actual_edge",
    "take_value",
    "moving36_phases"
  ],
  "copied_from": {
    "git_blob": "66e8b662f6cbe165d4bf8dc59929ce2d73c5e1f2",
    "api": "27c9d2f09438557a3bb783670dd8c7a13356edaf"
  },
  "preventive_draft": {
    "source": {
      "git_blob": "5c293a471f80e891aa0ea5214b6da3a9de3c31c3",
      "bytes": 6117,
      "sha256": "19f5484a1a823fc680535a7eb7aa74168c5d7eb5bbaae829f8298278b20c0319"
    },
    "status": "UNINVOKED_RETIRED_BEFORE_HANDOFF",
    "change": "Rename the private proof-local identifier cases to choices at its introduction and use; all theorem types unchanged.",
    "inverse_exact": true
  },
  "native_qualification": "Native13 target originals are not yet available to this author. The unchanged6b9/66e supplier pair is source-only and planned for native14. No native result is inferred.",
  "compiler_invocations": 0,
  "numerical_queries": 0,
  "finite_predicate_evaluations": 0,
  "accepted_replays": 0,
  "raw_object_exports": 0
}
