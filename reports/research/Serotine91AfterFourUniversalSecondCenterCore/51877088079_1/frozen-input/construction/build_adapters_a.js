
const V=new Function(load("UniversalCoreBuildLib")+";return{derive,textPin};")();
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed").files["adapters/restore_nine_tail_acceptance.py.txt"];
const phase=V.derive(base,[
 ["nine_tail","phase5_core",6],
 ["Q1127161716NineTailStep","ElevenSixFourteenAfterFourPhaseFiveCCenterCore",2]
],"phase5-core");
store("UniversalPhaseAdapter",phase);
const changes=[
 ["restore_nine_tail_acceptance","restore_center_batch_acceptances",1],
 ['"""Copy accepted Q1127161716NineTailStep with its complete original one-import context."""','"""Copy the original two-center batch with all three old imports and its exact accepted prefix."""',1],
 ['pins = spec["nine_tail_acceptances"]','pins = spec["center_batch_acceptances"]',1],
 ['expected_modules = ["P196.Direct196Nongrowth.Q1127161716NineTailStep"]','expected_modules = ["'+cfg.mirror_center+'", "'+cfg.ordinary_center+'"]',1],
 ['pin["status"] == "READY_ORIGINAL_ACCEPTANCE"','pin["status"] == "READY_ORIGINAL_BATCH_ACCEPTANCE"\n                    and pin["required_restoration_mode"] == "ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"',1],
 ['The genuine original nine_tail parent acceptance is required','The genuine original ordered center-batch acceptances are required',1],
 ['r91_seventh_nine_tail_receipt_helper','r91_universal_center_batch_receipt_helper',1],
 ['    restored = {}\n','    restored = {}\n    accepted_prefix = []\n    shared_origin = None\n',1],
 ['        original_index = 0\n','        original_index = selected_index\n        require(pin["original_batch_index"] == original_index,\n                "Exact original center batch index required")\n',1],
 ['require(len(original_dependencies) == 1,','require(len(original_dependencies) == 3,',1],
 ['Exactly one previously copied original accepted imports are required','Exactly three previously copied original accepted imports are required',1],
 ['require(len(expected_dependencies) == 1','require(len(expected_dependencies) == 3\n                and pin["expected_original_dependency_count"] == 3',1],
 ['Complete original nine_tail parent dependency context differs','Complete original three-import center context differs',1],
 ['provenance/q16-batch-nine_tail-acceptance','provenance/universal-original-center-batch-acceptance',1],
 ['"ONE_MODULE_ONE_ENDPOINT_PASS"','"TWO_MODULES_TWO_ENDPOINTS_PASS"',1],
 ['and publication["validation_errors"] == [],','and publication["validation_errors"] == []\n                and [x["module"] for x in publication["accepted_modules"]] == expected_modules,',1],
 ['and pin["original_module_order"] == [name]','and pin["original_module_order"] == expected_modules',1],
 ['        expected_imports = ["P196.Foundations.LychrelDigitSums"]','        expected_imports = [["'+cfg.mirror+'"], ["'+cfg.nine+'"]][original_index]',1]
];
store("UniversalCenterAdapterInitialChanges",changes);
store("UniversalCenterAdapterInterim",V.derive(base,changes,"original-center-batch"));
