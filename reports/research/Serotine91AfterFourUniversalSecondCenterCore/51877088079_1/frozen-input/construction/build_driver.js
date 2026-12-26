
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed").files;
const shared=load("UniversalControlShared"),old=base["q1127161716_exit_centers_gate.py"];
const scopeLine=old.split("\n").find(l=>l.startsWith("SCOPES = "));
const copied=[cfg.nine,cfg.mirror,cfg.mirror_center,cfg.ordinary_center,cfg.phase];
const semantic=[cfg.foundation,cfg.nine,cfg.ordinary_center,cfg.phase];
const restoration=[cfg.mirror,cfg.mirror_center];
const oldClosure='    h.require(closure == set(sources) and len(closure) == 5, "Exact two-new/three-old generic center closure differs")';
const newClosure=`    h.require(control["semantic_dependency_modules"] == SEMANTIC_DEPENDENCIES
              and control["restoration_only_modules"] == RESTORATION_ONLY,
              "Semantic and original-context-only classifications differ")
    h.require(closure == set(MODULES) | set(SEMANTIC_DEPENDENCIES) and len(closure) == 5,
              "Exact universal target and four semantic dependency closure differs")
    h.require(not (closure & set(RESTORATION_ONLY))
              and set(sources) == closure | set(RESTORATION_ONLY) and len(sources) == 7,
              "Exact two original-context-only imports and seven staged modules differ")`;
const changes=[
 ['Verify two generic center targets using three copied accepted imports.','Verify one universal center target using six copied accepted imports and the original two-center batch context.',1],
 [shared.moduleLine,shared.newModuleLine,1],
 ['DIRECT_NATIVE','COPIED_NATIVE',3],
 ['COPIED_NATIVE = ["P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep"]',
  'COPIED_NATIVE = '+JSON.stringify(copied)+'\nSEMANTIC_DEPENDENCIES = '+JSON.stringify(semantic)+'\nRESTORATION_ONLY = '+JSON.stringify(restoration),1],
 [scopeLine,'SCOPES = '+JSON.stringify([cfg.scope_text]),1],
 ['COUNTS = [1, 1]','COUNTS = [1]',1],
 ['q1127161716-exit-centers',cfg.slug,1],
 ['q1127161716_exit_centers_gate.py',cfg.driver,1],
 ['Exact two-module generic center order required','Exact one-module universal center order required',1],
 ['["batched", "batched"]','["batched"]',1],
 ['and len(control["dependencies"]) == 3,','and len(control["dependencies"]) == 6,',1],
 ['Exactly three copied accepted imports required','Exactly six copied accepted imports required',1],
 ['len(endpoints) == len(set(endpoints)) == 2, "Exactly two endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "Exactly one endpoint required"',1],
 [oldClosure,newClosure,1],
 ['h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"','h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"',1],
 ['TWO_MODULES_TWO_ENDPOINTS_PASS','ONE_MODULE_ONE_ENDPOINT_PASS',2],
 ['["q1127161716_mirrored_exit_center", "q1127161716_nine_exit_center"]','["after_four_universal_second_center_core"]',1],
 ['"scope": '+JSON.stringify(shared.oldScope),'"scope": '+JSON.stringify(cfg.scope_text),1],
 ['"ONE_MODULE_ONE_ENDPOINT_PASS", "native_processes": 6','"ONE_MODULE_ONE_ENDPOINT_PASS", "native_processes": 3',1]
];
const driver=derive(old,changes,"driver");
store("UniversalDriver",driver);
store("UniversalDependencyClassification",{copied,semantic,restoration});
return {driver:textPin(driver.source),recipe_count:driver.recipe.length};
