
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed").files;
const shared=load("UniversalControlShared");
const publisher=derive(base["publish_evidence.py"],[
 ['Preserve actual Q1127161716 outcomes on the sole isolated branch.','Preserve actual universal second-center outcomes on the sole isolated branch.',1],
 ['q1127161716-exit-centers',cfg.slug,7],
 [shared.moduleLine,shared.newModuleLine,1],
 ['Serotine91Q1127161716ExitCenters','Serotine91AfterFourUniversalSecondCenterCore',1],
 ['q1127161716_exit_centers_gate.py',cfg.driver,2],
 ['len(result["endpoints"]) == [1, 1][index]','len(result["endpoints"]) == [1][index]',1],
 ['TWO_MODULES_TWO_ENDPOINTS_PASS','ONE_MODULE_ONE_ENDPOINT_PASS',1],
 ['len(accepted) == 2 and sum(len(row["endpoints"]) for row in accepted) == 2','len(accepted) == 1 and sum(len(row["endpoints"]) for row in accepted) == 1',1],
 ['                    and result["native_processes"] == 6','                    and result["native_processes"] == 3',1],
 ['["q1127161716_mirrored_exit_center", "q1127161716_nine_exit_center"]','["after_four_universal_second_center_core"]',1],
 [shared.oldScope,cfg.scope_text,1]
],"publisher");
const workflow=derive(base["workflow.template.yml"],[
 ['Serotine91 Q1127161716 generic exit centers','Serotine91 universal second-center core',1],
 ['q1127161716-exit-centers',cfg.slug,25],
 ['q1127161716_exit_centers_gate.py',cfg.driver,2],
 ['Prepare two frozen center sources with three accepted imports','Prepare one frozen universal source with six accepted imports',1],
 ['Strict compilation same-object replay and one full type audit per center module','Strict compilation same-object replay and one full imported type audit',1]
],"workflow");
store("UniversalPublisher",publisher);store("UniversalWorkflowTemplate",workflow);
return {publisher:textPin(publisher.source),publisher_recipes:publisher.recipe.length,workflow:textPin(workflow.source),workflow_recipes:workflow.recipe.length};
