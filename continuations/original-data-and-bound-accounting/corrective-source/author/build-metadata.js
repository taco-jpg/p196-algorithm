return function(H,old,exec,refs){
const current={...exec.records},pairs=[...exec.pairs],parent=exec.parentAfter;
const clone=x=>JSON.parse(JSON.stringify(x));
const enc=x=>JSON.stringify(x,null,2)+"\n";
const mappings={};
function remember(path,r){mappings[old[path].identity.git_blob]=r.identity;current[path]=r;}
for(const [p,r]of Object.entries(exec.records))remember(p,r);
function pins(v){if(Array.isArray(v))return v.map(pins);if(v&&typeof v==="object"){let r=Object.fromEntries(Object.entries(v).map(([k,x])=>[k,pins(x)]));if(mappings[r.git_blob])r={...r,...mappings[r.git_blob]};return r;}return v;}
function put(path,value){const text=enc(value),before=old[path],r={identity:H.pin(text),text};let a=0,b=0;while(a<before.text.length&&a<text.length&&before.text[a]===text[a])a++;while(b<before.text.length-a&&b<text.length-a&&before.text[before.text.length-1-b]===text[text.length-1-b])b++;
 const step={at:H.utf8(before.text.slice(0,a)).length,old_text:before.text.slice(a,b?before.text.length-b:undefined),new_text:text.slice(a,b?text.length-b:undefined)};
 pairs.push({path,before:{identity:before.identity,complete_utf8:before.text},after:{identity:r.identity,complete_utf8:r.text},forward:[step],inverse:[{at:step.at,old_text:step.new_text,new_text:step.old_text}]});remember(path,r);return r;
}
const failed={
 controller:parent,run:52493903975,attempt:1,job:162398673841,
 Root_failure:refs.failure,independent_failure:refs.failure_review,
 closed_grant:refs.closed_grant,status:"CLOSED_FAILED_PRECLAIM_ZERO_ORIGINAL_REQUESTS",
 native_requests:{ZIP:0,LOG:0,metadata:0},claim:null,DATA:null,
 cumulative_native_consumption:{ZIP:1,LOG:1},separate_collector_intake:{LOG:1,ZIP:0,closed:true},
 unused_supplemental_native_ZIP_allowance:1,new_Root_grant_required:true
};
const activation={
 event:"push",repository:"taco-jpg/p196-algorithm",ref:"refs/heads/maintenance/subject-migration-evidence-custody-52441574576-18129955145-full-originals-control1",
 branch:"maintenance/subject-migration-evidence-custody-52441574576-18129955145-full-originals-control1",
 created:false,deleted:false,forced:false,before:parent,after:"exact independently reviewed new collector GITHUB_SHA",run_attempt:1,sole_parent:parent,control_leaf_count:6,
 Root_admission:"Freshly verify the same existing branch equals df915, no claim/DATA head has intervened, current ownership29/31, time, original expiry and a genuinely new grant explicitly closing failed52493903975 and olda327. Make exactly one nonforce expected-df915-to-reviewed-child update. Never reseed, create/delete/reset/force the branch or blindly retry an ambiguous result.",
 runtime_admission:"Actual enabled request passes real bind_input as pure preflight before22 fixtures. Unchanged checkout/sole-parent/six-leaf/initial-head and durable-claim gates precede all metadata/ZIP. Claim publication checks the expected head twice, pushes nonforce atomically and reads back exact ownership.",
 original_budget_scope:"Closed prior native1ZIP1LOG stays closed. Failed supplemental52493903975 consumed0ZIP0LOG0metadata and its grant is closed. Only a new Root grant may authorize the one still-unused supplemental ZIP and zero LOG. Cumulative ceiling remains2ZIP1LOG.",
 reseed:false,new_branch:false,delete:false,force:false,automatic_retry:false
};
let review=pins(JSON.parse(old["templates/Root-review.json"].text));
review.qualification="Inactive Root-only SOURCE_CONTROL for the same exact failed native producer52441574576/1 and artifact18129955145. This corrective source follows preclaim failure52493903975, zero native requests, closed granta327. Root must attach exact current SOURCE/failure evidence and a genuinely NEW grant explicitly closing that failed attempt. Same existing branch, sole parent/beforedf915, one nonforce expected-head update, no reseed. Prior native1ZIP1LOG stays closed; at most one unused supplemental ZIP/zero LOG, cumulative2ZIP1LOG. Actual input preflight and22 actual fixtures remain mandatory.";
put("templates/Root-review.json",review);
let cm=pins(JSON.parse(old["templates/control-manifest.json"].text));
cm.qualification="Inactive six-leaf template for the same-branch df915 corrective successor. Root must supply new SOURCE_CONTROL/INPUT/grant references after exact SOURCE acceptance. Actual request bind_input precedes22 fixtures and every claim/network path. All collection/claim/publication/archive functions, all22 names/assertions/limits and21 fixture bodies remain literal; test08 changes only the required parent SHA.";
put("templates/control-manifest.json",cm);
let race=clone(JSON.parse(old["activation-race-proof.json"].text));
race.branch=activation.branch;race.required_seed=null;race.required_existing_head=parent;race.new_controller_sole_parent=parent;race.new_controller=null;
race.preserved_order=["source/hash/AST/request checks","actual request bind_input preflight","22 actual fixture methods","validate_inputs","durable_claim","fresh_metadata","download_original"];
race.required_assumptions=[
 "Root confirms the existing same branch exactly equals df915 before one nonforce expected-head update; no reseed/deletion/force/new branch.",
 "Genuinely new authority explicitly closes olda327 and failed52493903975 with zero native requests, retaining cumulative2ZIP1LOG.",
 "Original privacy/path/CRC/source/time/capacity validation, all22 fixtures and exclusive claim ordering remain unchanged.",
 "The previous terminal failure remains immutable; no native or cache eligibility follows from collector or fixture results."
];
race.cases=[
 {case:"previous claim wins before admission",result:"Any head other than df915 blocks Root activation. No reset, reseed or overwrite is authorized."},
 {case:"old delayed df915 event after corrective update",result:"The old collector initial remote-head check cannot match its GITHUB_SHA once the branch is the new child. It fails before claim or originals."},
 {case:"old claim races corrective update",result:"Both are distinct children of df915; only one can advance the same ref nonforce. A winning old claim blocks activation; a winning corrective update blocks the old claim."},
 {case:"duplicate corrective events",result:"Initial/prepush expected-head checks and the atomic nonforce claim permit at most one durable claimant before any metadata or ZIP."},
 {case:"race after final prepush check",result:"Sibling claims cannot both fast-forward the same branch; the loser throws before durable_claim returns."},
 {case:"seed, prior update, claim or DATA event",result:"Corrective workflow requires created=false, beforedf915 and exact new after/sole-parent/six-leaf shape. Seed creation, old before682d, claim or DATA events do not satisfy it."}
];
race.closed_failed_attempt=failed;
race.qualification="Static protocol proof only. Existing22 fixture names and all publication mechanisms remain selected; the single test08 expected-parent SHA follows df915. Actual corrected fixtures and control/authority/custody are unbound.";
put("activation-race-proof.json",race);
let rc=pins(JSON.parse(old["rendering-contract.json"].text));
const workflow=current["source/original-evidence-custody.yml"].text;let rendered=workflow,forward=[];
for(const token of rc.tokens){if(rendered.split(token.token).length-1!==token.occurrences)throw Error("Terminal token cardinality "+token.token);for(let i=0;i<token.occurrences;i++){let at=rendered.indexOf(token.token);forward.push({at:H.utf8(rendered.slice(0,at)).length,old_text:token.token,new_text:token.value});rendered=rendered.slice(0,at)+token.value+rendered.slice(at+token.token.length);}}
if(rendered!==current["derived/exact-terminal-workflow.yml"].text)throw Error("Exact terminal rendering differs");
rc.predecessor_rendering=old["rendering-contract.json"].identity;
rc.fixed_workflow=current["source/original-evidence-custody.yml"].identity;rc.expected_rendered_workflow=current["derived/exact-terminal-workflow.yml"].identity;
rc.helper_current=current["source/collect_native_zip.py"].identity;rc.tests_current=current["source/test_original_custody.py"].identity;
rc.complete_sequential_forward=forward;rc.complete_sequential_inverse=forward.slice().reverse().map(s=>({at:s.at,old_text:s.new_text,new_text:s.old_text}));
rc.activation_contract=activation;
rc.required_before_activation=[
 "Current independent SOURCE acceptance and genuinely new Root SOURCE/INPUT/authority; explicitly close failed52493903975 and olda327.",
 "Exact current branch headdf915, current29/31 leases/time/expiry; one nonforce expected-head update, no reseed/delete/reset/force/new branch.",
 "Six100644 leaves/four directories/soledf915 parent, full independent actual readback.",
 "Actual enabled request passes real bind_input preflight; complete corrected22 fixture run then succeeds before every claim/original path.",
 "Same exact native target/archive/failure and closed prior1ZIP1LOG; only one unused supplemental ZIP/zero LOG remains."
];rc.closed_failed_attempt=failed;
put("rendering-contract.json",rc);
let contract=pins(JSON.parse(old["contract.json"].text));
contract.author_task="/root/prior_migration_review";
contract.historical_predecessor_context=contract.current_predecessor;
contract.current_predecessor={SOURCE:refs.source,Root_SOURCE:refs.source_review,ACTUAL:refs.actual_review,failed_controller:parent,failed_grant:refs.closed_grant,failure:refs.failure};
contract.parent={commit:parent,status:"Existing failed controller is the exact sole parent and expected pre-update head. No seed or branch creation is authorized."};
contract.activation_contract=activation;contract.activation_exclusion=current["activation-race-proof.json"].identity;
contract.sources=pins(contract.sources);contract.rendering=current["rendering-contract.json"].identity;
contract.helper_delta="One global PARENT SHA only; every existing function/class body, collection/claim/publication/validation guard and numerical limit stays literal.";
contract.tests_delta="One expected-parent SHA in test08 only, expressly authorized by Root; all22 names/assertions/limits and21 other method bodies stay literal.";
contract.workflow_delta="Same branch, before/control-parentdf915; lowercase prior role; isolated no-bytecode real bind_input preflight before22 fixtures and all claim/network paths. All other guards, capture/publication actions and resource bounds remain literal.";
contract.closed_failed_attempt=failed;
contract.original_budget.closed_failed_supplemental_attempt=failed;contract.original_budget.new_authority_required_after_failed_attempt=true;
put("contract.json",contract);
let recipe=pins(JSON.parse(old["instantiation-recipe.json"].text));
recipe.author_task="/root/prior_migration_review";recipe.historical_predecessor_context=recipe.current_predecessor;recipe.current_predecessor=contract.current_predecessor;
recipe.required_parent=parent;recipe.tree_requirement="Exactly six regular100644 leaves and four directories; sole existingdf915 parent. Root verifies the same branch's exact existing head, then one nonforce expecteddf915-to-reviewedchild update. No reseed/new branch.";
recipe.activation_contract=activation;recipe.activation_exclusion=current["activation-race-proof.json"].identity;recipe.rendering=current["rendering-contract.json"].identity;recipe.contract=current["contract.json"].identity;
recipe.binding_order=[
 "Read the complete accepted predecessor e03d, prior actualdf915 and preserved failed-run e8fb/c817 evidence. Prior native1ZIP1LOG and failed supplementala327 remain closed.",
 "Select only this exact current helper/tests/template/terminal workflow and lowercased three-descriptor INPUT. All original target identity triples,21 outcomes and capacities remain literal.",
 "Root issues a genuinely new finite grant explicitly closing failed52493903975/1/job162398673841 with0ZIP0LOG0metadata. At most one unused supplemental ZIP/zero LOG; cumulative ceiling2ZIP1LOG. No authority reference is issued by SOURCE.",
 "Bind the same-access opaque capability enabledtrue with this new grant reference, exact one-day retention and expiry. All no-Git/no-native flags remain literal.",
 "Use unchanged runtime encode to compute actual complete INPUT. Fill current Root SOURCE_CONTROL evidence with current review, exact closed-failure records and the new grant; bind INPUT/helper/tests/workflow identities.",
 "Fill only existing null/disabled request and control-manifest slots. Preserve exact lowercased role, df915 parent and current source identities.",
 "Materialize six100644 leaves/four directories with soleparentdf915; independently read all complete actual bodies/nodes/commit and full template inverses.",
 "Root freshly checks same branch headdf915, current leases/time/expiry/newgrant. Perform one nonforce expecteddf915-to-reviewedchild update, no seed/deletion/force/new branch or blind retry.",
 "Workflow verifies source/hash/AST/request, loads the exact helper with -I -B and calls bind_input on the actual enabled request. Check complete input/branch/parent/INPUT identity before22 fixtures.",
 "Require all22 original fixture methods under unchanged45s+5s. Their only changed body literal is test08's expected current parent SHA.",
 "Unchanged runtime gates and exclusive durable claim precede all3metadata GETs and the sole supplemental ZIP/delivery followup. Any other head or failed preflight blocks acquisition.",
 "Retain complete original ZIP/member inventory and failure evidence under unchanged caps/privacy/CRC/path checks; opaque backup retains same-access/no-Git/no-native scope.",
 "Independent DATA/provider closure remains required. True failed FULL/skippedaudits are preserved; no donor eligibility, native acceptance or authority is inferred."
];
recipe.pending_control_fields=[
 "Genuinely new Root SOURCE/INPUT acceptance and authority explicitly closing failed52493903975/olda327.",
 "New same-access opaque capability/reference; exact actual INPUT and filled control identities.",
 "Actual controller/tree and independent ACTUAL acceptance on same branch/soledf915.",
 "Fresh Root exact-head/time/lease/newgrant admission.",
 "Actual request bind_input preflight and corrected22 fixture run.",
 "Original archive/member/profile/DATA/ordinary-provider closure."
];
recipe.closed_failed_attempt=failed;recipe.extended_Python_methods=["test_08_exact_repository_original_and_publication_scope"];recipe.unchanged_Python_methods=21;recipe.new_Python_methods=0;
put("instantiation-recipe.json",recipe);
let manifest=pins(JSON.parse(old["source-manifest.json"].text));
manifest.author_task="/root/prior_migration_review";manifest.historical_predecessor_context=manifest.current_predecessor;manifest.current_predecessor=contract.current_predecessor;
manifest.required_parent=parent;manifest.activation_exclusion=current["activation-race-proof.json"].identity;manifest.rendering=current["rendering-contract.json"].identity;manifest.contract=current["contract.json"].identity;manifest.recipe=current["instantiation-recipe.json"].identity;
manifest.source_change_scope={global_helper_change:"PARENT682d→df915 only",all_production_function_bodies:"LITERAL",changed_fixture_method:"test_08_exact_repository_original_and_publication_scope",fixture_change:"One expected-parent SHA",Python_methods:22,unchanged_methods:21,new_methods:0,workflow_change:"Expected-headdf915/lowercase role/real actual-request bind_input preflight",all_original_target_identity_triples:"LITERAL",numerical_resource_limits:"LITERAL",collection_claim_publication_bodies:"LITERAL"};
manifest.closed_failed_attempt=failed;manifest.original_budget.closed_failed_supplemental_attempt=failed;manifest.original_budget.new_authority_required_after_failed_attempt=true;
put("source-manifest.json",manifest);
return {schema:"p196.supplemental-preclaim-repair.complete-build.v1",records:current,pairs,activation,closed_failed_attempt:failed,terminal_forward:forward,terminal_inverse:forward.slice().reverse().map(s=>({at:s.at,old_text:s.new_text,new_text:s.old_text}))};
};