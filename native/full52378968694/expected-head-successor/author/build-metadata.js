
const clone=v=>JSON.parse(JSON.stringify(v));
const {canonical}=new Function("H",load("collector-update:source:record:author/whole-pair.js").text)(H);
const old=path=>load("collector-update:source:record:"+path);
const cur=path=>load("collector-update:current:"+path);
const save=(path,value)=>{const text=typeof value==="string"?value:canonical(value); const r={identity:H.pin(text),text};store("collector-update:current:"+path,r);return r.identity;};
const source=load("collector-update:source:parsed"),binding=load("collector-update:binding:parsed");
const parent="967017e7d603d287f13bd6fe2b1be6b1aba20c4b";
const branch=load("collector-update:no-dispatch:parsed").subject.branch;
const predecessor={
 SOURCE:load("collector-update:source").identity,
 independent_SOURCE:load("collector-update:source-peer").identity,
 Root_actual:load("collector-update:Root-actual").identity,
 independent_actual:load("collector-update:actual-peer").identity,
 exact_actual_binding:load("collector-update:binding").identity,
 first_create_activation:load("collector-update:no-dispatch:parsed").activation_intent.identity,
 no_dispatch_observation:load("collector-update:no-dispatch").identity,
 old_controller:parent,
 qualification:"All predecessor controls, first-create activation, provider observations and original outcomes are immutable history. The old permission is not relabeled as an update permission; the new grant and actual controller remain null. No original acquisition is inferred from a create-ref success or an absent observed run."
};
const activation={
 event:"push",created:false,deleted:false,forced:false,
 before:parent,after:"exact actual collector GITHUB_SHA",run_attempt:1,
 repository:"taco-jpg/p196-algorithm",branch,ref:"refs/heads/"+branch,
 sole_parent:parent,control_leaf_count:6,
 Root_admission:"Freshly require this exact existing ref to equal967017, genuine current26/28 leases and time/source/INPUT/authority acceptance. Make one nonforce update to the independently reviewed sole967 child. Any changed head, claim or DATA aborts admission; no deletion, recreation, force update or blind retry.",
 runtime_admission:"Workflow and helper both require the exact update event. Helper independently verifies actual sole parent, six-leaf tree, checkout SHA and initial remote head. Existing claim publication has two exact-head checks, one nonforce atomic push and exact remote readback before acquisition.",
 original_budget_scope:"The old and new activation routes share the same one-ZIP/zero-LOG budget and the same existing branch. The reviewed branch-claim exclusion prevents both routes from reaching original acquisition."
};
const terminal=JSON.parse(binding.input.complete_utf8);
const tokens={};
for(const span of binding.workflow_correspondence.spans){
 if(tokens[span.token]!==undefined&&tokens[span.token]!==span.inserted_utf8)throw Error("render value mismatch");
 tokens[span.token]=span.inserted_utf8;
}
let renderedOld=old("source/original-evidence-custody.yml").text;
let renderedNew=cur("source/original-evidence-custody.yml").text;
for(const [token,value]of Object.entries(tokens)){
 renderedOld=renderedOld.split(token).join(value);renderedNew=renderedNew.split(token).join(value);
}
if(renderedOld!==load("collector-update:old-workflow").text||
   renderedNew!==cur("derived/exact-terminal-workflow.yml").text)throw Error("terminal rendering does not commute");
const race={
 schema:"p196.collector-expected-head.shared-claim-exclusion.v1",
 status:"SOURCE_ONLY_PROTOCOL_AND_OWNED_FIXTURE_PLAN",
 branch,old_controller:parent,new_controller:null,new_controller_sole_parent:parent,
 unchanged_production_methods:["Collector.remote_head","Collector.publish_commit","Collector.durable_claim","Collector.fresh_metadata","Collector.download_original","main"],
 cases:[
 {case:"old claim wins",old_claim_parent:parent,new_controller_parent:parent,result:"The distinct old claim and new control are siblings. Root's required exact-head preflight rejects the changed ref; even if that read raced, a nonforce update cannot move the old claim to its sibling new control. Root stops and preserves old custody."},
 {case:"Root update wins before delayed old validation or claim",result:"The old execution observes a remote head different from its967017 checkout and stops at INITIAL_EXACT_BRANCH_HEAD or REMOTE_EXPECTED_HEAD_CHANGED, before acquisition."},
 {case:"Root update wins after the old final prepush read",result:"The old claim still has sole parent967017 and is a sibling of the new control. Its unchanged nonforce atomic push fails; publish_commit does not return and durable_claim cannot set self.claim. main cannot reach fresh_metadata/download_original."},
 {case:"new route wins and publishes its own claim",result:"Only a claim child of the exact new controller can publish. The succeeding claim/data pushes have before values different from967017, so the new workflow event guard rejects their reactivation."}
 ],
 preserved_order:["validate_inputs","durable_claim","fresh_metadata","download_original"],
 required_assumptions:["Both routes use the exact same existing branch.","Root and runtime publications remain nonforce; Root never deletes or recreates the branch.","The new control has exactly one parent967017 and exactly six leaves; an old claim adds retained/request-1/intent.json, so the two candidate commits are distinct.","Any ambiguous update outcome is resolved through exact immutable/ref readback before any further decision; no repeated activation is implied."],
 qualification:"Protocol exclusion is a source property, not a claim that any runtime, original GET or successful test occurred. Fake-Git fixture counters are synthetic only.",
 actual:{new_controller:null,Root_authority:null,activation:null,Python22:null,old_claim:null,new_claim:null,original_acquisition:null,DATA:null}
};
const racePin=save("activation-race-proof.json",race);
let request=JSON.parse(old("templates/request.json").text); request.control_parent=parent;
save("templates/request.json",request);
let review=JSON.parse(old("templates/Root-review.json").text);
review.subject.source=cur("source/collect_native_zip.py").identity;
review.subject.tests=cur("source/test_original_custody.py").identity;
review.subject.workflow=cur("source/original-evidence-custody.yml").identity;
review.qualification="Inactive Root-only SOURCE_CONTROL for the exact failed FULL52378968694/1/job162014234564 and artifact18103984997. Same branch expected-head update only: created=false, before967017, sole967017 parent, current assembly26/transport28. Root must bind genuine fresh authority, complete INPUT and exact rendered workflow. Old first-create controls remain historical. Custody never grants FULL/native/replay success.";
save("templates/Root-review.json",review);
let control=JSON.parse(old("templates/control-manifest.json").text);
control.files[".github/workflows/original-evidence-custody.yml"]=cur("source/original-evidence-custody.yml").identity;
control.files["controls/collect_native_zip.py"]=cur("source/collect_native_zip.py").identity;
control.files["controls/test_original_custody.py"]=cur("source/test_original_custody.py").identity;
control.qualification="Inactive six-leaf template. Root renders exactly the eight already-observed terminal token values, replacing only this workflow descriptor and the genuine SOURCE_CONTROL subject with the exact rendered identity. Root alone binds actual review/request identities and activation. All22 names and prior archive assertions remain; test08 adds exact update/parent/race checks, and21 other methods remain literal. All22 must actually pass under unchanged45s+5s before acquisition.";
save("templates/control-manifest.json",control);
let rendering=JSON.parse(old("rendering-contract.json").text);
rendering.fixed_workflow=cur("source/original-evidence-custody.yml").identity;
delete rendering.helper_unchanged;delete rendering.tests_unchanged;
rendering.helper_current=cur("source/collect_native_zip.py").identity;
rendering.tests_current=cur("source/test_original_custody.py").identity;
rendering.predecessor=predecessor;
rendering.activation_contract=activation;
rendering.selected_terminal_token_values=tokens;
rendering.selected_terminal_predecessor_INPUT=binding.input.identity;
rendering.expected_rendered_workflow=cur("derived/exact-terminal-workflow.yml").identity;
rendering.qualification="Expected rendered workflow is a computed and hosted source body only, not an actual new controller. The eight terminal substitutions are byte-exact to accepted efdb history. Run/job failure, all20 step conclusions, artifact digest and expiry remain literal. A genuinely new Root authorization/opaque reference must bind the successor; no old authority is transplanted.";
rendering.required_before_render.push("Bind only the exact observed eight token values and current shared-branch expected-head contract; fresh Root admission must still observe967017 and no competing published claim.");
save("rendering-contract.json",rendering);
let contract=JSON.parse(old("contract.json").text);
contract.author_task="/root/prior_migration_review";
contract.status="SOURCE_ONLY_EXPECTED_HEAD_UPDATE_PENDING_NEW_CONTROLS";
contract.current_predecessor=predecessor;
contract.parent={commit:parent,status:"Required exact sole parent for the proposed successor; no new controller created"};
contract.activation_contract=activation;
contract.activation_exclusion=racePin;
contract.sources={helper:cur("source/collect_native_zip.py").identity,tests:cur("source/test_original_custody.py").identity,workflow:cur("source/original-evidence-custody.yml").identity};
contract.expected_rendered_workflow=cur("derived/exact-terminal-workflow.yml").identity;
contract.rendering=cur("rendering-contract.json").identity;
contract.helper_delta="Only PARENT682d to967017, createdTrue toFalse, exact before==PARENT and the truthful expected-update rejection label. Only validate_inputs changes; all other production function bodies and claim-before-original ordering stay literal.";
contract.tests_delta="All22 method names/count and all prior assertions remain. Test08 extends with actual extracted update/sole-parent predicates, three owned fake-Git races executing the unchanged publish_commit body, and exact main acquisition ordering;21 other methods remain literal. No Python execution is claimed.";
contract.workflow_delta="Only created=true tofalse with exact before967017 in the job predicate, plus the strict request.control_parent assertion from682d to967017. Both workflow gates now agree with helper PARENT and the exact sole-parent contract. This commutes exactly with the eight already-accepted terminal substitutions; all other bytes, including current26/28 and actual failed native outcome, remain literal.";
contract.original={...contract.original,artifact:clone(terminal.artifact),run_conclusion:terminal.run_conclusion,job_conclusion:terminal.job_conclusion,expected_steps:clone(terminal.expected_steps),original_expires_at:terminal.opaque_original_backup.original_expires_at,actual_terminal_metadata:{source:"accepted immutable prior binding, not a new original request",binding:predecessor.exact_actual_binding,input:binding.input.identity}};
contract.original_budget={...contract.original_budget,current_authority_issued:false,scope:"One shared original ZIP request and zero LOG requests across old/new activation routes, enforced by unchanged exclusive durable branch claim; no reset or increase."};
save("contract.json",contract);
let recipe=JSON.parse(old("instantiation-recipe.json").text);
recipe.author_task="/root/prior_migration_review";
recipe.status="INACTIVE_EXPECTED_HEAD_UPDATE_RECIPE_REQUIRES_NEW_ROOT_CONTROLS";
recipe.current_predecessor=predecessor;
recipe.required_parent=parent;
recipe.proposed_exact_branch=branch;
recipe.activation_contract=activation;
recipe.activation_exclusion=racePin;
recipe.source=cur("source/collect_native_zip.py").identity;
recipe.tests=cur("source/test_original_custody.py").identity;
recipe.workflow=cur("source/original-evidence-custody.yml").identity;
recipe.expected_rendered_workflow=cur("derived/exact-terminal-workflow.yml").identity;
recipe.contract=cur("contract.json").identity;
recipe.rendering=cur("rendering-contract.json").identity;
recipe.new_Python_methods=0;recipe.unchanged_Python_methods=21;recipe.extended_Python_methods=["test_08_exact_repository_original_and_publication_scope"];
for(const path of ["templates/request.json","templates/Root-review.json","templates/control-manifest.json"])recipe.templates[path]=cur(path).identity;
recipe.binding_order[0]="Authenticate this exact successor SOURCE, complete whole predecessors/pairs and accepted no-dispatch history. Preserve the old first-created activation and authority literally; neither is a grant for this new update.";
recipe.binding_order[1]="Reuse only the already-accepted exact terminal native failure and complete artifact metadata from efdb. Bind run52378968694/attempt1/job162014234564/controller ebdd, artifact18103984997/1761015/SHA6a34d1a0..., all20 actual step outcomes and failure conclusions. Fresh expiry/identity checks remain mandatory; no different original or dropped failed/skipped step.";
recipe.binding_order[2]="Root freshly verifies current26/28 ownership and priorZIP0/LOG0 plus the exact existing branch head967017. A claim or DATA at that ref stops this route. Root issues a distinct one-ZIP/zero-LOG update-specific grant; total original budget is shared with the old route and never reset.";
recipe.binding_order[5]="Render exactly the eight recorded terminal token occurrences using the exact retained values in the rendering contract. Verify complete forward/inverse and exact expected rendered identity; only source event/parent gates changed. No arbitrary terminal rebinding or helper/test edit.";
recipe.binding_order[6]="Encode actual final INPUT with unchanged helper encode(). Root genuinely binds new helper/tests, exact rendered workflow and complete INPUT in SOURCE_CONTROL; use new authority/opaque references rather than copying old issued controls. All old originals/source statuses remain historical.";
recipe.binding_order[8]="Materialize only the six100644 leaves and four directories with sole parent967017. Independently read every whole leaf, raw node, commit and parent. Root freshly requires exact current ref967017, then makes one nonforce expected-head update to that reviewed child. Do not create/delete/recreate/force the branch or retry an ambiguous result.";
recipe.binding_order[9]="Require actual source/hash/AST/INPUT preflight and all22 names under45s+5s, including the extended update/parent/race fixture. Initial exact head, exclusive durable claim, both prepush checks, nonforce atomic push and remote readback remain literal and precede all3 metadata reads and the single original ZIP/signed delivery.";
recipe.tree_requirement="Exactly six leaves/four directories, one workflow, sole967017 parent. Same existing branch and exact before967017 afteractual-controller event. No canonical/native payload overlay or ref action by the author.";
recipe.required_original_scope={...recipe.required_original_scope,artifact_id:terminal.artifact.id,scope:"Unchanged one-shot budget shared with the old first-create route; source proof excludes concurrent original claims."};
recipe.pending_terminal_fields=[];
recipe.pending_control_fields=["genuine new Root source/input acceptance","genuine new finite authority and same-access opaque reference","actual controller/tree","fresh Root time/leases/exact-ref admission","actual22 tests","claim/ZIP/DATA/provider outcomes"];
save("instantiation-recipe.json",recipe);
let manifest=JSON.parse(old("source-manifest.json").text);
manifest.author_task="/root/prior_migration_review";
manifest.status="SOURCE_ONLY_EXACT_EXPECTED_HEAD_UPDATE_NO_NEW_AUTHORITY";
manifest.current_predecessor=predecessor;
manifest.required_parent=parent;manifest.required_branch=branch;
manifest.helper=cur("source/collect_native_zip.py").identity;
manifest.tests=cur("source/test_original_custody.py").identity;
manifest.workflow=cur("source/original-evidence-custody.yml").identity;
manifest.expected_rendered_workflow=cur("derived/exact-terminal-workflow.yml").identity;
manifest.contract=cur("contract.json").identity;
manifest.recipe=cur("instantiation-recipe.json").identity;
manifest.rendering=cur("rendering-contract.json").identity;
manifest.exact_original_artifact=clone(terminal.artifact);
manifest.observed_terminal_failure={run:terminal.run_conclusion,job:terminal.job_conclusion,source:binding.input.identity,qualification:"Prior accepted original provider metadata only; no new acquisition or native acceptance."};
manifest.activation_contract=activation;manifest.activation_exclusion=racePin;
for(const path of ["templates/request.json","templates/Root-review.json","templates/control-manifest.json"])manifest.templates[path]=cur(path).identity;
manifest.source_change_scope=[
 "Only exact collector parent and update event predicates change in production code; every original acquisition, claim/publication, archive/privacy/CRC/capacity/custody algorithm stays literal.",
 "Both workflow and helper require push/createdfalse/deletedfalse/forcedfalse/before967017/afterexactGITHUB_SHA/attempt1/samebranch, and helper verifies sole967017 actual parent.",
 "All22 fixture names and previous assertions remain; onlytest08 extends,21methods literal, actualPython pending under unchanged45s+5s.",
 "All current26/28 ownership, one sharedZIP/zeroLOG/no retry, source checks, six-leaf isolation and exact readbacks remain required.",
 "Original first-create activation, issued old controls and no-dispatch observations stay immutable history. New controller/authority/actualINPUT/runtime/DATA remain null."
];
save("source-manifest.json",manifest);
store("collector-update:metadata-paths",["activation-race-proof.json","templates/request.json","templates/Root-review.json","templates/control-manifest.json","rendering-contract.json","contract.json","instantiation-recipe.json","source-manifest.json"]);
return Object.fromEntries(load("collector-update:metadata-paths").map(p=>[p,cur(p).identity]));
