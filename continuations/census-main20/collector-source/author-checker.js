
const checks=[],check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});if(!pass)throw Object.assign(Error(name),{checks});};
const canon=v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])]));return x})(v));
const eq=(a,b)=>canon(a)===canon(b),pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const P=JSON.parse(I.predecessor.raw),PEER=JSON.parse(I.peer.raw),FAIL=JSON.parse(I.failure.raw),F=I.fixed,C=I.current.out;
const OLD=Object.fromEntries(P.records.map(r=>[r.path,{raw:r.complete_utf8,identity:r.identity}]));
for(const [name,r]of Object.entries({predecessor:I.predecessor,peer:I.peer,failure:I.failure,failed_workflow:I.failed_workflow}))check("complete context "+name,pinEq(H.pin(r.raw),r.identity));
for(const r of P.records)check("complete predecessor record "+r.path,pinEq(H.pin(r.complete_utf8),r.identity));
for(const [path,r]of Object.entries(C))check("complete current record "+path,pinEq(H.pin(r.raw),r.identity));
check("accepted predecessor exact",PEER.status==="PASS_FINITE_SOURCE_ONLY"&&pinEq(PEER.source_packet,I.predecessor.identity)&&pinEq(PEER.helper,C["source/collect_native_zip.py"].identity));
check("whole production helper unchanged",C["source/collect_native_zip.py"].raw===OLD["source/collect_native_zip.py"].raw);
check("whole22 suite unchanged",C["source/test_original_custody.py"].raw===OLD["source/test_original_custody.py"].raw);
const methods=C["source/test_original_custody.py"].raw.match(/^    def test[^\n]+/gm)||[];
check("twenty two mandatory methods retained",methods.length===22&&eq(methods,OLD["source/test_original_custody.py"].raw.match(/^    def test[^\n]+/gm)));
const oldwf=OLD["source/original-evidence-custody.yml"].raw,wf=C["source/original-evidence-custody.yml"].raw;
const suffix="      - name: Check synthetic custody regressions before original acquisition";
check("complete executable acquisition/testing/custody suffix exact",oldwf.slice(oldwf.indexOf(suffix))===wf.slice(wf.indexOf(suffix))&&oldwf.indexOf(suffix)>0);
let inv=wf;for(const x of I.current.workflow_changes.slice().reverse()){check("workflow after occurrence "+x.after,inv.split(x.after).length-1===x.occurrences);inv=inv.split(x.after).join(x.before);}
check("ten workflow target occurrences exact inverse",inv===oldwf&&I.current.workflow_changes.reduce((n,x)=>n+x.occurrences,0)===10);
for(const stale of ["52355539132","161933920911","18073744141","5e3e0ef6d34471617313d90fdc192cd71301b489","c3dcab446f502283520a113554b00525","a1f2f92be690b00dc89e5b0f8183ded3fc30636e6f25987dcb16dc9221d83d4f","2026-12-28T18:13:30Z","2027-01-04T18:13:30Z"])check("old operative selector absent "+stale,!wf.includes(stale));
const get=p=>JSON.parse(C[p].raw),oget=p=>JSON.parse(OLD[p].raw),input=get("templates/input.json"),request=get("templates/request.json"),opaque=get("templates/opaque-original-backup.json"),review=get("templates/Root-review.json"),control=get("templates/control-manifest.json"),contract=get("contract.json"),recipe=get("instantiation-recipe.json"),manifest=get("source-manifest.json");
const run=FAIL.run.doc,job=FAIL.jobs.structuredContent.jobs[0],artifact=FAIL.artifacts.doc.artifacts[0];
for(const [name,entry]of [["run",FAIL.run],["artifacts",FAIL.artifacts]]){const s=entry.raw.structuredContent.content??entry.raw.structuredContent.structuredContent?.content;check("provider raw parsed "+name,typeof s==="string"&&eq(JSON.parse(s),entry.doc));}
check("single actual completed failing job",FAIL.jobs.structuredContent.jobs.length===1&&run.status==="completed"&&run.conclusion==="failure"&&job.status==="completed"&&job.conclusion==="failure");
check("fixed run attempt controller candidate",run.id===52368406984&&run.run_attempt===1&&run.head_sha==="583907766fc39b380edf679e670d89d68b9b591b"&&run.head_commit.tree_id===F.controller_tree&&FAIL.candidate.commit===F.source_candidate&&FAIL.candidate.tree===F.source_tree);
check("fixed artifact complete metadata",artifact.id===18081561074&&artifact.size_in_bytes===19477&&artifact.digest==="sha256:"+F.artifact.sha256&&artifact.created_at==="2026-12-28T19:34:38Z"&&artifact.expires_at==="2027-01-04T19:34:37Z"&&!artifact.expired&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha);
check("no pending direct DATA assumed",FAIL.DATA_ref_absence.raw.isError===true&&FAIL.DATA_ref_absence.raw.structuredContent.error_code==="NOT_FOUND");
check("zero new originals in saved observation",FAIL.original_request_budget.zip_requests===0&&FAIL.original_request_budget.log_requests===0&&FAIL.original_request_budget.prior_run523555_closed===true);
check("complete new step outcomes",eq(input.expected_steps,job.steps.map(({name,conclusion})=>({name,conclusion})))&&input.expected_steps.length===10&&input.expected_steps[4].conclusion==="success"&&input.expected_steps[5].conclusion==="failure"&&input.expected_steps[6].conclusion==="failure");

for(const k of ["run_id","attempt","job_id","job_name","controller","head_branch","run_conclusion","job_conclusion","expected_steps","artifact","source_candidate","source_tree","prior_evidence"])check("current INPUT field "+k,eq(input[k],F[k]));
check("artifact exact provider tuple",eq(input.artifact,{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),created_at:artifact.created_at}));
check("request exact new INPUT",eq(request.input,input));
check("inactive request and capability",request.enabled===false&&request.authorization.reference===null&&request.independent_source_review===null&&input.opaque_original_backup===null&&opaque.enabled===false&&opaque.root_authorization_reference===null);
check("fresh current23/25 singleZIP request",request.authorization.assembly_fence===23&&request.authorization.current_fence===25&&request.authorization.current_executor==="301"&&request.authorization.original_zip_prior_acquisitions===0&&request.authorization.maximum_original_zip_acquisitions===1);
check("unchanged legacy exact request limits",eq(request.limits,oget("templates/request.json").limits)&&request.limits.expanded_bytes===33554432&&request.limits.member_bytes===16777216&&request.limits.entries===128&&request.limits.total_seconds===660&&request.limits.work_seconds===480);
check("exact derived fresh branch",request.branch===F.branch&&request.branch==="maintenance/subject-migration-evidence-custody-"+run.id+"-"+artifact.id+"-full-originals-control1"&&wf.split(F.branch).length-1===3);
check("accepted682d parent remains",request.control_parent==="682d49d01b369983335b0ed353319161e884b9f0"&&request.control_parent===recipe.required_parent&&manifest.required_parent===request.control_parent);
check("unchanged first-created attempt admission",wf.includes("github.event.created == true")&&wf.includes("github.event.deleted == false")&&wf.includes("github.event.forced == false")&&wf.includes("github.event.after == github.sha")&&wf.includes("github.run_attempt == 1")&&!wf.includes("github.event.created == false"));
check("opaque exact scope and expiry",opaque.original_run_id===run.id&&opaque.original_attempt===1&&opaque.original_artifact_id===artifact.id&&opaque.original_artifact_bytes===artifact.size_in_bytes&&opaque.original_artifact_sha256===input.artifact.sha256&&opaque.original_expires_at===artifact.expires_at&&opaque.retention_days===1&&opaque.git_export_authorized===false&&opaque.native_acceptance_authorized===false);
check("exact fixed workflow run tuple",wf.includes('== (52368406984, 1, 161977949418, "accounting")'));
for(const k of ["artifact","expected_steps","prior_evidence"]){const line=wf.split("\n").find(x=>x.trim().startsWith('assert subject["'+k+'"] == '));check("workflow exact "+k,!!line&&eq(JSON.parse(line.split(" == ")[1]),input[k]));}
for(const k of ["controller","head_branch","source_candidate","source_tree"])check("workflow exact source "+k,wf.includes('assert subject["'+k+'"] == "'+input[k]+'"'));
check("workflow exact expiry",wf.includes('opaque["original_expires_at"] == "'+opaque.original_expires_at+'"'));
check("prior evidence bound",input.prior_evidence.length===3&&input.prior_evidence.every(x=>x.bytes>0&&x.bytes<=2097152)&&pinEq(input.prior_evidence[0],I.failure.identity)&&pinEq(input.prior_evidence[1],FAIL.independent_actual)&&pinEq(input.prior_evidence[2],FAIL.actual_acceptance));
check("failed workflow authentic",pinEq(H.pin(I.failed_workflow.raw),FAIL.workflow)&&I.failed_workflow.raw.includes('> "$P196_PHASE_STREAMS/run.stdout" 2> "$P196_PHASE_STREAMS/run.stderr"')&&I.failed_workflow.raw.includes('> "$P196_PHASE_STREAMS/run.actual-exit.txt"'));
check("five expected controlled leaf slots",Object.keys(control.files).length===5&&control.files["controls/request.json"]===null&&control.files["controls/independent-source-review.json"]===null&&control.activation===null);
check("genuine SOURCE_CONTROL remains null",review.status===null&&review.actual_source_read===null&&review.evidence===null&&review.reviewer_task===null&&review.subject.input===null);
check("control exact executable pins",pinEq(control.files["controls/collect_native_zip.py"],C["source/collect_native_zip.py"].identity)&&pinEq(control.files["controls/test_original_custody.py"],C["source/test_original_custody.py"].identity)&&pinEq(control.files[".github/workflows/original-evidence-custody.yml"],C["source/original-evidence-custody.yml"].identity));
check("review exact executable pins",pinEq(review.subject.source,C["source/collect_native_zip.py"].identity)&&pinEq(review.subject.tests,C["source/test_original_custody.py"].identity)&&pinEq(review.subject.workflow,C["source/original-evidence-custody.yml"].identity));
for(const [path,r]of Object.entries(C).filter(([p])=>p.startsWith("templates/")))for(const [name,doc]of [["contract",contract.sources],["recipe",recipe],["manifest",manifest]])check(name+" template join "+path,pinEq(doc.templates[path],r.identity));
for(const [name,doc]of [["contract",contract.sources],["recipe",recipe],["manifest",manifest]]){check(name+" workflow exact",pinEq(doc.workflow,C["source/original-evidence-custody.yml"].identity));check(name+" tests exact",pinEq(doc.tests,C["source/test_original_custody.py"].identity));}
check("current contract recipe manifest joins",pinEq(recipe.contract,C["contract.json"].identity)&&pinEq(recipe.capacity_assessment,C["contract.json"].identity)&&pinEq(manifest.contract,C["contract.json"].identity)&&pinEq(manifest.recipe,C["instantiation-recipe.json"].identity));
check("new correspondence references",pinEq(recipe.source_correspondence,C["target-workflow-correspondence.json"].identity)&&pinEq(recipe.template_correspondence,C["target-template-correspondence.json"].identity));
check("current predecessor exact",pinEq(manifest.predecessor,I.predecessor.identity)&&pinEq(manifest.accepted_peer,I.peer.identity)&&pinEq(recipe.current_predecessor.source,I.predecessor.identity)&&pinEq(contract.current_predecessor.source,I.predecessor.identity));
const bounds={...contract.bounds};bounds.exact_compressed_bytes=19117;
check("all resource bounds unchanged",eq(bounds,oget("contract.json").bounds)&&contract.bounds.exact_compressed_bytes===19477&&eq(recipe.unchanged_bounds,oget("instantiation-recipe.json").unchanged_bounds)&&eq(recipe.capacity_profiles,oget("instantiation-recipe.json").capacity_profiles)&&eq(manifest.limits,oget("source-manifest.json").limits));
check("all original budgets unchanged",eq(contract.original_budget,oget("contract.json").original_budget)&&contract.original_budget.ZIP_max===1&&contract.original_budget.LOG_max===0&&contract.original_budget.current_authority_issued===false);
check("all current actuals null",Object.values(contract.actual).every(x=>x===null)&&eq(contract.actual,manifest.actual)&&Object.entries(recipe).filter(([k])=>k.startsWith("actual_")).every(([,v])=>v===null));
check("parent and six leaf layout exact",eq(recipe.exact_control_files,oget("instantiation-recipe.json").exact_control_files)&&recipe.exact_control_files.length===6&&recipe.modes==="100644"&&eq(contract.parent,oget("contract.json").parent));
check("all old historical reuse literal",eq(contract.accepted_reuse,oget("contract.json").accepted_reuse)&&eq(recipe.historical_preservation,oget("instantiation-recipe.json").historical_preservation));
check("new error domain is declared stream only",contract.failure_resolution.wanted_sources.length===9&&contract.failure_resolution.wanted_sources[0]==="run.stderr"&&contract.original.provider_step_observation.exact_error_streams===null&&eq(contract.original.provider_step_observation.complete_step_outcomes,input.expected_steps));

const COR=I.correspondence;
check("nine complete target and dependent pairs",COR.pairs.length===9&&COR.pair_count===9);
let total=0;
for(const p of COR.pairs){
 check("pair before exact "+p.path,pinEq(H.pin(p.before.complete_utf8),p.before.identity)&&p.before.complete_utf8===OLD[p.path].raw);
 check("pair after exact "+p.path,pinEq(H.pin(p.after.complete_utf8),p.after.identity)&&p.after.complete_utf8===C[p.path].raw);
 const apply=(s,spans)=>{for(const z of spans.slice().reverse()){check("span removed bytes "+p.path,s.slice(z.before_offset_utf8,z.before_offset_utf8+z.removed_bytes)===z.removed_utf8&&H.utf8(z.removed_utf8).length===z.removed_bytes&&H.utf8(z.inserted_utf8).length===z.inserted_bytes);s=s.slice(0,z.before_offset_utf8)+z.inserted_utf8+s.slice(z.before_offset_utf8+z.removed_bytes);}return s;};
 check("pair full forward "+p.path,apply(p.before.complete_utf8,p.forward.spans)===p.after.complete_utf8);
 check("pair full inverse "+p.path,apply(p.after.complete_utf8,p.inverse.spans)===p.before.complete_utf8);
 check("pair span symmetry "+p.path,p.span_count===p.forward.spans.length&&p.span_count===p.inverse.spans.length);
 total+=p.span_count;
}
check("ninety eight complete spans",total===98&&COR.forward_span_count===98&&COR.inverse_span_count===98);
const models=[],fixture={input:JSON.parse(JSON.stringify(input)),branch:F.branch,expiry:F.expires_at};
function admitFixedSubject(x){
 return x.branch===F.branch&&x.expiry===F.expires_at&&["run_id","attempt","job_id","job_name","controller","head_branch","run_conclusion","job_conclusion","expected_steps","artifact","source_candidate","source_tree","prior_evidence"].every(k=>eq(x.input[k],F[k]));
}
const model=(name,mutate,expected)=>{const x=JSON.parse(JSON.stringify(fixture));mutate(x);const actual=admitFixedSubject(x);models.push({name,pass:actual===expected,expected,actual,qualification:"Source-level JS model of fixed workflow literal subject equalities only; no Python, grant, original request or executed collector."});check("qualified fixed selector model "+name,actual===expected);};
model("current exact subject",()=>{},true);
model("old complete INPUT",x=>{x.input=oget("templates/input.json");},false);
for(const [name,path,value]of [
 ["old run",["run_id"],52355539132],["second attempt",["attempt"],2],["old job",["job_id"],161933920911],
 ["old controller",["controller"],"5e3e0ef6d34471617313d90fdc192cd71301b489"],
 ["different requested source",["source_candidate"],"00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"],
 ["different requested tree",["source_tree"],"cf93856c95ce7cdbc468fee77003b0610adbdadd"],
 ["old producer branch",["head_branch"],oget("templates/input.json").head_branch],
 ["wrong job name",["job_name"],"other"],["wrong run conclusion",["run_conclusion"],"success"],["wrong job conclusion",["job_conclusion"],"success"],
 ["old artifact",["artifact","id"],18073744141],["old bytes",["artifact","bytes"],19117],["oversize bytes",["artifact","bytes"],8388609],
 ["different digest",["artifact","sha256"],"0".repeat(64)],["different created_at",["artifact","created_at"],"2026-12-28T19:34:37Z"],
 ["different artifact name",["artifact","name"],"other"],
 ["prepare result mismatch",["expected_steps",4,"conclusion"],"failure"],
 ["worker result mismatch",["expected_steps",5,"conclusion"],"skipped"],
 ["retention result mismatch",["expected_steps",6,"conclusion"],"success"],
 ["wrong prior evidence hash",["prior_evidence",0,"sha256"],"0".repeat(64)]
 ])model(name,x=>{let p=x.input;for(const k of path.slice(0,-1))p=p[k];p[path[path.length-1]]=value;},false);
model("old collector branch",x=>{x.branch=oget("templates/request.json").branch;},false);
model("expiry rounded to created_at",x=>{x.expiry="2027-01-04T19:34:38Z";},false);
return{schema:"p196.preparation-second-failure.target-only.author-checks.v1",status:"PASS_STATIC_SOURCE_ONLY_NOT_APPROVAL",checks,check_count:checks.length,failures:0,models,model_count:models.length,whole_pairs:9,forward_spans:98,inverse_spans:98,helper_functions:"33 byte-exact accepted declarations; whole helper equality proven",synthetic22_methods:methods,actual_Python:0,actual_original_requests:0,actual_control_issuance:0,actual_ref_mutations:0,actual_worker_reruns:0,actual_member_inventory:null,actual_worker_error:null};
