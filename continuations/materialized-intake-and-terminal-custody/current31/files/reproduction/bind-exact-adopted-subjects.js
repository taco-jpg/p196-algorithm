/* Pure deterministic source-only packager. Caller must supply the exact externally authenticated Root selection and complete adopted records. It never issues controls or accepts a caller count. */
const FROZEN = {
  "draft": {
    "bytes": 765610,
    "sha256": "1bd5a63ff6b4581a2363a3625949337b9e102e7408dcbfdf089488bf93f55434",
    "git_blob": "dcec5a29ce6643e416cbe2662311d035e91d9293"
  },
  "index": {
    "bytes": 12638,
    "sha256": "b7c93b31a15e1045550df49e2393669bd5c250268a3dded7e0b61a74548b5c9b",
    "git_blob": "b8a370ad542bf2f526afbd786b59d2411c1d19f5"
  },
  "mechanism_Root_review": {
    "bytes": 23426,
    "sha256": "9ff727c242b4630c2bf0ab20f9f7b1798fedd719e42c0b7f23670229f8ff6722",
    "git_blob": "4d0a332a3ab7fd89ef9bf9dde16078f442c65a4e"
  },
  "current_Final11_SOURCE": {
    "bytes": 1630119,
    "sha256": "7b4ce56079cb322bac3605ae23fd289a0b7c4871a0ac90789bce4827094bfc07",
    "git_blob": "a1606aefa17bf75367d97b2c920b36807df579fa"
  },
  "current_Final11_Root_review": {
    "bytes": 7862,
    "sha256": "7d156c573a6f29749d5ccf056a00d3f6ba8d3d05260c0d60616d3e0c7d7223d1",
    "git_blob": "ad80057f77e530b19b87d230e88a75e3786b5d4f"
  },
  "runner": {
    "bytes": 39056,
    "sha256": "2beba00f87865b82c809be105eaf3e5f0a178fa7e596f94f6102f088518795a9",
    "git_blob": "cd046f3b8f106369a649fa9f0e22668af9cee7fa"
  },
  "publisher": {
    "bytes": 16980,
    "sha256": "cf9d46d54b33040aca9b7fa899784d0e27177a089a1030f88b127cc92f8cea26",
    "git_blob": "08514bad208bc54733d38418b9c57d4929d69cbc"
  },
  "known_static_subjects": [
    {
      "path": "source-tests/test_final11_fresh_scope.py",
      "mode": "100644",
      "identity": {
        "bytes": 34182,
        "sha256": "f7c3d37cc7d978274a791c1098efce011a7e23ef5c32f66382f8b9d9d31e7e33",
        "git_blob": "f047ce3fa3319d0909990275da4296c76ca8ad09"
      }
    },
    {
      "path": "source-tests/test_final11_progress_admission.py",
      "mode": "100644",
      "identity": {
        "bytes": 24708,
        "sha256": "92d366b3262d06196727983aae9ee8f51195bb94b39d654d54e1482c947e762f",
        "git_blob": "af09754a866662717b8fca60b7bad9979fcf46ce"
      }
    },
    {
      "path": "source-tests/references/final11-before.py",
      "mode": "100644",
      "identity": {
        "bytes": 162653,
        "sha256": "27eb0615730384e5a499804e99e89e06a0a8be6a8fc84d9864b441e76f4a6a08",
        "git_blob": "12408e68b743c31a7ad43954effbf8b2623d8dce"
      }
    },
    {
      "path": "source-tests/references/progress-consumer.py",
      "mode": "100644",
      "identity": {
        "bytes": 209752,
        "sha256": "61ca5434be6b3b67c31f4a72636c1e3021619bba2275baadd681e5bbe752fe3c",
        "git_blob": "b776a52658b2bde8424fa8ea229f0fb2b60bb65f"
      }
    },
    {
      "path": "source-tests/progress-inputs/package/binding-template.json",
      "mode": "100644",
      "identity": {
        "bytes": 9160,
        "sha256": "9830caca570b4762f62df6f5e4e6b7f048108674c3c3047d0176a70145f2549d",
        "git_blob": "1c1a26c96d2e5655387be596ebd699773e1c9171"
      }
    },
    {
      "path": "source-tests/progress-inputs/package/role-interface.json",
      "mode": "100644",
      "identity": {
        "bytes": 11786,
        "sha256": "22ce6e377fcfb81844238a731950a5698f26d37492ac1fdcc3ca927c5ffeaf36",
        "git_blob": "fd05d0a8a4c64710610bd73f9d07145150d711b3"
      }
    },
    {
      "path": "source-tests/progress-inputs/package/donor.json",
      "mode": "100644",
      "identity": {
        "bytes": 4969,
        "sha256": "752df486723757acb97d1c7576cb5fa6d999c3d554da19bca6ed60a44ecc5a45",
        "git_blob": "183783d09d3651fca9040f505657b2f1bbd27c19"
      }
    },
    {
      "path": "source-tests/progress-inputs/before/binding-template.json",
      "mode": "100644",
      "identity": {
        "bytes": 3696,
        "sha256": "a1bb6c48b98ec18600f8628e5e94029e2259e34c1682a3e58ef529c80983c427",
        "git_blob": "dedb35f3c8d38b5f7a0e518670e04059807c430b"
      }
    }
  ],
  "afterimage_paths": [
    "contracts/binding-recipe.json",
    "core/controls/final11-plan.json",
    "core/controls/final11.py",
    "core/controls/run_maintenance.py",
    "core/controls/run_phase.py",
    "core/source-manifest.json",
    "core/templates/invocation.json",
    "core/templates/machine_binding.json",
    "core/templates/native_input_review.json",
    "core/templates/request.json",
    "core/templates/root_seed.json",
    "core/templates/source_review.json",
    "host/contracts/checkpoint-setup-contract.json",
    "host/contracts/runtime-contract.json",
    "host/controller/SOURCE.json",
    "host/source/host_final11.py",
    "host/templates/authorization.json",
    "host/templates/hosted-source-review.json",
    "host/templates/materialization.json",
    "host/templates/native-input-review.json",
    "host/workflow/final-eleven-gates.yml",
    "source-tests/test_final11_fresh_scope.py"
  ],
  "current_inert_plan": {
    "bytes": 92884,
    "sha256": "4343f60cc57a79612709c1d0a5152fbdc7db98f0502f5ebffcd4c2a398ac5cc2",
    "git_blob": "b86b2c21578a2d3b12b92273ec9ae5850ea7fe94"
  },
  "shared_helper": {
    "bytes": 3756,
    "sha256": "d1b0d08b16fed34efdd86d967cf4bbe063377f1c0e12fbc9d3bf5632a2a45598",
    "git_blob": "ac42f9caf569f86c77a9f1d7b4c84c4ec5967957"
  }
};
function validateBound31Inputs(H,draftText,currentSourceText,mechanismReviewText,input){
 const need=(ok,msg)=>{if(!ok)throw Error(msg)};
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const equal=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const validPin=p=>p&&equal(Object.keys(p).sort(),["bytes","git_blob","sha256"])&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256)&&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob);
 const samePin=(a,b)=>validPin(a)&&validPin(b)&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const py=(v,compact=false)=>(JSON.stringify(sort(v),null,compact?undefined:2)+"\n").replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const keys=(value,list,msg)=>need(value&&typeof value==="object"&&!Array.isArray(value)&&equal(Object.keys(value).sort(),list.slice().sort()),msg);
 const whole=(row,pin,label,cap=16777216)=>{keys(row,["identity","complete_utf8"],"Exact complete record fields "+label);need(typeof row.complete_utf8==="string"&&samePin(row.identity,pin)&&pin.bytes<=cap&&samePin(H.pin(row.complete_utf8),pin),"Whole Root-selected record "+label);return row.complete_utf8;};
 need(samePin(H.pin(draftText),FROZEN.draft),"Exact accepted inert31 DRAFT");
 need(samePin(H.pin(currentSourceText),FROZEN.current_Final11_SOURCE),"Exact current Final11 SOURCE");
 need(samePin(H.pin(mechanismReviewText),FROZEN.mechanism_Root_review),"Exact genuine Root mechanism review");
 const draft=JSON.parse(draftText),current=JSON.parse(currentSourceText),mechanismReview=JSON.parse(mechanismReviewText);
 need(mechanismReview.failed===0&&mechanismReview.passed===295,"Complete accepted inert mechanism checks");
 keys(input,["selection","records","afterimages"],"Only Root-supplied exact selection, complete records and22 afterimages; no count argument");
 const s=input.selection;
 keys(s,["schema","issuer","organizer_id","mechanism_DRAFT","mechanism_Root_review","bound_Final11_SOURCE","bound_Final11_review","discovery_DATA","Root_discovery_adoption","afterimages"],"Exact Root-supplied source selection fields");
 need(s.schema==="p196.final11-source-fixtures.exact-Root-selection.v1"&&s.issuer==="Root"&&s.organizer_id===301&&samePin(s.mechanism_DRAFT,FROZEN.draft)&&samePin(s.mechanism_Root_review,FROZEN.mechanism_Root_review),"Exact Root source selection context");
 const roleNames=["bound_Final11_SOURCE","bound_Final11_review","discovery_DATA","Root_discovery_adoption"];
 keys(input.records,roleNames,"Exactly four complete Root-selected source/DATA records");
 const records={};
 for(const role of roleNames){need(validPin(s[role]),"Unbound or invalid Root selector "+role);records[role]={identity:s[role],complete_utf8:whole(input.records[role],s[role],role)};}
 need(Array.isArray(s.afterimages)&&s.afterimages.length===22&&Array.isArray(input.afterimages)&&input.afterimages.length===22,"Complete22 afterimages required");
 const declared={};for(const row of s.afterimages){keys(row,["path","identity"],"Exact declared afterimage");need(typeof row.path==="string"&&FROZEN.afterimage_paths.includes(row.path)&&!Object.hasOwn(declared,row.path)&&validPin(row.identity),"Unique declared afterimage path/pin");declared[row.path]=row.identity;}
 need(equal(Object.keys(declared).sort(),FROZEN.afterimage_paths),"Exact current22 afterimage path domain");
 const after={};
 for(const row of input.afterimages){keys(row,["path","identity","complete_utf8"],"Exact complete afterimage fields");need(Object.hasOwn(declared,row.path)&&!Object.hasOwn(after,row.path),"No missing/unlisted/duplicate afterimage");const raw=whole({identity:row.identity,complete_utf8:row.complete_utf8},declared[row.path],row.path);after[row.path]={path:row.path,identity:row.identity,complete_utf8:raw};}
 need(equal(Object.keys(after).sort(),FROZEN.afterimage_paths),"Complete selected afterimage domain");
 const old=Object.fromEntries(current.records.filter(r=>r.path.startsWith("after/")).map(r=>[r.path.slice(6),r]));
 for(const path of FROZEN.afterimage_paths)need(old[path]&&samePin(H.pin(old[path].complete_utf8),old[path].identity),"Exact current predecessor "+path);
 const boundPacket=JSON.parse(records.bound_Final11_SOURCE.complete_utf8);
 need(boundPacket.schema==="p196.Final11.actual-discovery-bound.SOURCE.v1"&&samePin(boundPacket.predecessor,FROZEN.current_Final11_SOURCE)&&samePin(boundPacket.Root_discovery_adoption,s.Root_discovery_adoption)&&samePin(boundPacket.complete_original_discovery_intake,s.discovery_DATA),"Exact Root bound-SOURCE predecessor and actual DATA/adoption joins");
 need(Array.isArray(boundPacket.records)&&boundPacket.selected&&equal(Object.keys(boundPacket.selected).sort(),FROZEN.afterimage_paths),"Complete bound-source selected22 catalog");
 const embedded=boundPacket.records.filter(r=>r.path.startsWith("after/"));
 need(embedded.length===22&&new Set(embedded.map(r=>r.path)).size===22,"Exactly22 complete selected bound-source afterimages");
 for(const row of embedded){const path=row.path.slice(6);need(after[path]&&samePin(row.identity,after[path].identity)&&samePin(boundPacket.selected[path],row.identity)&&row.complete_utf8===after[path].complete_utf8,"Root-supplied afterimage equals whole selected SOURCE body "+path);}
 const planPath="core/controls/final11-plan.json",corePath="core/controls/final11.py",hostPath="host/source/host_final11.py";
 const plan=JSON.parse(after[planPath].complete_utf8),beforePlan=JSON.parse(old[planPath].complete_utf8);
 need(JSON.stringify(plan,null,2)+"\n"===after[planPath].complete_utf8,"Exact canonical bound plan encoding");
 const ids=plan.maintenance.ordered_test_ids,count=plan.maintenance.test_count,proof=plan.maintenance.actual_discovery;
 need(Number.isSafeInteger(count)&&count>0&&Array.isArray(ids)&&ids.length===count&&ids.every(x=>typeof x==="string"&&x.length>0)&&new Set(ids).size===count,"Only complete actual plan count and unique ordered IDs");
 const runtimeIDs=H.pin(py(ids)),originalIDs=H.pin(py(ids,true));
 need(samePin(plan.maintenance.ordered_test_ids_identity,runtimeIDs),"Complete runtime ordered-ID identity");
 const masked=JSON.parse(JSON.stringify(plan));
 for(const key of ["test_count","ordered_test_ids","ordered_test_ids_identity","actual_discovery"])masked.maintenance[key]=null;
 need(equal(masked,beforePlan),"Plan changes only the four accepted actual-discovery fields");
 need(equal(plan.native_evidence,beforePlan.native_evidence),"Every native field remains unchanged");
 keys(proof,["schema","source_cut","tools_tree","complete_tools_inventory","producer_manifest","records","ordered_ids","original_ordered_ids","observed_count","tests_executed_by_probe","historical_outcome"],"Exact bound actual discovery proof");
 const requirements=plan.maintenance.discovery_binding_requirements;
 need(proof.schema==="p196.final11.bound-actual-discovery.v1"&&proof.tools_tree===requirements.tools_tree&&proof.tools_tree===plan.python_tool_universe.tree&&samePin(proof.complete_tools_inventory,requirements.complete_tools_inventory)&&samePin(proof.producer_manifest,requirements.producer_manifest)&&samePin(proof.ordered_ids,runtimeIDs)&&samePin(proof.original_ordered_ids,originalIDs)&&Number.isSafeInteger(proof.observed_count)&&proof.observed_count===count&&proof.tests_executed_by_probe===0,"Complete genuine measurement scope and zero execution credit");
 keys(proof.source_cut,["commit","tree","tools_tree"],"Exact measured source cut");
 need(Object.values(proof.source_cut).every(x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x))&&proof.source_cut.tools_tree===proof.tools_tree,"Complete immutable measured source selectors");
 keys(proof.records,requirements.complete_DATA_records,"Every complete original/custody/Root-adoption pin");
 need(Object.values(proof.records).every(validPin),"Every exact discovery original is fully pinned");
 const adoption=JSON.parse(records.Root_discovery_adoption.complete_utf8);
 const historical={status:count===beforePlan.maintenance.historical_discovery_test_count?"passed":"failed",returncode:count===beforePlan.maintenance.historical_discovery_test_count?0:1,unchanged_prior_predicate_passed:count===beforePlan.maintenance.historical_discovery_test_count};
 need(beforePlan.maintenance.historical_discovery_test_count===968&&equal(proof.historical_outcome,historical),"Original968 predicate/true exit remains historical");
 need(adoption.schema==="p196.final11.actual-discovery.Root-adoption.v1"&&adoption.issuer==="Root"&&adoption.reviewer_task==="/root"&&adoption.status==="ACCEPTED_COMPLETE_DISCOVERY_ONLY"&&adoption.collected_count===count&&samePin(adoption.ordered_ids,originalIDs)&&equal(adoption.historical_outcome,historical)&&adoption.tests_executed===0&&adoption.canonical_test_acceptance===false&&adoption.native_acceptance===false,"Actual genuine Root discovery adoption; never generated acceptance");
 need(samePin(adoption.discovery_SOURCE,requirements.producer_SOURCE)&&samePin(adoption.producer_manifest,requirements.producer_manifest)&&samePin(adoption.complete_tools_inventory,requirements.complete_tools_inventory)&&["commit","tree","tools_tree"].every(k=>adoption.source_cut[k]===proof.source_cut[k]),"Exact original producer/source domain joins");
 const outputNames=requirements.complete_DATA_records.filter(n=>!["publication-custody.json","Root-adoption.json"].includes(n));
 keys(adoption.complete_outputs,outputNames,"Complete Root-adopted original output inventory");
 for(const n of outputNames)need(samePin(adoption.complete_outputs[n],proof.records[n]),"Adopted complete original identity "+n);
 need(samePin(adoption.custody,proof.records["publication-custody.json"])&&samePin(s.Root_discovery_adoption,proof.records["Root-adoption.json"]),"Complete custody and genuine adoption identity join");
 const intake=JSON.parse(records.discovery_DATA.complete_utf8);
 need(intake.schema==="p196.discovery.actual-output-intake.complete.v1"&&intake.issuer==="Root"&&Array.isArray(intake.records)&&intake.records.length===17&&samePin(adoption.complete_original_intake,s.discovery_DATA)&&intake.run_id===adoption.actual_run.id&&intake.attempt===adoption.actual_run.attempt&&adoption.actual_run.jobs.includes(intake.job_id),"Exact whole Root-adopted original intake");
 const ir={};for(const r of intake.records){need(typeof r.path==="string"&&!Object.hasOwn(ir,r.path)&&validPin(r.identity)&&typeof r.complete_utf8==="string"&&samePin(H.pin(r.complete_utf8),r.identity),"Complete unique original intake record");ir[r.path]=r;}
 need(equal(Object.keys(ir).sort(),["provider/run.json","provider/jobs.json","provider/terminal-job.log","actual/custody.json",...outputNames.map(n=>"actual/outputs/"+n)].sort()),"Exact original intake17 complete provider/output roles");
 for(const n of outputNames)need(samePin(ir["actual/outputs/"+n].identity,proof.records[n]),"Whole original output joins bound plan "+n);
 need(samePin(ir["actual/custody.json"].identity,adoption.custody),"Whole original publication custody joins adoption");
 const pinText=x=>JSON.stringify({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const replaceOnce=(raw,a,b,label)=>{need(raw.split(a).length===2,"Exact sole source-pin preimage "+label);return raw.replace(a,b);};
 need(after[corePath].complete_utf8===replaceOnce(old[corePath].complete_utf8,pinText(old[planPath].identity),pinText(after[planPath].identity),"core plan"),"Bound core differs only by exact plan pin");
 let expectedHost=replaceOnce(old[hostPath].complete_utf8,pinText(old[planPath].identity),pinText(after[planPath].identity),"host plan");
 expectedHost=replaceOnce(expectedHost,pinText(old[corePath].identity),pinText(after[corePath].identity),"host core");
 need(after[hostPath].complete_utf8===expectedHost,"Bound host differs only by exact plan/core pins");
 const by=Object.fromEntries(draft.records.map(r=>[r.path,r]));
 for(const r of draft.records)need(samePin(H.pin(r.complete_utf8),r.identity),"Whole accepted draft record "+r.path);
 const template=JSON.parse(by["templates/subjects.pending.json"].complete_utf8);
 for(const expected of FROZEN.known_static_subjects){
  const row=template.files.find(r=>r.path===expected.path);
  need(row&&samePin(row.identity,expected.identity)&&samePin(H.pin(row.complete_utf8),expected.identity),"Literal retained fixture/reference "+expected.path);
  if(Object.hasOwn(after,expected.path))need(after[expected.path].complete_utf8===row.complete_utf8&&samePin(after[expected.path].identity,row.identity),"Root afterimage retains exact fixture "+expected.path);
 }
 return {draft,current,by,selection:s,records,after,plan,proof,count,ids,runtimeIDs,originalIDs,adoption,historical};
}
function packageBound31(H,state){
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 const copy=x=>JSON.parse(JSON.stringify(x));
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const equal=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const ascii=s=>s.replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const canonical=x=>ascii(JSON.stringify(sort(x)))+"\n";
 const pretty=x=>JSON.stringify(x,null,2)+"\n";
 const record=(path,text)=>({path,identity:H.pin(text),complete_utf8:text});
 const doc=r=>JSON.parse(r.complete_utf8);
 const {by,after,selection:s,plan,proof,count,runtimeIDs,originalIDs}=state;
 const future=[ "core/controls/final11.py","host/source/host_final11.py","core/controls/final11-plan.json" ];
 const before={
  subjects:by["templates/subjects.pending.json"],
  manifest:by["templates/manifest.pending.json"],
  workflow:by["workflow/infrastructure-probe.pending.yml"],
  controls:by["templates/Root-controls.pending.json"],
  contract:by["contracts/runtime-contract.json"],
  recipe:by["reproduction/recipe.json"]
 };
 const bundle=doc(before.subjects);
 bundle.status="COMPLETE_ROOT_SELECTED_BOUND_SUBJECTS_SOURCE_ONLY";
 for(const path of future){
  const row=bundle.files.find(r=>r.path===path);
  need(row&&row.identity===null&&row.complete_utf8===null,"Exactly three absent predecessor subjects");
  row.identity=copy(after[path].identity);
  row.complete_utf8=after[path].complete_utf8;
 }
 need(bundle.files.length===11&&bundle.files.every(r=>r.mode==="100644"&&typeof r.complete_utf8==="string"&&equal(H.pin(r.complete_utf8),r.identity)&&r.identity.bytes<=1048576),"Every whole subject inside unchanged1MiB limit");
 for(const expected of FROZEN.known_static_subjects){
  const a=bundle.files.find(r=>r.path===expected.path),b=doc(before.subjects).files.find(r=>r.path===expected.path);
  need(equal(a,b),"Eight static subjects remain literal "+expected.path);
 }
 const subjects=record("controller/subjects.json",pretty(bundle));
 need(subjects.identity.bytes<=2097152,"Complete bundle inside unchanged2MiB");
 const m=doc(before.manifest);
 m.subjects=copy(subjects.identity);
 m.subject_files=bundle.files.map(({path,mode,identity})=>({path,mode,identity:copy(identity)}));
 const actualBindingIdentity=H.pin(canonical(proof));
 Object.assign(m.subject_selection,{
  actual_canonical_count:count,ordered_ids_identity:copy(runtimeIDs),
  actual_discovery_binding_identity:actualBindingIdentity,discovery_source_cut:copy(proof.source_cut),
  final11_core:copy(after[future[0]].identity),final11_host:copy(after[future[1]].identity),
  final11_plan:copy(after[future[2]].identity),subjects:copy(subjects.identity)
 });
 Object.assign(m,{
  final11_bound_source:copy(s.bound_Final11_SOURCE),final11_bound_review:copy(s.bound_Final11_review),
  discovery_data:copy(s.discovery_DATA),discovery_adoption:copy(s.Root_discovery_adoption),
  qualification:"The complete eleven-source bundle selects only the three genuine Root-supplied actual-discovery-bound afterimages and eight byte-exact fixture/reference/input bodies. Count, ordered IDs and provenance are derived from the adopted plan. This SOURCE issues no controls, authority, activation or current31 result."
 });
 need(equal(m.runner,FROZEN.runner)&&equal(m.publisher,FROZEN.publisher),"Literal accepted mechanisms");
 need(Object.values(m.actual).every(x=>x===null)&&m.subject_selection.real_map_input===null&&m.subject_selection.canonical_execution===0&&m.subject_selection.native_execution===0,"All actual runtime claims remain null");
 const manifest=record("controller/manifest.json",canonical(m));
 need(manifest.identity.bytes<=131072,"Unchanged runtime manifest read limit");
 const token="__BOUND_MANIFEST_PIN_JSON__";
 need(before.workflow.complete_utf8.split(token).length===2,"Exactly one workflow manifest substitution");
 const workflowText=before.workflow.complete_utf8.replace(token,canonical(manifest.identity).trimEnd());
 for(const t of ["__ROOT_SOURCE_PIN_JSON__","__ROOT_INPUT_PIN_JSON__","__ROOT_AUTHORITY_PIN_JSON__"])need(workflowText.split(t).length===2,"Each genuine Root control remains unbound");
 const workflow=record("workflow/infrastructure-probe.yml",workflowText);
 const c=doc(before.controls);
 c.qualification="Complete selected subject and manifest binding only. No genuine Root control has been issued. After independent review of this producer SOURCE, Root fills exactly the retained ten control pointers and three workflow control-pin substitutions, then obtains a distinct actual controller review.";
 const cs=c.templates["control/Root-SOURCE.json"],ci=c.templates["control/Root-INPUT.json"],ca=c.templates["control/Root-AUTHORITY.json"];
 for(const target of [cs,ci,ca])target.manifest=copy(manifest.identity);
 cs.workflow_template=copy(workflow.identity);
 for(const key of ["final11_bound_source","final11_bound_review","discovery_data","discovery_adoption"])cs[key]=copy(m[key]);
 ci.subjects=copy(subjects.identity);
 ci.subject_selection=copy(m.subject_selection);
 const boundSelection={
  final11_bound_source:copy(s.bound_Final11_SOURCE),final11_bound_review:copy(s.bound_Final11_review),
  discovery_data:copy(s.discovery_DATA),discovery_adoption:copy(s.Root_discovery_adoption),
  manifest:copy(manifest.identity),subject_bundle:copy(subjects.identity),actual_canonical_count:count,
  ordered_ids:copy(runtimeIDs),original_ordered_ids:copy(originalIDs),
  actual_discovery_binding_identity:copy(actualBindingIdentity),
  core:copy(after[future[0]].identity),host:copy(after[future[1]].identity),plan:copy(after[future[2]].identity),
  workflow_after_manifest_binding:copy(workflow.identity)
 };
 delete c.subject_binding_pending;c.subject_binding=copy(boundSelection);
 const pointer=(root,p)=>p.split("/").filter(Boolean).reduce((v,k)=>v[k.replace(/~1/g,"/").replace(/~0/g,"~")],root);
 need(c.fillable_control_pointers.length===10,"Exactly ten genuine controls remain");
 for(const p of [...c.fillable_control_pointers,...c.fixed_null_control_pointers]){
  const [path,fragment]=p.split("#");need(pointer(c.templates[path],fragment)===null,"No issued control/fixed-null value "+p);
 }
 need(c.activation===null&&c.actual_controller===null&&c.actual_tree===null&&c.render_substitutions.every(r=>r.value===null),"All actual control selectors remain unissued");
 const controls=record("templates/Root-controls.json",pretty(c));
 const contract=doc(before.contract);
 contract.status="BOUND_SUBJECT_SOURCE_PENDING_PRODUCER_REVIEW_CONTROLS_AND_ACTUAL31";
 contract.source_lineage.mechanism_DRAFT=copy(FROZEN.draft);
 contract.source_lineage.mechanism_Root_review=copy(FROZEN.mechanism_Root_review);
 contract.source_lineage.bound_subject_source=copy(s.bound_Final11_SOURCE);
 contract.source_lineage.bound_subject_review=copy(s.bound_Final11_review);
 contract.source_lineage.discovery_DATA=copy(s.discovery_DATA);
 contract.source_lineage.Root_discovery_adoption=copy(s.Root_discovery_adoption);
 Object.assign(contract.subjects,{
  pending_paths:[],selected_count:11,actual_canonical_count:count,ordered_ids:copy(runtimeIDs),
  original_ordered_ids:copy(originalIDs),actual_discovery:copy(actualBindingIdentity),
  Root_discovery_adoption:copy(s.Root_discovery_adoption),
  bound_source:copy(s.bound_Final11_SOURCE),bound_source_review:copy(s.bound_Final11_review),
  qualification:"All eleven complete selected subjects are bound to the exact Root-supplied source selection. The eight static fixture/reference/input bodies remain literal. The three core/host/plan bodies carry only the adopted actual-discovery binding. This source measurement grants no current31 or canonical/native execution credit."
 });
 contract.admission.inert_rejection="Every source and DATA selector is complete and exact, but the ten genuine runtime control pointers and three workflow control substitutions remain unissued. Null, malformed, missing or mismatched source/provenance/control values still reject through unchanged runner predicates.";
 const futureBytes=future.reduce((n,p)=>n+after[p].identity.bytes,0);
 delete contract.finite_fit.future_core_host_plan_bytes;delete contract.finite_fit.future_subject_bundle_bytes;
 Object.assign(contract.finite_fit,{
  bound_core_host_plan_bytes:futureBytes,complete_subject_bundle_bytes:subjects.identity.bytes,
  complete_selected_body_bytes:bundle.files.reduce((n,r)=>n+r.identity.bytes,0),
  selected_largest_body:Math.max(...bundle.files.map(r=>r.identity.bytes))
 });
 for(const key of ["genuine_actual_discovery","actual_count","ordered_ids","bound_final11_SOURCE","bound_final11_review","complete_subject_bundle","final_manifest","final_workflow_after_manifest_binding"])delete contract.pending[key];
 contract.bound_selection=copy(boundSelection);
 need(Object.values(contract.pending).every(v=>v===null)&&contract.finite_fit.actual_memory_time_output_fit===null,"No invented actual run or final resource-fit claim");
 const contractRecord=record("contracts/runtime-contract.json",pretty(contract));
 const recipe=doc(before.recipe);
 recipe.status=contract.status;
 recipe.mechanisms={
  runner:copy(FROZEN.runner),publisher:copy(FROZEN.publisher),workflow_template:copy(workflow.identity),
  manifest:copy(manifest.identity),subjects:copy(subjects.identity),controls_template:copy(controls.identity),
  runtime_contract:copy(contractRecord.identity)
 };
 recipe.steps[0].action="Authenticate the complete accepted inert31 DRAFT, exact Root mechanism review, current Final11 source/reviews, genuine Root-selected bound22 afterimages, complete original discovery DATA and genuine Root adoption. Retain every historical outcome and qualification.";
 recipe.steps[1].action="Verify the Root-selected complete22-body bound SOURCE and its whole correspondence. Count, ordered IDs and provenance must come only from its adopted plan and match the genuine original-output adoption; no caller count or ID argument is accepted.";
 recipe.steps[2].action="Reproduce the eleven-path subject bundle from exactly the three selected core/host/plan afterimages and eight byte-exact fixture/reference/input bodies. Verify all complete identities, each1MiB body limit and2MiB whole-bundle limit.";
 recipe.steps[3].action="Reproduce the complete manifest, its sole workflow manifest-pin substitution and all inert control-template metadata with the deterministic binding helper. Verify all six whole before/after pairs and exact inverses. Runner and publisher remain literal; the ten genuine control values stay null.";
 for(const key of ["genuine_actual_discovery","actual_count","ordered_ids","bound_final11_SOURCE","bound_final11_review","complete_subject_bundle","final_manifest","final_workflow_after_manifest_binding"])delete recipe.future_unknowns[key];
 recipe.bound_selection=copy(boundSelection);
 recipe.mechanism_predecessor={DRAFT:copy(FROZEN.draft),INDEX:copy(FROZEN.index),Root_review:copy(FROZEN.mechanism_Root_review)};
 need(Object.values(recipe.future_unknowns).every(v=>v===null)&&recipe.operations.Python===0&&recipe.operations.controls_issued===0,"Source-only recipe");
 const recipeRecord=record("reproduction/recipe.json",pretty(recipe));
 const changed=[subjects,manifest,workflow,controls,contractRecord,recipeRecord];
 const oldOrder=[before.subjects,before.manifest,before.workflow,before.controls,before.contract,before.recipe];
 const ptrEscape=s=>s.replace(/~/g,"~0").replace(/\//g,"~1");
 const semantic=(a,b,p="")=>{
  if(equal(a,b))return [];
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length)return a.flatMap((v,i)=>semantic(v,b[i],p+"/"+i));
  if(a&&b&&!Array.isArray(a)&&!Array.isArray(b)&&typeof a==="object"&&typeof b==="object"){
   return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>{
    const ownA=Object.hasOwn(a,k),ownB=Object.hasOwn(b,k);
    return ownA&&ownB?semantic(a[k],b[k],p+"/"+ptrEscape(k)):[{pointer:p+"/"+ptrEscape(k),before_present:ownA,after_present:ownB,before:ownA?a[k]:null,after:ownB?b[k]:null}];
   });
  }
  return [{pointer:p,before_present:true,after_present:true,before:a,after:b}];
 };
 const pairs=changed.map((a,i)=>{
  const b=oldOrder[i];let left=0,right=0;
  while(left<b.complete_utf8.length&&left<a.complete_utf8.length&&b.complete_utf8[left]===a.complete_utf8[left])left++;
  while(right<b.complete_utf8.length-left&&right<a.complete_utf8.length-left&&b.complete_utf8[b.complete_utf8.length-1-right]===a.complete_utf8[a.complete_utf8.length-1-right])right++;
  const oldText=b.complete_utf8.slice(left,b.complete_utf8.length-right),newText=a.complete_utf8.slice(left,a.complete_utf8.length-right);
  const forward=[{at:left,old_text:oldText,new_text:newText}],inverse=[{at:left,old_text:newText,new_text:oldText}];
  const apply=(raw,h)=>{need(raw.slice(h.at,h.at+h.old_text.length)===h.old_text,"Whole owned span preimage");return raw.slice(0,h.at)+h.new_text+raw.slice(h.at+h.old_text.length);};
  need(apply(b.complete_utf8,forward[0])===a.complete_utf8&&apply(a.complete_utf8,inverse[0])===b.complete_utf8,"Whole exact forward and inverse");
  return {before:copy(b),after:copy(a),coordinate_unit:"UTF16 code units in the current whole body",forward,inverse,
   semantic_fields:i===2?[{token:"__BOUND_MANIFEST_PIN_JSON__",before:"__BOUND_MANIFEST_PIN_JSON__",after:canonical(manifest.identity).trimEnd()}]:semantic(doc(b),doc(a))};
 });
 const immutablePaths=["caps","phases","outputs","uses","controller_files","ownership","checkout","controller_parent","branch","repository","runner","publisher","actual"];
 for(const p of immutablePaths)need(equal(m[p],doc(before.manifest)[p]),"Unchanged manifest predicate/domain "+p);
 for(const p of ["scope","execution","phases","output_contract","historical_qualification","controller"])need(equal(contract[p],doc(before.contract)[p]),"Unchanged runtime contract "+p);
 for(const p of ["fillable_control_pointers","fixed_null_control_pointers","render_substitutions","activation","actual_controller","actual_tree"])need(equal(c[p],doc(before.controls)[p]),"Unissued control domain "+p);
 need(by["controller/run.py"].complete_utf8&&equal(by["controller/run.py"].identity,FROZEN.runner)&&equal(by["controller/publish.py"].identity,FROZEN.publisher),"Two complete literal executable mechanisms");
 return {
  schema:"p196.final11-source-fixtures.complete-subject-binding.v1",
  status:"SOURCE_ONLY_SUBJECTS_BOUND_ACTUAL31_CONTROLS_AND_RESULTS_UNISSUED",
  input_selection:copy(s),source_selection_identity:H.pin(pretty(s)),
  literal_mechanisms:[copy(by["controller/run.py"]),copy(by["controller/publish.py"])],
  changed_records:changed,whole_pairs:pairs,
  bindings:boundSelection,
  measurements:{source_files:11,static_files:8,bound_files:3,methods:31,phases:2,child_invocations:2,
   actual_canonical_discovered_count:count,selected_source_bytes:bundle.files.reduce((n,r)=>n+r.identity.bytes,0),
   largest_source_bytes:Math.max(...bundle.files.map(r=>r.identity.bytes)),subject_bundle_bytes:subjects.identity.bytes,
   runtime_ordered_IDs:copy(runtimeIDs),original_ordered_IDs:copy(originalIDs)},
  historical_discovery_outcome:copy(state.historical),
  current_runtime:{Python:null,controller:null,controls:null,authority:null,activation:null,run:null,results:null,delivery:null,
   actual_memory_time_fit:null,canonical_tests_executed:0,native_executed:0},
  qualification:"Pure source packaging from externally supplied genuine Root-selected records. No count is accepted independently of the adopted plan. All six whole metadata pairs and their inverses are explicit. The retained runner, publisher, limits, exact fixtures and still-unissued controls are unchanged."
 };
}
return function bindFinal11Fixture31(H,draftText,currentSourceText,mechanismReviewText,input){
  const state=validateBound31Inputs(H,draftText,currentSourceText,mechanismReviewText,input);
  return packageBound31(H,state);
};
