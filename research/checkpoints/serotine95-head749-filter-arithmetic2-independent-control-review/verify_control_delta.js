// Independent static control review. No Python, Lean, artifact, validator, or ref operations.
function reviewFilterNative2(input, hashText) {
  const checks=[],check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const sort=o=>Array.isArray(o)?o.map(sort):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,sort(o[k])])):o;
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  const canonical=o=>JSON.stringify(sort(o)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const body=n=>input.bodies[n],json=n=>JSON.parse(body(n));
  const delta=json("CONTROL_DELTA.json"),scope=json("scope.json"),project=json("PROJECT_CLOSURE.json");
  const baselineScope=json("baseline-scope.json"),baselineProject=json("baseline-PROJECT_CLOSURE.json");
  const c=body("prepare_head749_filter_arithmetic_gate.py"),old=body("actual-baseline-controller"),w=body("research-serotine95-head749-filter-arithmetic.yml.txt"),oldw=body("actual-baseline-workflow");
  const pinEq=(actual,expected)=>actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob_sha1===(expected.git_blob||expected.git_blob_sha1);
  check("actual baseline controller complete identity",pinEq(hashText(old),delta.baseline.controller));
  check("actual baseline workflow complete identity",pinEq(hashText(oldw),delta.baseline.workflow));
  check("actual revised controller complete identity",pinEq(hashText(c),delta.revised.controller));
  check("actual revised workflow complete identity",pinEq(hashText(w),delta.revised.workflow));
  function patchRun(text,p,reverse){
    const before=reverse?p.after:p.before,after=reverse?p.before:p.after;
    const offsets=reverse?p.sequential_offsets.map((n,i)=>n+i*(p.after.length-p.before.length)):p.sequential_offsets;
    const found=[];let pos=0;
    while((pos=text.indexOf(before,pos))>=0){found.push(pos);pos+=before.length;}
    if(!reverse && !eq(found,offsets))throw Error(p.id+": forward offsets");
    if(offsets.length!==p.occurrences)throw Error(p.id+": occurrence count");
    let out=text;
    for(const at of [...offsets].reverse()){if(out.slice(at,at+before.length)!==before)throw Error(p.id+": literal mismatch");out=out.slice(0,at)+after+out.slice(at+before.length);}
    return out;
  }
  function reconstruct(label,a,b,desc,expectedCount){
    check(label+" exact patch count",desc.patch_count===expectedCount&&desc.patches.length===expectedCount);
    let t=a;for(const p of desc.patches){let ok=true;try{t=patchRun(t,p,false);}catch(e){ok=false;}check(label+" forward "+p.id,ok);}
    check(label+" whole forward equality",t===b);
    t=b;for(const p of [...desc.patches].reverse()){let ok=true;try{t=patchRun(t,p,true);}catch(e){ok=false;}check(label+" inverse "+p.id,ok);}
    check(label+" whole inverse equality",t===a);
  }
  reconstruct("controller",old,c,delta.controller,27);
  reconstruct("workflow",oldw,w,delta.workflow,7);
  function applyFields(start,patches,reverse,label){
    let o=JSON.parse(JSON.stringify(start));
    for(const p of reverse?[...patches].reverse():patches){
      const want=reverse?p.after:p.before,present=reverse?p.after_present:p.before_present;
      let parent=o;for(const part of p.path.slice(0,-1))parent=parent[part];
      const key=p.path.at(-1),actualPresent=Object.prototype.hasOwnProperty.call(parent,key);
      check(label+" "+(reverse?"inverse":"forward")+" field "+p.path.join("."),actualPresent===present&&(!present||eq(parent[key],want)));
      const has=reverse?p.before_present:p.after_present,value=reverse?p.before:p.after;
      if(has)parent[key]=JSON.parse(JSON.stringify(value));else delete parent[key];
    }
    return o;
  }
  for(const [label,before,after] of [["scope",baselineScope,scope],["project",baselineProject,project],["type_inventory",json("baseline-FULL_TYPE_INVENTORY.json"),json("FULL_TYPE_INVENTORY.json")]]){
    const ps=delta.metadata_field_deltas[label];
    check(label+" complete forward metadata reconstruction",eq(applyFields(before,ps,false,label),after));
    check(label+" complete inverse metadata reconstruction",eq(applyFields(after,ps,true,label),before));
  }
  function spans(s,method=false){
    const re=method?/^    def ([A-Za-z0-9_]+)\(/gm:/^(def|class) ([A-Za-z0-9_]+)/gm;
    const ms=[...s.matchAll(re)],result={};
    for(let i=0;i<ms.length;i++)result[method?ms[i][1]:ms[i][2]]=s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length);
    return result;
  }
  const topOld=spans(old),topNew=spans(c),changed=["load_scope","bind_control_review","preflight","NativeGate","collect"],topRows=[];
  check("same complete top-level declaration inventory",eq(Object.keys(topOld),Object.keys(topNew)));
  for(const name of Object.keys(topOld)){const same=topOld[name]===topNew[name];topRows.push({name,byte_identical:same,baseline:hashText(topOld[name]),revised:hashText(topNew[name])});if(!changed.includes(name))check("unchanged top-level span "+name,same);}
  check("only five authorized top-level spans changed",eq(topRows.filter(x=>!x.byte_identical).map(x=>x.name),changed));
  const mo=spans(topOld.NativeGate,true),mn=spans(topNew.NativeGate,true),methodRows=[];
  check("same seven NativeGate methods",eq(Object.keys(mo),Object.keys(mn))&&Object.keys(mn).length===7);
  for(const name of Object.keys(mo)){const same=mo[name]===mn[name];methodRows.push({name,byte_identical:same,baseline:hashText(mo[name]),revised:hashText(mn[name])});if(!["direct_dependencies","execute"].includes(name))check("unchanged NativeGate method "+name,same);}
  const direct=delta.controller.patches.find(p=>p.id==="verified-original-Std-direct-object");
  check("Std exception exactly one direct-dependency method",mo.direct_dependencies===direct.before&&mn.direct_dependencies===direct.after);
  let expectedExecute=mo.execute;for(const id of ["native-total-count","accepted-endpoint-count","accepted-native-count"]){const p=delta.controller.patches.find(p=>p.id===id);expectedExecute=expectedExecute.replace(p.before,p.after);}
  check("NativeGate execute only three cardinality substitutions",expectedExecute===mn.execute);
  const std=json("minimal-dependency-closure.json").standard_imports.filter(x=>x.module==="Std");
  check("exact previously bound Std object unique",std.length===1&&std[0].sha256==="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1");
  check("Std path is original lean sysroot path",mn.direct_dependencies.includes('path=Path(self.lean).parent.parent/"lib/lean"/module_path("Std",".olean")')&&mn.direct_dependencies.includes('assert item["path"]==str(path)')&&mn.direct_dependencies.includes('assert len(originals)==1'));
  check("Std digest enforced before recorded dependency binding",mn.direct_dependencies.includes('assert item["sha256"]=="'+std[0].sha256+'"')&&mn.direct_dependencies.includes('check(path,item["sha256"])\n                result[module]=file_binding(path)\n                continue'));
  check("strict flags and resource constants retained",['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}'].every(x=>c.includes(x)&&old.includes(x)));
  check("workflow original resource and timeout lines retained",["ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200","timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"'].every(x=>w.includes(x)&&oldw.includes(x)));
  check("scope exact two-three-six-seven counts",scope.targets.length===2&&scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.new_native_stages===6&&scope.old_module_count===7);
  check("scope genuinely unfrozen and unbound",scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  check("zero old executions and other native work",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
  const descriptor=hashText(canonical(scope.targets)).sha256;
  check("canonical complete target descriptor exact",descriptor==="c06b4d3f281e1c679497527e6540ed57424a33d17fe8ee1858764305c2487fef"&&c.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
  const expectedModules=JSON.parse(c.match(/EXPECTED_MODULES=(\[[\s\S]*?\n\])/)[1]),expectedEndpoints=JSON.parse(c.match(/EXPECTED_ENDPOINTS=(\[[\s\S]*?\n\])/)[1]),oldModules=JSON.parse(c.match(/EXPECTED_OLD_MODULES=(\[[\s\S]*?\n\])/)[1]);
  check("exact target and endpoint order",eq(scope.targets.map(t=>t.module),expectedModules)&&eq(scope.targets.flatMap(t=>t.endpoints),expectedEndpoints));
  check("all four original new targets excluded",baselineScope.targets.every(t=>!expectedModules.includes(t.module)));
  check("same seven original context rows",eq(project.old_modules,baselineProject.old_modules)&&eq(project.old_modules.map(x=>x.module),oldModules));
  check("context semantic trace and acceptance qualifications retained",eq(project.standalone_null_trace_modules,baselineProject.standalone_null_trace_modules)&&project.qualification===baselineProject.qualification);
  check("same original restoration metadata and adapter bodies",["LEGACY_IMPORTS.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","minimal-dependency-closure.json","restore_existing_head312_imports.py"].every(n=>body(n)===body("baseline-"+n)));
  const closure=json("minimal-dependency-closure.json");
  check("original runtime provider and checker untouched",eq(closure,json("baseline-minimal-dependency-closure.json"))&&closure.toolchain.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  check("retained unused context explicit",project.retained_unused_context_modules.length===6&&project.retained_unused_context_modules.every(m=>oldModules.includes(m)&&m!=="P196.Foundations.LychrelDigitSums"));
  const seen=new Set();let graphOK=true;
  for(const node of [...project.old_modules,...project.new_modules]){const deps=node.imports.filter(m=>m.startsWith("P196."));graphOK=graphOK&&eq(deps,project.project_edges[node.module])&&deps.every(m=>seen.has(m));seen.add(node.module);}
  check("complete project graph order",graphOK&&eq(project.project_order,[...oldModules,...expectedModules])&&seen.size===9);
  const typeRows=[];
  for(let i=0;i<scope.targets.length;i++){
    const t=scope.targets[i],src=body("target"+i+"-source"),audit=body("target"+i+"-audit"),reviewText=body("target"+i+"-review"),r=JSON.parse(reviewText);
    for(const role of ["source","audit"]){
      const b=body("target"+i+"-"+role),p=hashText(b);
      check("target"+i+" "+role+" exact original copy",b===body("origin"+i+"-"+role)&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"]);
      const rp=r[role];
      check("target"+i+" "+role+" authentic review binding",rp.commit===t[role+"_origin_commit"]&&rp.path===t[role+"_origin_path"]&&rp.bytes===p.bytes&&rp.sha256===p.sha256&&rp.git_blob_sha1===p.git_blob_sha1);
    }
    check("target"+i+" exact genuine review copy",reviewText===body("origin"+i+"-review")&&pinEq(hashText(reviewText),t.original_source_review));
    check("target"+i+" original generic review predicates",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints)&&eq(r.blockers,[])&&r.checks_failed===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    check("target"+i+" exact source and audit imports",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
    check("target"+i+" exact fully qualified axiom queries",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
    const publicTypes={},expanded={};
    for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length,end=src.indexOf(":=",start);publicTypes[t.module+"."+m[1]]=src.slice(start,end).trim();}
    const examples=[...audit.matchAll(/^example\b/gm)];
    examples.forEach((m,j)=>{const start=m.index+m[0].length;expanded[t.endpoints[j]]=audit.slice(start,audit.indexOf(":=",start)).trim();});
    check("target"+i+" exact public endpoint inventory",eq(Object.keys(publicTypes),t.endpoints)&&examples.length===t.endpoints.length);
    check("target"+i+" complete source audit review types",eq(publicTypes,expanded)&&eq(publicTypes,r.full_public_types)&&eq(expanded,r.full_expanded_types));
    for(const [endpoint,text] of Object.entries(publicTypes))typeRows.push({endpoint,full_type:text,...hashText(text)});
  }
  const inventory=json("FULL_TYPE_INVENTORY.json");
  check("three exact full type inventory rows",inventory.endpoint_count===3&&inventory.types.length===3&&inventory.types.every(t=>typeRows.some(x=>x.endpoint===t.endpoint&&x.full_type===t.full_public_type&&t.full_public_type===t.full_expanded_type&&x.bytes===t.full_type_utf8_bytes)));
  const pins=JSON.parse(c.match(/INPUT_PINS=(\{[\s\S]*?\n\})/)[1]);
  for(const [name,p] of Object.entries(pins)){const h=hashText(body(name));check("preflight fixed input "+name,h.bytes===p.bytes&&h.sha256===p.sha256);}
  const contract=json("CONTROL_REVIEW_CONTRACT.json");
  check("exact existing control-review schema retained",contract.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&old.includes('assert review["schema"]=="'+contract.required_review_schema+'"')&&c.includes('assert review["schema"]=="'+contract.required_review_schema+'"'));
  check("control contract correct exact counts and descriptor",contract.new_module_count===2&&contract.new_endpoint_count===3&&contract.old_module_count===7&&contract.new_native_stages===6&&contract.target_descriptor_sha256===descriptor);
  const roleFiles={controller:"prepare_head749_filter_arithmetic_gate.py",adapter:"restore_existing_head312_imports.py",workflow:"research-serotine95-head749-filter-arithmetic.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"LEGACY_IMPORTS.json"};
  for(const [role,name] of Object.entries(roleFiles))check("exact required control role "+role,pinEq(hashText(body(name)),contract.required_roles[role])&&contract.required_roles[role].path===input.cfg.prefix+"/"+name);
  check("review/activation provenance stays genuinely pending",contract.actual_review_received===false&&contract.required_root_review===null&&contract.required_independent_review===null&&contract.reviewed_commit===null&&contract.source_snapshot_commit===null);
  check("module and cohort receipt counts correct",c.includes('assert len(self.receipts)==6 and len(self.accepted)==2')&&c.includes('"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3')&&c.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6')&&c.includes('"old_source_object_files_unchanged":14'));
  check("original null trace and key semantics retained",c.includes('"object":self.produced[module],"trace":None,"canonical_replay_key":None')&&c.includes('assert not list(CONTEXT.rglob("*.trace"))')&&c.includes('assert not list(CONTEXT.rglob("kernel-replay-ok.json"))'));
  const allLeaves={};for(const item of input.directory.filter(x=>x.type==="file"))allLeaves[item.name]={bytes:item.size,git_blob:item.sha};
  for(const [name,tree] of Object.entries(input.trees)){check("untruncated "+name+" metadata tree",tree.truncated===false);for(const item of tree.tree)if(item.type==="blob")allLeaves[name+"/"+item.path]={bytes:item.size,git_blob:item.sha};}
  const grafts=json("ORIGINAL_GIT_BINDINGS.json").grafts;
  check("exact original59 graft contract retained",grafts.length===59&&eq(grafts,json("baseline-ORIGINAL_GIT_BINDINGS.json").grafts));
  for(const g of grafts)check("original graft metadata "+g.path,allLeaves[g.path]?.bytes===g.bytes&&allLeaves[g.path]?.git_blob===g.git_blob);
  const manifest=json("PREPARATION_MANIFEST.json");
  check("manifest binds actual source snapshot",manifest.actual_source_snapshot===input.cfg.snapshot&&manifest.actual_prep_base==="71ed457b79da77b2bf5c222a44f54f5b773eec39"&&manifest.baseline_control_commit===delta.baseline.commit);
  for(const leaf of manifest.complete_input_leaves)check("snapshot leaf identity "+leaf.path,allLeaves[leaf.path]?.bytes===leaf.bytes&&allLeaves[leaf.path]?.git_blob===leaf.git_blob);
  check("all89 input leaves precede two documentary additions",manifest.complete_input_leaves.length===89&&Object.keys(allLeaves).length===91);
  const expectedAdded=["PREPARATION_MANIFEST.json","READBACK_RECEIPT.json"].map(n=>input.cfg.prefix+"/"+n);
  check("actual snapshot-to-packet ancestry and only documentary additions",input.compare.base_commit.sha===input.cfg.snapshot&&input.compare.merge_base_commit.sha===input.cfg.snapshot&&input.compare.status==="ahead"&&input.compare.files.length===2&&input.compare.files.every(f=>f.status==="added"&&expectedAdded.includes(f.filename)));
  check("snapshot root metadata unchanged outside two additions",input.snapshotDirectory.every(x=>input.directory.some(y=>y.name===x.name&&y.sha===x.sha&&y.type===x.type&&y.size===x.size)));
  check("historical419 and114 review copies preserved",allLeaves["baseline/Head749419.COMBINED_REVIEW.json"].git_blob==="25bf01e0ff98f7cb7248c2b370a54c0a663541e7"&&allLeaves["baseline/Transport114.COMBINED_REVIEW.json"].git_blob==="e6483a7d453afbba2f09c69de086f463d39493b2");
  return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,top_level_bindings:topRows,native_method_bindings:methodRows,full_type_bindings:typeRows,leaf_bindings:allLeaves,target_descriptor_sha256:descriptor,source_snapshot:input.cfg.snapshot,reviewed_packet:input.cfg.packet,native_calls:0,payload_downloads:0,original_validators:0};
}