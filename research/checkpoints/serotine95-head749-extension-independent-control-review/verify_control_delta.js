function reviewHead749Extension(I,U,G){
 "use strict";
 const checks=[],details={};
 const check=(name,pass,observed=null)=>checks.push({name,pass:pass===true,observed});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const same=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const canon=x=>JSON.stringify(sorted(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s))});
 const matches=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const J=x=>JSON.parse(x.content),P=I.prefix,C="prepare_head312_fourth_gate.py",W="research-serotine95-head312-fourth.yml.txt";
 const b=I.baseline[C].content,n=I.current[C].content,d=J(I.current["HEAD749_EXTENSION_DELTA.json"]),fb=J(I.current["HEAD749_FUNCTION_BINDINGS.json"]);
 const s0=J(I.baseline["scope.json"]),s=J(I.current["scope.json"]),p0=J(I.baseline["PROJECT_CLOSURE.json"]),p=J(I.current["PROJECT_CLOSURE.json"]);
 const iv0=J(I.baseline["FULL_TYPE_INVENTORY.json"]),iv=J(I.current["FULL_TYPE_INVENTORY.json"]),contract=J(I.current["CONTROL_REVIEW_CONTRACT.json"]),manifest=J(I.current["HEAD749_PREPARATION_MANIFEST.json"]),ready=J(I.current["READINESS.json"]);
 const baseMeta=Object.fromEntries(I.baseDirectory.filter(x=>x.type==="file").map(x=>[x.path,{sha:x.sha,size:x.size}]));
 const meta=Object.fromEntries(I.currentDirectory.filter(x=>x.type==="file").map(x=>[x.path,{sha:x.sha,size:x.size}]));
 for(const[sub,t]of Object.entries(I.trees)){check("complete current metadata tree "+sub,t.truncated===false);for(const x of t.tree)if(x.type==="blob")meta[P+"/"+sub+"/"+x.path]={sha:x.sha,size:x.size};}
 for(const[sub,t]of Object.entries(I.baseTrees)){if(["sources","reviews","original91"].includes(sub))for(const x of t.tree)if(x.type==="blob")baseMeta[P+"/"+sub+"/"+x.path]={sha:x.sha,size:x.size};}
 details.files={};
 for(const[group,files,mt]of[["baseline",I.baseline,baseMeta],["current",I.current,meta]])for(const[name,r]of Object.entries(files)){
  const q=pin(r.content),actual=mt[P+"/"+name];
  check(group+" complete text Git identity "+name,q.git_blob===r.sha);
  check(group+" actual tree identity "+name,!!actual&&actual.sha===q.git_blob&&actual.size===q.bytes);
  details.files[group+"/"+name]=q;
 }
 check("exact cb8 baseline",I.baseline_commit==="cb8cfc0f3569f8c6644b0a9e44417b6a13baf91b"&&d.baseline_commit===I.baseline_commit);
 check("exact complete ab336 snapshot",I.reviewed_commit==="ab336ca5c693b50b6df3753ce8008f6deb18a246"&&I.reviewed_tree==="1e0d7911e067d230421fb67a5d39a6acc433d9c6");
 check("original 387-check control review reused",I.oldReview.reviewed_commit===I.baseline_commit&&I.oldReview.executed_checks.passed===387&&I.oldReview.executed_checks.failed===0);
 function literals(label,oldBody,newBody,q,count){
  check(label+" exact patch count",q.patches.length===count&&q.patch_count===count);
  check(label+" old pin",matches(pin(oldBody),q.baseline));
  check(label+" new pin",matches(pin(newBody),q.current));
  let a=oldBody;const actual=[];
  for(const x of q.patches){
   const at=a.indexOf(x.old_text),unique=a.split(x.old_text).length===2;
   check(label+" unique forward "+x.label,unique);
   check(label+" sequential current offset "+x.label,at===x.at,{expected:x.at,actual:at});
   if(unique)a=a.replace(x.old_text,x.new_text);
   actual.push({...x,actual_offset:at});
  }
  check(label+" full forward equality",a===newBody);
  let z=newBody;for(const x of [...q.patches].reverse()){
   const unique=z.split(x.new_text).length===2;check(label+" unique inverse "+x.label,unique);
   if(unique)z=z.replace(x.new_text,x.old_text);
  }
  check(label+" full inverse equality",z===oldBody);
  return{patches:actual,full_forward:a===newBody,full_inverse:z===oldBody};
 }
 details.controller_delta=literals("controller",b,n,d.controller,22);
 details.workflow_delta=literals("workflow",I.baseline[W].content,I.current[W].content,d.workflow,3);
 check("workflow label-only substitutions",I.baseline[W].content.replace(/^(\s*(?:-\s*)?name:).*$/gm,"$1")===I.current[W].content.replace(/^(\s*(?:-\s*)?name:).*$/gm,"$1"));
 const spans=(x,re)=>{const m=[...x.matchAll(re)];return Object.fromEntries(m.map((r,i)=>[r[1],x.slice(r.index,i+1<m.length?m[i+1].index:x.length)]));};
 const t0=spans(b,/^(?:def|class) ([A-Za-z_]\w*)\b/gm),t=spans(n,/^(?:def|class) ([A-Za-z_]\w*)\b/gm),m0=spans(t0.NativeGate,/^    def ([A-Za-z_]\w*)\b/gm),m=spans(t.NativeGate,/^    def ([A-Za-z_]\w*)\b/gm);
 check("26 exact top-level declaration identities",Object.keys(t).length===26&&same(Object.keys(t),Object.keys(t0)));
 details.top_level=fb.top_level.map(x=>{
  const old=pin(t0[x.name]),cur=pin(t[x.name]),unchanged=t0[x.name]===t[x.name];
  check("complete top-level span "+x.name,matches(old,x.baseline)&&matches(cur,x.current)&&unchanged===x.unchanged);
  return{name:x.name,baseline:old,current:cur,unchanged};
 });
 check("21 protected top-level bodies unchanged",details.top_level.filter(x=>x.unchanged).length===21);
 check("five intended changed spans only",same(details.top_level.filter(x=>!x.unchanged).map(x=>x.name).sort(),["load_scope","bind_control_review","preflight","NativeGate","collect"].sort()));
 check("seven exact NativeGate methods",Object.keys(m).length===7&&same(Object.keys(m),Object.keys(m0)));
 details.native_methods=fb.native_methods.map(x=>{
  const old=pin(m0[x.name]),cur=pin(m[x.name]),unchanged=m0[x.name]===m[x.name];
  check("complete NativeGate method "+x.name,matches(old,x.baseline)&&matches(cur,x.current)&&unchanged===x.unchanged);
  return{name:x.name,baseline:old,current:cur,unchanged};
 });
 check("six protected NativeGate methods unchanged",details.native_methods.filter(x=>x.unchanged).length===6);
 check("whole strict stage identical",m.stage===m0.stage&&pin(m.stage).bytes===5290);
 check("outer execute identical",t.execute===t0.execute);
 const exPatches=d.controller.patches.filter(x=>["whole cohort receipt count","whole cohort exact type count","truthful whole cohort stage receipt"].includes(x.label));
 let exe=m0.execute;for(const x of exPatches)exe=exe.replace(x.old_text,x.new_text);
 check("NativeGate execute only three receipt count edits",exPatches.length===3&&exe===m.execute);
 let coll=t0.collect.replace("for index in range(1,4):","for index in range(1,5):");
 check("collect only fourth-audit range extension",coll===t.collect);
 const cut=(x,a,z)=>x.slice(x.indexOf(a),x.indexOf(z,x.indexOf(a)));
 check("complete historical index0 and index1 parsers unchanged",
  cut(t.preflight,"        if index==0:","        else:\n            assert index in (2,3)")===cut(t0.preflight,"        if index==0:","        else:\n            assert index==2"));
 check("generic parser body only index2 becomes index2or3",
  cut(t0.preflight,"        else:\n            assert index==2","    for name in CONTROL_FILES:").replace("assert index==2","assert index in (2,3)")===cut(t.preflight,"        else:\n            assert index in (2,3)","    for name in CONTROL_FILES:"));
 check("source-query qualification only intended two indices",
  t0.preflight.replace('project["new_module_count"]==3','project["new_module_count"]==4').replace('project["new_endpoint_count"]==6','project["new_endpoint_count"]==7').replace('project["new_native_stages"]==9','project["new_native_stages"]==12').replace("if index==2:","if index in (2,3):").replace("assert index==2","assert index in (2,3)")===t.preflight);
 function diff(a,z,path=[]){
  if(same(a,z))return[];
  if(a&&z&&typeof a==="object"&&typeof z==="object"&&Array.isArray(a)===Array.isArray(z)){
   return[...new Set([...Object.keys(a),...Object.keys(z)])].flatMap(k=>{
    const pathNext=[...path,Array.isArray(a)?Number(k):k];
    if(!Object.hasOwn(a,k))return[{path:pathNext,operation:"add",new_value:z[k]}];
    if(!Object.hasOwn(z,k))return[{path:pathNext,operation:"remove",old_value:a[k]}];
    return diff(a[k],z[k],pathNext);
   });
  }
  return[{path,operation:"replace",old_value:a,new_value:z}];
 }
 function apply(v,cs,reverse=false){
  const x=clone(v);
  for(const p of reverse?[...cs].reverse():cs){
   const op=reverse?(p.operation==="add"?"remove":p.operation==="remove"?"add":"replace"):p.operation;
   const val=reverse?p.old_value:p.new_value;
   let at=x;for(const k of p.path.slice(0,-1))at=at[k];const k=p.path.at(-1);
   if(op==="remove"){if(Array.isArray(at))at.splice(Number(k),1);else delete at[k];}
   else if(op==="add"&&Array.isArray(at))at.splice(Number(k),0,clone(val));
   else at[k]=clone(val);
  }
  return x;
 }
 details.metadata_deltas=[];
 for(const q of d.metadata){
  const before=J(I.baseline[q.path]),after=J(I.current[q.path]),actual=diff(before,after);
  const byPath=x=>[...x].sort((a,b)=>JSON.stringify(a.path).localeCompare(JSON.stringify(b.path)));
  check(q.path+" exact metadata pin before",matches(pin(I.baseline[q.path].content),q.baseline));
  check(q.path+" exact metadata pin after",matches(pin(I.current[q.path].content),q.current));
  check(q.path+" exhaustive structural changes",same(byPath(actual),byPath(q.changes)),{count:actual.length,paths:actual.map(x=>x.path)});
  check(q.path+" complete forward text",JSON.stringify(apply(before,q.changes),null,2)+"\n"===I.current[q.path].content);
  check(q.path+" complete inverse text",JSON.stringify(apply(after,q.changes,true),null,2)+"\n"===I.baseline[q.path].content);
  details.metadata_deltas.push({path:q.path,changes:actual});
 }
 check("exact 5/6/2/13 metadata changes",same(d.metadata.map(x=>x.changes.length),[5,6,2,13]));
 check("original three targets verbatim",same(s.targets.slice(0,3),s0.targets));
 check("original six inventory types verbatim",same(iv.types.slice(0,6),iv0.types));
 check("seven old context nodes verbatim",same(p.old_modules,p0.old_modules)&&p.old_modules.length===7);
 check("original three graph nodes preserved",same(p.new_modules.slice(0,3),p0.new_modules));
 const descriptor=U.sha256(U.utf8encode(canon(s.targets)));
 details.target_descriptor_sha256=descriptor;
 check("four-target canonical descriptor exact",descriptor==="1d43d2109cfe3de04ed5f50704da08b5b988601cb6c82dab511d2c805f00d48f"&&n.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 check("fixed4 modules7 endpoints12 stages7 old",s.new_module_count===4&&s.new_endpoint_count===7&&s.new_native_stages===12&&s.old_module_count===7&&s.targets.length===4&&s.targets.flatMap(x=>x.endpoints).length===7);
 check("scope unfrozen with all activation fields null",s.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 check("no old calls or new canonical trace ledger credit",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false&&same(s.pending119_dependencies,[]));
 check("same owned activation branch",s.activation_branch===s0.activation_branch&&n.includes('BRANCH="'+s.activation_branch+'"')&&I.current[W].content.includes("branches: ["+s.activation_branch+"]"));
 check("exact eleven-node topological order",same(p.project_order,[...p.old_modules,...p.new_modules].map(x=>x.module))&&new Set(p.project_order).size===11);
 const seen=new Set();details.project_graph=[];
 for(const node of [...p.old_modules,...p.new_modules]){
  const deps=node.imports.filter(x=>x.startsWith("P196."));
  check("exact prior imports "+node.module,same(deps,p.project_edges[node.module])&&deps.every(x=>seen.has(x)));
  seen.add(node.module);details.project_graph.push({module:node.module,imports:deps});
 }
 check("Head749 only imports preceding Head74",same(s.targets[3].imports,[s.targets[2].module]));
 check("new dependencies require completed prior audit",m.direct_dependencies.includes('assert module in self.accepted, "new import has not completed its own expanded audit"')&&m.direct_dependencies.includes('check(CONTEXT/module_path(module,".olean"),result[module]["sha256"],result[module]["bytes"])'));
 check("full type audit precedes per-module acceptance",m.execute.indexOf('audited=self.stage(index,"audit",target)')<m.execute.indexOf('self.accepted[module]=accepted')&&m.execute.includes("assert audit_axioms==compile_axioms"));
 const oldGrafts=J(I.oldRoles["ORIGINAL_GIT_BINDINGS.json"]);
 check("original59 binding list reused",oldGrafts.grafts.length===59&&oldGrafts.original_payload_downloads===0);
 details.grafts=[];
 for(const q of oldGrafts.grafts){
  const path=P+"/"+q.path,actual=meta[path],ok=!!actual&&actual.sha===q.git_blob&&actual.size===q.bytes;
  check("original graft unchanged "+q.path,ok);details.grafts.push({...q,path,actual_tree:actual,payload_fetched:false});
 }
 const currentOriginal91=I.currentDirectory.find(x=>x.name==="original91"),baseOriginal91=I.baseDirectory.find(x=>x.name==="original91");
 check("whole original91 subtree identical",currentOriginal91.sha===baseOriginal91.sha&&currentOriginal91.sha===I.trees.original91.sha);
 for(const name of manifest.additional_original_files_unchanged){const a=baseMeta[P+"/"+name],z=meta[P+"/"+name];check("additional old file unchanged "+name,!!a&&!!z&&a.sha===z.sha&&a.size===z.size);}
 check("three original archive metadata identities unchanged",["original92-actual-evidence.tar.gz","original-import-cache.tar.gz","original-outer-three-products.zip"].every(x=>same(baseMeta[P+"/"+x],meta[P+"/"+x])));
 details.targets=[];
 for(let index=0;index<4;index++){
  const target=s.targets[index],r=I.targets[index],review=J(r.review),entry={index,module:target.module,endpoints:target.endpoints,roles:{}};
  for(const role of["source","audit","review"]){
   const path=role==="review"?P+"/"+target.original_source_review.local_file:target[role+"_path"],q=pin(r[role].content),tree=meta[path];
   check("target"+index+" "+role+" actual complete body Git",q.git_blob===r[role].sha);
   check("target"+index+" "+role+" actual tree",!!tree&&tree.sha===q.git_blob&&tree.size===q.bytes);
   check("target"+index+" "+role+" scope identity",matches(q,role==="review"?target.original_source_review:{bytes:target[role+"_bytes"],sha256:target[role+"_sha256"],git_blob:target[role+"_git_blob"]}));
   if(index<3)check("target"+index+" "+role+" exact prior reviewed body",r[role].content===I.priorTargets[index][role].content);
   entry.roles[role]={path,...q};
  }
  const im=x=>[...x.matchAll(/^\s*import ([^\r\n]+)$/gm)].map(x=>x[1].trim());
  check("target"+index+" source imports",same(im(r.source.content),target.imports));
  check("target"+index+" audit import",same(im(r.audit.content),[target.module]));
  const queries=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("target"+index+" actual source audit queries",same(queries(r.source.content),target.source_axiom_commands)&&same(queries(r.audit.content),target.audit_axiom_commands));
  check("target"+index+" exact endpoint query convention",same(index>=2?target.source_axiom_commands:target.source_axiom_commands.map(x=>target.module+"."+x),target.endpoints)&&same(target.source_axiom_commands,target.audit_axiom_commands));
  const examples=[...r.audit.content.matchAll(/^example\b/gm)];
  check("target"+index+" full imported example count",examples.length===target.explicit_imported_types&&examples.length===target.endpoints.length);
  if(index>=2){
   check("target"+index+" genuine generic review header",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===target.source_origin_commit&&review.module===target.module&&same(review.endpoints,target.endpoints));
   check("target"+index+" genuine reviewed findings",same(review.blockers,[])&&review.checks_failed===0&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
   for(const role of["source","audit"]){const q=review[role];check("target"+index+" review "+role+" exact origin",q.commit===target[role+"_origin_commit"]&&q.path===target[role+"_origin_path"]&&matches(pin(r[role].content),q));}
   const pub={},exp={};
   for(const x of r.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[target.module+"."+x[1]]=r.source.content.slice(x.index+x[0].length,r.source.content.indexOf(":=",x.index+x[0].length)).trim();
   for(let k=0;k<examples.length;k++){const x=examples[k];exp[target.endpoints[k]]=r.audit.content.slice(x.index+x[0].length,r.audit.content.indexOf(":=",x.index+x[0].length)).trim();}
   check("target"+index+" exact public inventory",same(Object.keys(pub).sort(),[...target.endpoints].sort()));
   check("target"+index+" complete public audit review equality",same(pub,exp)&&same(pub,review.full_public_types)&&same(exp,review.full_expanded_types));
   for(const endpoint of target.endpoints){
    const row=iv.types.find(x=>x.module===target.module&&target.module+"."+x.name===endpoint);
    check("full inventory type "+endpoint,!!row&&row.full_public_type===pub[endpoint]&&row.full_expanded_type===exp[endpoint]&&row.full_expanded_imported_type===exp[endpoint]&&row.full_type_utf8_bytes===U.utf8encode(pub[endpoint]).length&&row.byte_exact_full_type_match===true);
   }
   entry.full_public_types=pub;entry.full_expanded_types=exp;
  }
  if(index===3){
   check("Head749 genuine independent report reused",same(review,I.originalNewReview)&&r.review.sha==="cc5574eeee58cafe94c240ac1758825a9d41318a");
   check("Head749 exact six imported arguments",r.audit.content.replace(/\s+/g," ").includes(target.endpoints[0]+" s L ha h0 h1 h2"));
  }
  details.targets.push(entry);
 }
 const policies=[
  ['strict flags','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'],
  ['memory cap','CAP=8*1024**3'],['aggregate budget','BUDGET=1200'],
  ['allowed axioms','ALLOWED={"propext","Classical.choice","Quot.sound"}'],
  ['official verifier identity','VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"'],
  ['same-object checker','command=[self.checker,"-v",module]'],
  ['all14 old source object files','"old_source_object_files_unchanged":14'],
  ['null standalone trace key','"trace":None,"canonical_replay_key":None'],
  ['new target objects initially absent','assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)'],
  ['no context trace','assert not list(CONTEXT.rglob("*.trace"))'],
  ['no context canonical ledger','assert not list(CONTEXT.rglob("kernel-replay-ok.json"))']
 ];
 for(const[label,text]of policies)check("preserved "+label,b.includes(text)&&n.includes(text));
 check("workflow unchanged CPU memory time limits",I.current[W].content.includes("ulimit -v 8388608")&&I.current[W].content.includes("ulimit -t 1200")&&I.current[W].content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&I.current[W].content.includes("cancel-in-progress: false"));
 check("all74 active workflow metadata unchanged",same(I.workflows.map(x=>[x.path,x.sha,x.size]),I.baseWorkflows.map(x=>[x.path,x.sha,x.size])));
 check("no active owned gate in preparation",same(I.workflows.filter(x=>/^research-serotine95-.*\.yml$/.test(x.name)).map(x=>x.name),["research-serotine95-metadata.yml"]));
 const expected=new Map([
  ...["CONTROL_REVIEW_CONTRACT.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","READINESS.json",C,W,"scope.json"].map(x=>[P+"/"+x,"modified"]),
  ...["HEAD749_EXTENSION_DELTA.json","HEAD749_FUNCTION_BINDINGS.json","HEAD749_PREPARATION_MANIFEST.json","HEAD749_READBACK_RECEIPT.json","HEAD749_STATIC_COMPATIBILITY.json","reviews/Head749.COMBINED_REVIEW.json","sources/Head749ImportedAudit.lean.txt","sources/OuterSevenFourNinePredecessorThirds.lean.txt"].map(x=>[P+"/"+x,"added"])
 ]);
 check("complete15 changed paths only",I.compare.files.length===15&&I.compare.files.every(x=>expected.get(x.filename)===x.status));
 check("actual baseline ancestor",I.compare.status==="ahead"&&I.compare.behind_by===0&&I.compare.merge_base_commit.sha===I.baseline_commit);
 check("readiness all4 acceptance and object fields null",ready.targets.length===4&&ready.targets.every(x=>x.native_acceptance===null&&x.object===null)&&["source_commit","activation_base","root_control_review","independent_control_review","new_native_run","new_objects","new_replay_results","new_type_axiom_results"].every(k=>ready.pending[k]===null));
 const rq=contract.required_actual_review_fields;
 check("actual control contract correct4/7/12/7",rq.new_module_count===4&&rq.new_endpoint_count===7&&rq.new_native_stages===12&&rq.old_module_count===7&&rq.target_descriptor_sha256===descriptor);
 check("review bindings require actual complete snapshot",t.bind_control_review.includes('assert review["reviewed_commit"]==scope["source_commit"]')&&t.bind_control_review.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'));
 check("exact unchanged freeze fields",n.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}')&&same(contract.freeze_fields,J(I.baseline["CONTROL_REVIEW_CONTRACT.json"]).freeze_fields));
 check("historical2/4 and3/6 records not enlarged approval",contract.original_two_module_review.scope.includes("does not approve")&&contract.original_three_module_packet.scope.includes("not approval"));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-head749-independent-control-static-checks-v1",status:failures.length?"FAIL":"PASS",reviewed_commit:I.reviewed_commit,baseline_commit:I.baseline_commit,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,details,execution:{javascript_static_only:true,python_controller_calls:0,lean_calls:0,accepted_proof_reruns:0,original_validator_calls:0,payload_calls:0}};
}
