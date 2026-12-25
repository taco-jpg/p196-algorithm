function reviewHead74Control(input,U,gitBlob){
 "use strict";
 const checks=[],details={};
 const check=(name,condition,observed=null)=>{checks.push({name,pass:condition===true,observed});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const same=(a,b)=>eq(sort(a),sort(b));
 const clone=v=>JSON.parse(JSON.stringify(v));
 const fp=body=>({bytes:U.utf8encode(body).length,sha256:U.sha256(U.utf8encode(body)),git_blob:gitBlob(U.utf8encode(body))});
 const json=r=>JSON.parse(r.content);
 const canonical=v=>JSON.stringify(sort(v)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const P=input.prefix;
 const base=input.baseline,current=input.current;
 const C="prepare_head312_fourth_gate.py",W="research-serotine95-head312-fourth.yml.txt";
 const b=base[C].content,n=current[C].content;
 const d=json(current["HEAD74_EXTENSION_DELTA.json"]),fn=json(current["HEAD74_FUNCTION_BINDINGS.json"]);
 const s0=json(base["scope.json"]),s=json(current["scope.json"]),p0=json(base["PROJECT_CLOSURE.json"]),p=json(current["PROJECT_CLOSURE.json"]);
 const inv0=json(base["FULL_TYPE_INVENTORY.json"]),inv=json(current["FULL_TYPE_INVENTORY.json"]);
 const contract0=json(base["CONTROL_REVIEW_CONTRACT.json"]),contract=json(current["CONTROL_REVIEW_CONTRACT.json"]);
 const dirs={base:Object.fromEntries(input.baseDirectory.map(x=>[x.path,x])),current:Object.fromEntries(input.currentDirectory.map(x=>[x.path,x]))};
 function verifyRecord(label,r,metadata){
  const actual=fp(r.content);
  check(label+" complete-body Git identity",actual.git_blob===r.sha,{actual,reported_git:r.sha});
  if(metadata)check(label+" final tree identity",actual.git_blob===metadata.sha&&actual.bytes===metadata.size,{actual,tree:{sha:metadata.sha,size:metadata.size}});
  return actual;
 }
 details.files={};
 for(const [name,r] of Object.entries(base))details.files["baseline/"+name]=verifyRecord("baseline "+name,r,dirs.base[P+"/"+name]);
 for(const [name,r] of Object.entries(current))details.files["current/"+name]=verifyRecord("current "+name,r,dirs.current[P+"/"+name]);
 check("exact immutable baseline",input.baseline_commit==="c266f56ed39357a34d011749ef89cda11dbca6c1"&&d.baseline_commit===input.baseline_commit);
 check("exact complete preparation snapshot",input.reviewed_commit==="cb8cfc0f3569f8c6644b0a9e44417b6a13baf91b");
 function pinMatches(actual,pin){return actual.bytes===pin.bytes&&actual.sha256===pin.sha256&&actual.git_blob===(pin.git_blob||pin.git_blob_sha1);}
 for(const [label,body,pin]of[["baseline controller",b,d.controller.baseline],["current controller",n,d.controller.current],["baseline workflow",base[W].content,d.workflow.baseline],["current workflow",current[W].content,d.workflow.current]])check(label+" delta fingerprint",pinMatches(fp(body),pin));
 function literalSequence(label,before,after,replacements){
  let x=before;const rows=[];
  for(const r of replacements){
   const at=x.indexOf(r.before),count=x.split(r.before).length-1;
   const unique=count===1,offset=at<0?null:U.utf8encode(x.slice(0,at)).length;
   check(label+" unique forward "+r.label,unique,{count,actual_sequential_utf8_offset:offset});
   if(r.offset_before_utf8!==undefined)check(label+" sequential offset "+r.label,offset===r.offset_before_utf8);
   if(!unique)continue;
   const beforeHash=fp(x);
   x=x.slice(0,at)+r.after+x.slice(at+r.before.length);
   rows.push({label:r.label,offset_utf8:offset,before:r.before,after:r.after,before_state:beforeHash,after_state:fp(x)});
  }
  check(label+" whole forward byte equality",x===after);
  let y=after;
  for(const r of replacements.slice().reverse()){
   const count=y.split(r.after).length-1;
   check(label+" unique inverse "+r.label,count===1,{count});
   if(count===1)y=y.replace(r.after,r.before);
  }
  check(label+" whole inverse byte equality",y===before);
  return {replacements:rows,whole_forward:x===after,whole_inverse:y===before};
 }
 check("23 controller literal substitutions",d.controller.replacements.length===23&&d.controller.replacement_count===23);
 check("3 workflow label substitutions",d.workflow.replacements.length===3&&d.workflow.replacement_count===3);
 details.controller_delta=literalSequence("controller",b,n,d.controller.replacements);
 details.workflow_delta=literalSequence("workflow",base[W].content,current[W].content,d.workflow.replacements);
 check("workflow substitutions are display labels only",d.workflow.replacements.every(r=>r.before.startsWith("name:")||/^(Check |Two strict )/.test(r.before)));
 check("workflow commands, permissions, resources and artifact paths unchanged",
  base[W].content.replace(/^(\s*(?:-\s*)?name:).*$/gm,"$1")===current[W].content.replace(/^(\s*(?:-\s*)?name:).*$/gm,"$1"));
 function spans(text,regex){const ms=[...text.matchAll(regex)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));}
 const top0=spans(b,/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/gm),top=spans(n,/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/gm);
 const meth0=spans(top0.NativeGate,/^    def ([A-Za-z_][A-Za-z_0-9]*)\b/gm),meth=spans(top.NativeGate,/^    def ([A-Za-z_][A-Za-z_0-9]*)\b/gm);
 check("26 identical declaration names and order",Object.keys(top).length===26&&eq(Object.keys(top0),Object.keys(top)));
 details.top_level=fn.top_level.map(r=>{
  const before=fp(top0[r.name]),after=fp(top[r.name]),unchanged=top0[r.name]===top[r.name];
  check("top-level span "+r.name,pinMatches(before,r.before)&&pinMatches(after,r.after)&&unchanged===r.byte_identical);
  return{name:r.name,before,after,byte_identical:unchanged};
 });
 check("21 unchanged top-level spans",details.top_level.filter(x=>x.byte_identical).length===21);
 check("only intended five changed top-level spans",same(details.top_level.filter(x=>!x.byte_identical).map(x=>x.name).sort(),["load_scope","bind_control_review","preflight","NativeGate","collect"].sort()));
 check("7 identical NativeGate method names",Object.keys(meth).length===7&&eq(Object.keys(meth0),Object.keys(meth)));
 details.native_methods=fn.NativeGate_methods.map(r=>{
  const before=fp(meth0[r.name]),after=fp(meth[r.name]),unchanged=meth0[r.name]===meth[r.name];
  check("NativeGate span "+r.name,pinMatches(before,r.before)&&pinMatches(after,r.after)&&unchanged===r.byte_identical);
  return{name:r.name,before,after,byte_identical:unchanged};
 });
 check("six NativeGate methods unchanged",details.native_methods.filter(x=>x.byte_identical).length===6);
 check("complete strict NativeGate.stage unchanged",meth.stage===meth0.stage&&fp(meth.stage).bytes===5290);
 const executionChanges=d.controller.replacements.filter(x=>x.label.startsWith("cohort "));
 let ex=meth0.execute;for(const r of executionChanges)ex=ex.replace(r.before,r.after);
 check("execute differs only in three final cardinality receipts",executionChanges.length===3&&ex===meth.execute);
 const oldReview0=top0.preflight.slice(top0.preflight.indexOf("        if index==0:"),top0.preflight.indexOf("        else:\n            assert reviewed[\"schema\"]==\"p196-head117"));
 const newReview0=top.preflight.slice(top.preflight.indexOf("        if index==0:"),top.preflight.indexOf("        elif index==1:"));
 check("Head312 original review parser body unchanged",oldReview0===newReview0);
 const oldReview1=top0.preflight.slice(top0.preflight.indexOf("        else:\n            assert reviewed[\"schema\"]==\"p196-head117"),top0.preflight.indexOf("    for name in CONTROL_FILES:"));
 const newReview1=top.preflight.slice(top.preflight.indexOf("        elif index==1:"),top.preflight.indexOf("        else:\n            assert index==2"));
 check("FourthIncoming parser unchanged apart from explicit index1 selector",oldReview1.replace("        else:","        elif index==1:")===newReview1);
 function diffs(a,b,path=""){
  if(same(a,b))return[];
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){
   const keys=[...new Set([...Object.keys(a),...Object.keys(b)])].sort();
   return keys.flatMap(k=>{const q=path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1");
    if(!Object.hasOwn(a,k))return[{path:q,before:null,after:b[k],operation:"add"}];
    if(!Object.hasOwn(b,k))return[{path:q,before:a[k],after:null,operation:"remove"}];
    return diffs(a[k],b[k],q);
   });
  }
  return[{path,before:a,after:b,operation:"replace"}];
 }
 function applyChanges(value,changes,reverse=false){
  const v=clone(value);for(const r0 of reverse?changes.slice().reverse():changes){
   const r=reverse?{...r0,before:r0.after,after:r0.before,operation:r0.operation==="add"?"remove":r0.operation==="remove"?"add":"replace"}:r0;
   const parts=r.path.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
   let at=v;for(const key of parts.slice(0,-1))at=at[key];const key=parts.at(-1);
   if(r.operation==="remove"){if(Array.isArray(at))at.splice(Number(key),1);else delete at[key];}
   else if(r.operation==="add"&&Array.isArray(at))at.splice(Number(key),0,r.after);
   else at[key]=clone(r.after);
  }return v;
 }
 details.json_deltas={};
 for(const [name,key]of[["scope.json","scope_changes"],["PROJECT_CLOSURE.json","project_changes"],["FULL_TYPE_INVENTORY.json","type_inventory_changes"],["CONTROL_REVIEW_CONTRACT.json","review_contract_changes"]]){
  const a=json(base[name]),z=json(current[name]),actual=diffs(a,z),declared=d[key];
  check(name+" exact structural delta",same(actual.sort((a,b)=>a.path.localeCompare(b.path)),declared.slice().sort((a,b)=>a.path.localeCompare(b.path))),{count:actual.length,paths:actual.map(x=>x.path)});
  const forward=applyChanges(a,declared),reverse=applyChanges(z,declared,true);
  check(name+" complete forward structure",same(forward,z));
  check(name+" complete inverse structure",same(reverse,a));
  check(name+" complete forward text",JSON.stringify(forward,null,2)+"\n"===current[name].content);
  check(name+" complete inverse text",JSON.stringify(reverse,null,2)+"\n"===base[name].content);
  details.json_deltas[name]={actual,count:actual.length,forward_text:JSON.stringify(forward,null,2)+"\n"===current[name].content,inverse_text:JSON.stringify(reverse,null,2)+"\n"===base[name].content};
 }
 check("exact original two target descriptors preserved",same(s.targets.slice(0,2),s0.targets));
 check("original four type inventory entries preserved",same(inv.types.slice(0,4),inv0.types)&&inv.endpoint_count===6);
 check("seven complete old module descriptors unchanged",same(p.old_modules,p0.old_modules)&&p.old_modules.length===7);
 check("old import restoration adapter exact unchanged Git identity",dirs.current[P+"/restore_existing_head312_imports.py"].sha===base["restore_existing_head312_imports.py"].sha);
 check("legacy imports exact unchanged Git identity",dirs.current[P+"/LEGACY_IMPORTS.json"].sha===base["LEGACY_IMPORTS.json"].sha);
 check("original graft inventory exact unchanged Git identity",dirs.current[P+"/ORIGINAL_GIT_BINDINGS.json"].sha===base["ORIGINAL_GIT_BINDINGS.json"].sha);
 const targetSHA=U.sha256(U.utf8encode(canonical(s.targets)));
 check("canonical complete target descriptor SHA",targetSHA==="58c4f69d4200b070753ae3fdbcccaaa47f2c3e926b55693ef0ed35577e2debdd"&&n.includes('TARGET_DESCRIPTOR_SHA="'+targetSHA+'"'));
 details.target_descriptor_sha256=targetSHA;
 check("fixed 3 modules,6 endpoints,9 stages,7 old modules",s.new_module_count===3&&s.new_endpoint_count===6&&s.new_native_stages===9&&s.old_module_count===7&&s.targets.length===3&&s.targets.flatMap(t=>t.endpoints).length===6);
 check("scope fail-closed and all four activation/review fields null",s.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 check("same authorized activation branch",s.activation_branch===s0.activation_branch&&n.includes('BRANCH="'+s.activation_branch+'"')&&current[W].content.includes("branches: ["+s.activation_branch+"]"));
 check("no new old proof,tool,trace or ledger credit",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false&&same(s.pending119_dependencies,[]));
 check("exact topological project order",same(p.project_order,[...p.old_modules,...p.new_modules].map(x=>x.module))&&p.project_order.length===10&&new Set(p.project_order).size===10);
 const seen=new Set();const edges=[];
 for(const x of [...p.old_modules,...p.new_modules]){
  const deps=x.imports.filter(y=>y.startsWith("P196."));
  check("closed prior dependency graph "+x.module,same(deps,p.project_edges[x.module])&&deps.every(y=>seen.has(y)),{dependencies:deps});
  seen.add(x.module);edges.push({module:x.module,dependencies:deps});
 }
 check("Head74 uses exactly the preceding two new modules",same(s.targets[2].imports,s.targets.slice(0,2).map(x=>x.module)));
 check("new dependency requires prior full acceptance",meth.direct_dependencies.includes('assert module in self.accepted, "new import has not completed its own expanded audit"')&&meth.direct_dependencies.includes('check(CONTEXT/module_path(module,".olean"),result[module]["sha256"],result[module]["bytes"])'));
 check("source-stage audit precedes acceptance",meth.execute.indexOf('audited=self.stage(index,"audit",target)')<meth.execute.indexOf('self.accepted[module]=accepted')&&meth.execute.includes("assert audit_axioms==compile_axioms"));
 details.graph=edges;
 function treeMap(){
  const m={};for(const x of input.currentDirectory)if(x.type==="file")m[x.path]={sha:x.sha,size:x.size};
  for(const [key,sub]of[["original91","original91"],["sources","sources"],["reviews","reviews"]]){
   const tree=input.trees[key];check("complete metadata tree "+sub,tree.truncated===false);
   for(const x of tree.tree)if(x.type==="blob")m[P+"/"+sub+"/"+x.path]={sha:x.sha,size:x.size};
  }return m;
 }
 const meta=treeMap(),grafts=json(base["ORIGINAL_GIT_BINDINGS.json"]);
 check("59 original graft records",grafts.grafts.length===59&&grafts.original_payload_downloads===0);
 details.grafts=grafts.grafts.map(x=>{
  const actual=meta[P+"/"+x.path],pass=!!actual&&actual.sha===x.git_blob&&actual.size===x.bytes;
  check("original graft metadata "+x.path,pass,{expected_git:x.git_blob,expected_bytes:x.bytes,actual});
  return{...x,actual_tree:actual,metadata_identity_verified:pass,payload_refetched:false};
 });
 check("original91 subtree unchanged",dirs.base[P+"/original91"].sha===input.trees.original91.sha&&dirs.current[P+"/original91"].sha===input.trees.original91.sha);
 for(const name of json(current["HEAD74_PREPARATION_MANIFEST.json"]).additional_original_files_unchanged){
  const a=dirs.base[P+"/"+name],z=dirs.current[P+"/"+name];
  check("historical original file unchanged "+name,!!a&&!!z&&a.sha===z.sha&&a.size===z.size);
 }
 details.targets=[];
 for(let i=0;i<3;i++){
  const t=s.targets[i],r=input.targets[i],review=json(r.review);
  const binding={index:i,module:t.module,endpoints:t.endpoints,review_origin:t.original_source_review,roles:{}};
  for(const role of["source","audit","review"]){
   const path=role==="review"?P+"/"+t.original_source_review.local_file:t[role+"_path"];
   const actual=verifyRecord("target"+i+" "+role,r[role],meta[path]);
   const pin=role==="review"?t.original_source_review:{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
   check("target"+i+" "+role+" exact scope pin",pinMatches(actual,pin));
   const snap=input.sourceSnapshot.find(x=>x.path===path);
   check("target"+i+" "+role+" source-only snapshot body identity",!!snap&&snap.sha===actual.git_blob&&snap.size===actual.bytes);
   binding.roles[role]={path,...actual};
  }
  check("target"+i+" imports exact",same([...r.source.content.matchAll(/^\s*import ([^\r\n]+)$/gm)].map(x=>x[1].trim()),t.imports));
  check("target"+i+" imported audit imports target only",same([...r.audit.content.matchAll(/^\s*import ([^\r\n]+)$/gm)].map(x=>x[1].trim()),[t.module]));
  const sourceQueries=[...r.source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const auditQueries=[...r.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("target"+i+" actual source and audit queries",same(sourceQueries,t.source_axiom_commands)&&same(auditQueries,t.audit_axiom_commands)&&same(sourceQueries,auditQueries));
  check("target"+i+" queries resolve exact endpoints",same(i===2?sourceQueries:sourceQueries.map(x=>t.module+"."+x),t.endpoints));
  const examples=[...r.audit.content.matchAll(/^example\b/gm)];
  check("target"+i+" exact expanded audit count",examples.length===t.explicit_imported_types&&examples.length===t.endpoints.length);
  if(i===0){
   check("original Head312 parser accepts genuine schema and exact origin",review.schema==="p196-head312-matrix-composed-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&same(review.endpoints,t.endpoints));
   check("original Head312 unweakened review findings",same(review.concrete_source_api_or_type_blockers,[])&&same(review.requested_source_corrections,[])&&review.full_expanded_type_assertions.length===3&&review.native.source_edits===0&&same(review.expanded_imported_audit,review.audit));
   for(const role of["source","audit"]){const e=review[role];check("original Head312 review "+role+" pins",e.path===t[role+"_origin_path"]&&pinMatches(fp(r[role].content),e));}
  }else if(i===1){
   check("original FourthIncoming parser accepts genuine schema and origin",review.schema==="p196-head117-fourth-incoming-independent-source-api-review-v1"&&review.status==="PASS_ONE_COMPLETE_TYPE_SCALAR_AND_PHYSICAL_SOURCE_REVIEW_NATIVE_PENDING"&&review.immutable_commit===t.source_origin_commit&&same([review.endpoint],t.endpoints));
   check("original FourthIncoming full-type and blocker contract",same(review.concrete_mathematical_or_api_gaps,[])&&same(review.source_corrections_requested,[])&&Object.values(review.full_type_comparison.checks).every(x=>x===true)&&review.public_contract.source_and_audit_premises_token_identical===true&&review.endpoint_inventory.full_typed_imported_examples===1&&review.endpoint_inventory.check_directives_counted_as_full_type_audit===false);
   for(const[role,key]of[["source","Head117FourthIncoming.lean.txt"],["audit","ImportedAudit.lean.txt"]])check("original FourthIncoming review "+role+" pins",pinMatches(fp(r[role].content),review.inputs[key]));
  }else{
   check("Head74 original source and audit complete copies",r.source.content===input.originals.source.content&&r.audit.content===input.originals.audit.content);
   check("Head74 genuine review complete copy",r.review.content===input.originals.review.content&&r.review.sha===input.originals.review.sha);
   check("Head74 new parser exact schema,status,origin,module,endpoints",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&same(review.endpoints,t.endpoints));
   check("Head74 parser exact no-blocker and no-native status",same(review.blockers,[])&&review.checks_failed===0&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
   for(const role of["source","audit"]){const e=review[role];check("Head74 review "+role+" origin and pin",e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&pinMatches(fp(r[role].content),e));}
   const publicTypes={},expanded={};
   for(const match of r.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const name=t.module+"."+match[1];publicTypes[name]=r.source.content.slice(match.index+match[0].length,r.source.content.indexOf(":=",match.index+match[0].length)).trim();}
   for(let j=0;j<examples.length;j++){const match=examples[j];expanded[t.endpoints[j]]=r.audit.content.slice(match.index+match[0].length,r.audit.content.indexOf(":=",match.index+match[0].length)).trim();}
   check("Head74 exact public endpoint inventory",same(Object.keys(publicTypes).sort(),t.endpoints.slice().sort()));
   check("Head74 complete public/audit types byte equal",same(publicTypes,expanded)&&same(publicTypes,review.full_public_types)&&same(expanded,review.full_expanded_types));
   for(let j=0;j<2;j++){
    const name=t.endpoints[j],v=inv.types[4+j];
    check("Head74 full type inventory "+j,v.module===t.module&&t.module+"."+v.name===name&&v.full_public_type===publicTypes[name]&&v.full_expanded_type===expanded[name]&&v.full_expanded_imported_type===expanded[name]&&v.full_type_utf8_bytes===U.utf8encode(publicTypes[name]).length&&v.byte_exact_full_type_match===true,{bytes:U.utf8encode(publicTypes[name]).length});
   }
   check("Head74 exact imported argument order",r.audit.content.includes("three_step_head74_third_support s L ha h0 h1")&&r.audit.content.includes("actual196_head74_third_support t q W ht hq h0 h1"));
   binding.full_public_types=publicTypes;binding.full_expanded_types=expanded;binding.audit_arguments=[["s","L","ha","h0","h1"],["t","q","W","ht","hq","h0","h1"]];
  }
  details.targets.push(binding);
 }
 const policies=[
  ['strict flags','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'],
  ['memory cap','CAP=8*1024**3'],['aggregate budget','BUDGET=1200'],
  ['allowed axioms','ALLOWED={"propext","Classical.choice","Quot.sound"}'],
  ['unchanged official verifier','VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"'],
  ['same-object checker command','command=[self.checker,"-v",module]'],
  ['all old files frozen','"old_source_object_files_unchanged":14'],
  ['null standalone trace and key','"trace":None,"canonical_replay_key":None'],
  ['new imports fully audited','assert module in self.accepted, "new import has not completed its own expanded audit"'],
  ['target objects initially absent','assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)'],
  ['no trace in isolated context','assert not list(CONTEXT.rglob("*.trace"))'],
  ['no ledger in isolated context','assert not list(CONTEXT.rglob("kernel-replay-ok.json"))']
 ];
 for(const[label,needle]of policies)check("preserved policy "+label,b.includes(needle)&&n.includes(needle));
 check("workflow execution budget and affinity preserved",current[W].content.includes("ulimit -v 8388608")&&current[W].content.includes("ulimit -t 1200")&&current[W].content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&current[W].content.includes("cancel-in-progress: false"));
 check("no new active owned workflow in preparation",same(input.workflows.filter(x=>/^research-serotine95-.*\.yml$/.test(x.name)).map(x=>x.name),["research-serotine95-metadata.yml"]));
 const expected=new Map([
  [".github/workflows/research-serotine95-fourth-pair-arithmetic.yml","removed"],
  ...["CHECKPOINT.md","CONTROL_REVIEW_CONTRACT.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","READINESS.json","ROOT_REVIEW_CONTINUATION.json",C,W,"scope.json"].map(x=>[P+"/"+x,"modified"]),
  ...["HEAD74_EXTENSION_DELTA.json","HEAD74_FUNCTION_BINDINGS.json","HEAD74_PREPARATION_MANIFEST.json","HEAD74_READBACK_RECEIPT.json","HEAD74_STATIC_COMPATIBILITY.json","reviews/Head74.COMBINED_REVIEW.json","sources/Head74ImportedAudit.lean.txt","sources/OuterSevenFourThirdSupport.lean.txt"].map(x=>[P+"/"+x,"added"])
 ]);
 const files=input.compare.files;
 check("complete 18-path actual preparation diff",files.length===18&&expected.size===18&&files.every(x=>expected.get(x.filename)===x.status));
 check("baseline is actual preparation ancestor",input.compare.status==="ahead"&&input.compare.behind_by===0&&input.compare.merge_base_commit.sha===input.baseline_commit);
 const ready=json(current["READINESS.json"]),continuation=json(current["ROOT_REVIEW_CONTINUATION.json"]);
 check("genuine native-pending readiness for all three targets",ready.targets.length===3&&ready.targets.every(x=>x.native_acceptance===null&&x.object===null)&&ready.pending.source_commit===null&&ready.pending.activation_base===null&&ready.pending.root_control_review===null&&ready.pending.independent_control_review===null);
 check("old root report not misrepresented as extension approval",continuation.original_review_does_not_approve_extension===true&&continuation.original_review_scope.modules===2&&continuation.original_review_scope.endpoints===4&&continuation.root_control_review===null);
 check("new control contract has exact 3/6/9/7 and descriptor",contract.required_actual_review_fields.new_module_count===3&&contract.required_actual_review_fields.new_endpoint_count===6&&contract.required_actual_review_fields.old_module_count===7&&contract.required_actual_review_fields.new_native_stages===9&&contract.required_actual_review_fields.target_descriptor_sha256===targetSHA);
 check("review must bind complete current control snapshot",top.bind_control_review.includes('assert review["reviewed_commit"]==scope["source_commit"]')&&top.bind_control_review.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'));
 check("only existing authorized freeze fields mutable",n.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}')&&same(contract.freeze_fields,contract0.freeze_fields));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-head74-independent-static-checks-v1",status:failed.length?"FAIL":"PASS",reviewed_commit:input.reviewed_commit,baseline_commit:input.baseline_commit,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,details,execution:{pure_javascript_static:true,python_controller_calls:0,lean_calls:0,original_validator_calls:0,artifact_payload_downloads:0,accepted_proof_reruns:0}};
}
