return function(H,T,sourceRaw,externalRawByRole){
"use strict";
const source=JSON.parse(sourceRaw),checks=[],models=[];
function need(ok,label){if(!ok)throw Error(label);checks.push({label,status:"PASS"});}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
function equal(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function exact(a,b,label){need(equal(a,b),label);}
function pin(raw){return H.pin(raw);}
function defs(raw){const lines=raw.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^( *)def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(!m)continue;const indent=m[1].length;let j=i+1;for(;j<lines.length;j++){if(lines[j].trim()==="")continue;if(lines[j].match(/^ */)[0].length<=indent)break;}out[m[2]]=lines.slice(i,j).join("\n").replace(/\n+$/,"")+"\n";}return out;}
need(source.schema==="p196.public-graph-probe.consolidation.SOURCE.v1","Exact SOURCE schema");
const R=source.records,roles=Object.keys(R).sort(),text=role=>R[role].complete_utf8,read=role=>JSON.parse(text(role));
exact(roles,source.required_roles.slice().sort(),"Complete inline roles");need(roles.length===source.record_count,"Inline count");
for(const role of roles){need(typeof text(role)==="string","Whole UTF8 "+role);exact(pin(text(role)),R[role].identity,"Whole identity "+role);}
exact(Object.keys(externalRawByRole).sort(),Object.keys(source.external_records).sort(),"Exact external roles");
for(const[role,id]of Object.entries(source.external_records)){need(typeof externalRawByRole[role]==="string","Whole external "+role);exact(pin(externalRawByRole[role]),id,"External identity "+role);}
const input=read("input-after"),oldInput=read("input-before"),selection=read("selection-after"),manifest=read("manifest-after"),map=read("file-map"),corr=read("correspondence");
const rootSource=JSON.parse(externalRawByRole["Root-physical-SOURCE"]),rootActual=JSON.parse(externalRawByRole["Root-physical-ACTUAL"]);
const commit=read("fresh-physical-commit"),root=read("fresh-physical-root"),extension=read("Root-physical-extension");
exact(input.snapshot,{commit:"e5e6b6c1298d8c0dde84f6208f00c23462e778c8",tree:"9e6e3c90aa44d8a88c15b58792ea571b7c75a470",lean_tree:"3492e195e0398a5d5641fdb206329323c7e1e875"},"Exact current source");
for(const baseline of [oldInput.snapshot,selection.original_source_snapshot,read("baseline-shared-input").snapshot])exact(input.baseline_snapshot,baseline,"Literal012e baseline");
exact(input.baseline_four_plan,read("baseline-shared-input").closed_prefix_schedule.literal_four_plan,"Measured012e four-plan");
need(input.baseline_four_plan.git_blob==="7e759b425fefbd55ec6547d9a6b7d6c2ae989c09","No pre64 plan substitution");
need(input.baseline_graph_sha256===oldInput.unchanged_original_graph_sha256,"Known baseline graph");
exact(input.repair_selection,R["selection-after"].identity,"Whole current selection");
exact(input.baseline_history.prior64_selection,R["selection-before"].identity,"Prior64 historical selection");
need(input.repair_selection.git_blob!==input.baseline_history.prior64_selection.git_blob,"No old64 current-afterimage reuse");
for(const[k,role]of [["exact_physical_SOURCE","Root-physical-SOURCE"],["exact_physical_ACTUAL","Root-physical-ACTUAL"]])exact(input[k],source.external_records[role],"Root physical pin "+k);
exact(input.Root_transition,R["Root-physical-extension"].identity,"Root transition identity");
exact(input.resource_limits,oldInput.resource_limits,"All original resource bounds literal");
exact(input.preserved_future_requirements,oldInput.preserved_future_requirements,"All native/replay/audit guards literal");
exact(input.partition_counts,[4,8,16,32],"Finite comparison counts");
for(const[k,v]of Object.entries({expected_modules:7492,expected_lean_files:8182,expected_selected_files:8183,native_execution:false,private_restore:false,remote_ref_writes:false,original_Actions_endpoint_requests:0,Serotine_ownership_granted:false,new_schedule_activation:null,compiler_product_restore:null,Root_native_acceptance:null,expected_current_graph:null,expected_current_four_plan:null,expected_current_shared_plan:null,expected_current_shared_counts:null}))exact(input[k],v,"Current qualification "+k);
need(commit.sha===input.snapshot.commit&&commit.tree.sha===input.snapshot.tree,"Fresh commit/root");
exact(commit.parents.map(r=>r.sha),[input.exact_source_parent],"Sole physical parent");
need(root.sha===input.snapshot.tree&&root.truncated===false&&T(H,root.tree).sha===root.sha,"Fresh whole native root");
need(root.tree.find(r=>r.path==="lean").sha===input.snapshot.lean_tree,"Current Lean root");
exact(rootSource.base,rootActual.base,"Root source/actual base");
need(rootSource.root===root.sha&&rootSource.lean_after===input.snapshot.lean_tree&&rootSource.lean_before===input.baseline_snapshot.lean_tree,"Root exact Lean pair");
need(rootSource.files===109990&&rootActual.files===109990,"Exact physical count");
need(rootActual.active_Lean===input.snapshot.lean_tree&&rootActual.whole_tree_inverse===true,"Root physical inverse");
need(rootActual.commit.complete_provider_utf8===text("fresh-physical-commit"),"Fresh actual commit body");
exact(rootSource.source.identity,input.semantic_SOURCE,"Semantic SOURCE pin");exact(pin(rootSource.source.body),input.semantic_SOURCE,"Whole nested semantic SOURCE");
need(rootSource.canonical_public_proofs_literal===true&&rootSource.registered_endpoint_domain_unchanged===true,"Root semantic boundaries");
need(rootActual.new_graph===null&&rootActual.compile===null&&rootActual.native_acceptance===false,"No graph/native credit");
exact(extension.target,{commit:commit.sha,tree:root.sha},"Extension target");exact(extension.physical_adoption,input.exact_physical_ACTUAL,"Extension adoption");
exact(rootSource.operations,rootActual.operations,"Source/actual operations");exact(extension.operations,rootSource.operations,"Extension operations");
exact(rootSource.operations,selection.operations.map(r=>({operation:r.operation,path:r.path,before:{mode:r.before.mode,type:"blob",git_blob:r.before.git_blob,bytes:r.before.bytes},after:{mode:r.after.mode,type:"blob",git_blob:r.after.git_blob,bytes:r.after.bytes}})),"Exact2M tuple join");
need(rootActual.actual_changed_directories.length===10,"Ten complete current directory providers");
for(const row of rootActual.actual_changed_directories){exact(pin(row.provider.complete_provider_utf8),row.provider.identity,"Directory bytes "+row.path);const p=JSON.parse(row.provider.complete_provider_utf8);need(p.truncated===false&&T(H,p.tree).sha===p.sha,"Directory native hash "+row.path);}
for(const row of rootSource.whole_inverse.recipes)need(T(H,row.whole_before_entries).sha===row.before&&T(H,row.whole_after_entries).sha===row.after,"Whole inverse recipe "+row.path);

need(corr.whole_pairs===6&&corr.spans===30&&corr.pairs.reduce((n,p)=>n+p.steps.length,0)===30,"Six whole pairs/thirty spans");
for(const p of corr.pairs){
 exact(p.before,R[p.before_role].identity,"Pair before "+p.role);exact(p.after,R[p.after_role].identity,"Pair after "+p.role);
 let value=text(p.before_role);
 for(const step of p.steps){exact(pin(value),step.before,"Step before "+p.role+"/"+step.label);need(value.slice(step.offset_utf16,step.offset_utf16+step.old_utf8.length)===step.old_utf8,"Removed span "+p.role+"/"+step.label);value=value.slice(0,step.offset_utf16)+step.new_utf8+value.slice(step.offset_utf16+step.old_utf8.length);exact(pin(value),step.after,"Step after "+p.role+"/"+step.label);}
 need(value===text(p.after_role),"Whole forward "+p.role);
 for(const step of p.steps.slice().reverse()){need(value.slice(step.offset_utf16,step.offset_utf16+step.new_utf8.length)===step.new_utf8,"Inverse span "+p.role+"/"+step.label);value=value.slice(0,step.offset_utf16)+step.old_utf8+value.slice(step.offset_utf16+step.new_utf8.length);}
 need(value===text(p.before_role),"Whole inverse "+p.role);
}
const fileRoles={"public_common.py":"common","public_products.py":"products","lean_source.py":"lexical","public_schedule.py":"shared-schedule","repair_selection.json":"selection-after","probe_input.json":"input-after","public_graph_probe.py":"probe-after","test_public_graph_probe.py":"cases-after"};
exact(Object.keys(manifest.files).sort(),Object.keys(fileRoles).sort(),"Exact eight controls");
for(const[name,role]of Object.entries(fileRoles))exact(manifest.files[name],R[role].identity,"Runtime body "+name);
need(manifest.owned_python_cases===32&&manifest.native_executed===false&&manifest.Root_activation===null,"Manifest scope");
const counts={};for(const row of map.files){counts[row.operation]=(counts[row.operation]||0)+1;exact(row.after,R[row.source_role].identity,"Map whole body "+row.path);need(row.mode==="100644","Map ordinary mode "+row.path);}
exact(counts,{A:1,M:6,UNCHANGED:3},"Exact1A6M delta");exact(map.required_delta,{A:1,M:6,D:0},"No deletions");
exact(map.source_snapshot,input.snapshot,"Map source");
exact(map.owned_python_cases,{literal_prior:24,new:8,total:32,executed:null},"Current32 remain unrun");
const beforeDefs=defs(text("probe-before")),afterDefs=defs(text("probe-after")),changed=["__init__","analyze","diagnostic_summary","fixtures"];
exact(Object.keys(beforeDefs).filter(k=>beforeDefs[k]!==afterDefs[k]).sort(),changed.slice().sort(),"Only four prior functions change");
for(const name of Object.keys(beforeDefs).filter(k=>!changed.includes(k)))need(beforeDefs[name]===afterDefs[name],"Literal prior function "+name);
const casesBefore=defs(text("cases-before")),casesAfter=defs(text("cases-after")),oldCases=Object.keys(casesBefore).filter(k=>/^test\d+_/.test(k)).sort(),newCases=Object.keys(casesAfter).filter(k=>/^test\d+_/.test(k)).sort();
need(oldCases.length===24&&newCases.length===32,"Exact case domains");
for(const name of oldCases)need(casesBefore[name]===casesAfter[name],"Literal prior case "+name);
for(let n=25;n<=32;n++)need(newCases.filter(k=>k.startsWith("test"+n+"_")).length===1,"Exact added case"+n);
const probe=text("probe-after");
for(const guard of [
 'type(value["bytes"]) is int','type(value["sha256"]) is str','type(value["git_blob"]) is str',
 'set(value)=={"mode","bytes","sha256","git_blob"}','==[CONSOLIDATION_PATH,CONSOLIDATION_REGISTRY]',
 'C.encoded(files[path])==C.encoded(expected)',
 'C.encoded(previous[CONSOLIDATION_PATH]["identity"])==C.encoded(canonical["identity"])',
 'current_tree==current["lean_tree"] and baseline_tree==baseline["lean_tree"]',
 'graph.get(CONSOLIDATION_MODULE)==[CANONICAL_MODULE]','and graph.get(CANONICAL_MODULE)==[]',
 'P.plan(set(before_graph),before_graph,before_weights)',
 'self.config["baseline_graph_sha256"]','self.config["baseline_four_plan"]','shared=S.plan(modules,graph,weights)',
 'shared["duplicated_compilation_memberships"]==0','"current_shared_plan":C.file_pin(self.evidence/"current-shared-plan.json",OUTPUT_FILE_CAP)',
 '"baseline_input_inverse":C.file_pin(self.evidence/"baseline-input-inverse.json",OUTPUT_FILE_CAP)',
 'OWNED_CASE_COUNT=32','len(modules)==self.config["expected_modules"]',
 'C.need(C.pin(raw)==self.before[name]["identity"],"Whole source while parsing imports")',
 'C.need(len(C.encoded(value))<=1048576,"Complete bounded stdout diagnostic")'])need(probe.includes(guard),"Exact source guard "+guard);
need(!afterDefs.analyze.includes("original_weights(")&&!afterDefs.analyze.includes(",64)"),"Old64 inverse absent from current path");
need(afterDefs.analyze.indexOf("consolidation_baseline(")<afterDefs.analyze.indexOf("current=P.plan(")&&afterDefs.analyze.indexOf("current=P.plan(")<afterDefs.analyze.indexOf("shared=S.plan("),"Baseline then current then shared derivation");
const libs=JSON.parse(probe.match(/LIBRARY_PINS=(\{[^\n]+\})\n/)[1]);
for(const name of ["public_common.py","public_products.py","lean_source.py","public_schedule.py"])exact(libs[name],manifest.files[name],"Whole library "+name);
exact(input.shared_planner,R["shared-schedule"].identity,"Literal shared planner selection");
need(text("shared-schedule").includes("COMMON_BATCHES = 32")&&text("shared-schedule").includes("DOWNSTREAM_GROUPS = 4"),"Maintained shared shape");
const workflow=text("workflow-after"),mPin=R["manifest-after"].identity;
need(workflow.includes("expected="+JSON.stringify(mPin))&&workflow.includes("--manifest-sha256 "+mPin.sha256),"Workflow manifest closure");
need(workflow.includes("ref: "+input.snapshot.commit),"Current exact checkout");
for(const guard of ["contents: read","persist-credentials: false","cancel-in-progress: false",".github/workflows/public-native-graph-probe.yml",".github/public-native-graph-probe/**","timeout-minutes: 30","timeout-minutes: 27","ulimit -v 8388608","ulimit -s 65536","ulimit -t 1560","timeout --signal=TERM --kill-after=15s 1530s","if: always()","retention-days: 30",'if len(body)>1048576 or pin(body)!=identity','ast.parse(body.decode("utf-8"),filename=name)'])need(workflow.includes(guard),"Workflow guard "+guard);
for(const forbidden of ["actions/cache","gh run","curl ","contents: write","git push","workflow_dispatch","/artifacts/","/jobs/"])need(!workflow.includes(forbidden),"No extra authority "+forbidden);
need(text("cases-after").includes("if len(names)!=32")&&text("cases-after").includes('"expected":32'),"Strict method and report count");

const f=read("qualified-model-fixtures");
function strict(v){if(!v||typeof v!=="object"||Array.isArray(v)||!equal(Object.keys(v).sort(),["bytes","git_blob","sha256"])||!Number.isInteger(v.bytes)||v.bytes<0||v.bytes>67108864||typeof v.sha256!=="string"||!/^[0-9a-f]{64}$/.test(v.sha256)||typeof v.git_blob!=="string"||!/^[0-9a-f]{40}$/.test(v.git_blob))throw Error("typed identity");return v;}
function tree(files){
 const dirs=new Map([["",new Map()]]);let total=0,count=0;
 for(const[name,p]of Object.entries(files).sort(([a],[b])=>a<b?-1:a>b?1:0)){
  strict(p);total+=p.bytes;if(total>536870912)throw Error("aggregate");
  if(typeof name!=="string"||name.startsWith("/")||name.split("/").some(q=>q===""||q==="."||q==="..")||/[\\\x00-\x1f]/.test(name)||!(name.startsWith("lean/")||name==="tools/lean_source.py"))throw Error("path");
  if(name==="tools/lean_source.py")continue;count++;const parts=name.slice(5).split("/");
  for(let i=0;i<parts.length-1;i++){
   const dir=parts.slice(0,i).join("/"),child=parts[i],next=parts.slice(0,i+1).join("/");
   const e=dirs.get(dir).get(child);if(e&&e.type!=="tree")throw Error("collision");
   if(!e)dirs.get(dir).set(child,{path:child,mode:"040000",type:"tree",child:next});
   if(!dirs.has(next))dirs.set(next,new Map());
  }
  const dir=parts.slice(0,-1).join("/"),last=parts.at(-1);if(dirs.get(dir).has(last))throw Error("collision");
  dirs.get(dir).set(last,{path:last,mode:"100644",type:"blob",sha:p.git_blob});
 }
 if(!count)throw Error("empty");
 const hashes=new Map();
 for(const dir of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){
  const entries=[...dirs.get(dir).values()].map(r=>r.type==="tree"?{path:r.path,mode:r.mode,type:r.type,sha:hashes.get(r.child)}:r);
  hashes.set(dir,T(H,entries).sha);
 }
 return hashes.get("");
}
function model(name,fn,refusal=false){let value=null,error=null;try{value=fn();}catch(e){error=String(e.message||e);}need(refusal?error!==null:error===null,"Qualified JS model "+name);models.push({name,status:"PASS",expected_refusal:refusal,error,value,qualification:"Finite JavaScript model only. No Python, full current graph, Lean or runtime acceptance."});}
model("complete current fixture tree",()=>{const r=tree(f.files);if(r!==f.roots.after)throw Error("tree");return r;});
model("complete baseline fixture tree",()=>{const r=tree(f.baseline);if(r!==f.roots.before)throw Error("tree");return r;});
model("Git byte ordering",()=>{const r=tree({"lean/a.b":pin("x"),"lean/a/z":pin("y"),"lean/z":pin("z"),"tools/lean_source.py":pin("unused")});if(r!==f.roots.order)throw Error("tree");return r;});
for(const[name,key,v]of [["bool bytes","bytes",true],["fraction bytes","bytes",1.5],["negative bytes","bytes",-1],["numeric SHA","sha256",123],["numeric blob","git_blob",123],["overflow bytes","bytes",67108865]])model(name,()=>strict({...pin("x"),[key]:v}),true);
model("file directory collision",()=>tree({"lean/a":pin("x"),"lean/a/z":pin("y")}),true);
model("path traversal",()=>tree({"lean/a/../z":pin("x")}),true);
model("wrong domain",()=>tree({"tools/unselected.py":pin("x")}),true);
model("extra leaf changes root",()=>{const r=tree({...f.files,"lean/P196/Extra.lean":pin("extra")});if(r===f.roots.after)throw Error("same");return r;});
model("wrong before changes inverse",()=>{const files=JSON.parse(JSON.stringify(f.baseline)),path=selection.operations[1].path;files[path]={...files[path],git_blob:"0".repeat(40)};const r=tree(files);if(r===f.roots.before)throw Error("same");return r;});
const semantic=JSON.parse(rootSource.source.body),canonicalBody=semantic.records["canonical-source"].complete_utf8,compatBody=semantic.records["compatibility-after"].complete_utf8;
model("canonical whole identity",()=>{const p=pin(canonicalBody);if(!equal(p,selection.canonical_implementation.identity))throw Error("canonical");return p;});
model("substantive import and seven queries",()=>{if(!compatBody.startsWith("import P196.Nondecimal.GeneralBase.OverflowBirths.BaseBirths\n"))throw Error("import");if((compatBody.match(/^#print axioms /gm)||[]).length!==7)throw Error("queries");return {whole:pin(compatBody),queries:7};});
need(models.length===16,"Exact qualified model domain");
need(source.Python_executed===false&&source.native_executed===false&&source.Root_activation===null,"No actual execution or activation");
return {schema:"p196.public-graph-probe.consolidation.source-replay.v1",status:"PASS_SOURCE_AND_FINITE_MODELS_ONLY",SOURCE:pin(sourceRaw),
 inline_records:roles.length,external_records:Object.keys(externalRawByRole).length,condition_count:checks.length,qualified_JS_models:models.length,
 whole_pairs:6,inverse_spans:30,literal_prior_test_methods:24,current_owned_python_cases:32,literal_prior_probe_functions:21,
 current_physical_snapshot:input.snapshot,baseline_snapshot:input.baseline_snapshot,current_graph:null,current_four_plan:null,current_shared_plan:null,
 Python_executed:false,native_executed:false,Root_activation:null,checks,models,
 qualification:"Source, whole correspondence and exact physical pins only. Current32 Python cases, full current graph, all7492 fresh same-object official replays and five audits remain pending."};
};
