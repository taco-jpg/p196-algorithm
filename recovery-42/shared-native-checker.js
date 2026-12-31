return function(H,T,sourceRaw){
 "use strict";
 const checks=[],models=[],need=(value,label,detail=null)=>{checks.push({label,pass:Boolean(value),detail});if(!value)throw Error("CHECK:"+label);};
 const stable=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(raw,want,label)=>need(eq(H.pin(raw),want),label);
 const S=JSON.parse(sourceRaw),R=S.records;
 need(S.schema==="p196.public-full.shared-stage.SOURCE.v1"&&S.status==="COMPLETE_SOURCE_REVIEW_ONLY","Exact SOURCE schema/status");
 need(S.repository==="taco-jpg/p196-algorithm"&&S.record_count===40&&Object.keys(R).length===40&&S.external_records.length===0,"Complete forty inline records; no external acquisition");
 for(const [role,row] of Object.entries(R)){need(row.role===role&&typeof row.complete_utf8==="string","Whole UTF8 role:"+role);pin(row.complete_utf8,row.identity,"Whole role identity:"+role);}
 const raw=role=>{need(Object.hasOwn(R,role),"Required role:"+role);return R[role].complete_utf8;};
 const parse=role=>JSON.parse(raw(role));
 const expected={
  "current/public_common.py":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9",
  "current/public_products.py":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e",
  "current/public_report.py":"45b0a1654722ff8edaa3aa7e568f8402997fceaf",
  "current/test_public_full.py":"fdb5b902e3651a1b1eb87575b1710eebd64424d4",
  "current/public_full_verify.py":"30db7dffca0453519f73a395ff29130db77a096c",
  "current/public_native_call.py":"c76f7d9f8a2179b2f32b7c829447b1892487c65a",
  "current/public_input.json":"c80de319706a186a8a6a5ad19f9de0521ef9a3bd",
  "current/public_schedule.py":"6a19215153583de096230e270489ca82c6d2795b",
  "current/test_public_schedule.py":"7cae6f23e4ee8d5513b1a174d9c09a6c24497efd",
  "current/public_shared_delivery.py":"a0b91f6d79659a54f6452b18f8e9b3f528143cd7",
  "current/control_manifest.json":"0cdb05034a51da8500aa6608a65fddeae0484632",
  "current/verify-public-p196-shared.yml":"c657d44d83227dc5654d56e0caedd223ff74ecc8",
  "prior/public_full_verify.py":"07a203117181bc229ff25da180f51525c43f6479",
  "prior/public_native_call.py":"b93ce06544dfbb440d8f81b188290dfeeb8a62e5",
  "prior/public_input.json":"81259607171866fdb758ffbb55d8d65de3418b15",
  "prior/workflow.yml":"1f35e28f8e725491d9ac3964e7634372c98f000c",
  "file-map":"addbee795ea90fdc9c2c2c88173bdaf3691f9822",
  "graph-summary":"4e7ee232289ea360d3a0906c7d5d6f70ad44d05f",
  "current64-selection":"848c0e063094938136b6e92222defadeb25a8068"
 };
 for(const [role,sha] of Object.entries(expected))need(R[role].identity.git_blob===sha,"Fixed exact selected identity:"+role);
 const cfg=parse("current/public_input.json"),oldCfg=parse("prior/public_input.json"),C=raw("current/public_common.py"),P=raw("current/public_products.py"),V=raw("current/public_report.py"),D=raw("current/public_full_verify.py"),N=raw("current/public_native_call.py"),A=raw("current/public_schedule.py"),F=raw("current/test_public_schedule.py"),Y=raw("current/verify-public-p196-shared.yml");
 const add=(code,phrases,label)=>{for(const phrase of phrases)need(code.includes(phrase),label+":"+phrase);};
 need(eq(cfg.snapshot,{commit:"012e41c729fff648f3c922a527fa4a77b5ccb566",lean_tree:"c7d8536cafbeb601ecd2b040feb0df7685ab0e61",tree:"62783e60f38403311622e8fba2c663379c1333db"}),"Exact repaired64 snapshot");
 need(eq(S.selection,cfg.snapshot),"SOURCE/current runtime snapshot join");
 for(const field of ["toolchain","lean_commit","lean_native_sha256","checker","installer","expected_modules","expected_registry_fragments","expected_lean_files","expected_input_files","native_files","audits","resource_policy","private_restore","production_ledger_composition","Serotine_ownership_granted","remote_ref_writes","original_Actions_endpoint_requests","execution_result","Root_native_acceptance"])
  need(eq(cfg[field],oldCfg[field]),"Literal prior configuration:"+field);
 need(cfg.expected_modules===7492&&cfg.audits.length===5,"All7492/five audit domain retained");
 need(cfg.public_handoff.max_files===65536&&cfg.public_handoff.max_file_bytes===2147483648&&cfg.public_handoff.max_total_bytes===68719476736,"Unchanged complete product caps");
 need(cfg.public_handoff.partitions===36&&cfg.partitions===36,"Explicit36 compilation batch selection");
 need(eq(cfg.resource_policy,{address_space_bytes:8589934592,cpu_seconds_per_native_call:1200,wall_seconds_per_native_call:1200,stack_bytes:67108864,lean_threads:1,replay_jobs:1,replay_batch_size:1,replay_chunk_size:1,inherited_replay_keys:0,job_wall_seconds:20880,setup_wall_seconds:900,verifier_wall_seconds:18480}),"Unchanged literal native resource policy");
 const contract=parse("source-contract");need(eq(contract.snapshot,cfg.snapshot)&&contract.required_fresh_replays===7492&&contract.required_audits===5&&contract.native_acceptance===null,"Source contract joins and no native grant");
 const corr=parse("correspondence");
 need(corr.pairs.length===2&&corr.pairs[0].ordered_spans.length===13&&corr.pairs[1].ordered_spans.length===4,"Exact two control pairs/seventeen spans");
 for(const pair of corr.pairs){
  const before=raw("prior/"+pair.name),after=raw("current/"+pair.name);pin(before,pair.before,"Pair before:"+pair.name);pin(after,pair.after,"Pair after:"+pair.name);let f=before;
  for(const q of pair.ordered_spans){
   need(q.index===pair.ordered_spans.indexOf(q),"Sequential edit index:"+pair.name+":"+q.index);
   pin(f,q.whole_before,"Complete intermediate before:"+pair.name+":"+q.index);
   pin(q.before,q.before_identity,"Complete old span:"+pair.name+":"+q.index);pin(q.after,q.after_identity,"Complete new span:"+pair.name+":"+q.index);
   need(f.indexOf(q.before)===q.at_utf16&&f.lastIndexOf(q.before)===q.at_utf16&&H.utf8(f.slice(0,q.at_utf16)).length===q.at_utf8,"Unique exact forward offset:"+pair.name+":"+q.index);
   f=f.slice(0,q.at_utf16)+q.after+f.slice(q.at_utf16+q.before.length);pin(f,q.whole_after,"Complete intermediate after:"+pair.name+":"+q.index);
  }
  need(f===after,"Whole forward:"+pair.name);
  for(const q of [...pair.ordered_spans].reverse()){
   need(f.slice(q.at_utf16,q.at_utf16+q.after.length)===q.after,"Exact reverse offset/span:"+pair.name+":"+q.index);
   f=f.slice(0,q.at_utf16)+q.before+f.slice(q.at_utf16+q.after.length);pin(f,q.whole_before,"Whole intermediate inverse:"+pair.name+":"+q.index);
  }
  need(f===before,"Whole original inverse:"+pair.name);
 }
 let inverse=JSON.parse(raw("current/public_input.json"));for(const r of corr.input_pair.replaced_fields){need(eq(inverse[r.field],r.after)&&eq(oldCfg[r.field],r.before),"Declared exact input replacement:"+r.field);inverse[r.field]=r.before;}
 for(const [field,value] of Object.entries(corr.input_pair.added_fields)){need(eq(inverse[field],value),"Declared added input field:"+field);delete inverse[field];}
 need(JSON.stringify(inverse,null,2)+"\n"===raw("prior/public_input.json"),"Complete input textual inverse");
 for(const row of corr.literal_libraries)pin(raw("current/"+row.name),row.identity,"Whole literal antecedent:"+row.name);
 const deps={};for(const n of ["public_native_call.py","public_input.json","public_schedule.py","test_public_schedule.py","public_shared_delivery.py"])deps[n]=R["current/"+n].identity;
 const built=new Function("return ("+raw("controller-builder")+")")()(raw("prior/public_full_verify.py"),deps);
 need(built.driver===D,"Exact controller generation from whole prior source");
 need(eq(built.pairs,corr.pairs[0].ordered_spans.map(p=>({before:p.before,after:p.after}))),"Exact controller generator span domain");
 const pins=JSON.parse(D.split("\n").find(s=>s.startsWith("PINS=")).slice(5)),manifest=parse("current/control_manifest.json"),fileMap=parse("file-map");
 need(eq(Object.keys(manifest.files).sort(),[...Object.keys(pins),"public_full_verify.py"].sort()),"Whole exact current controller dependency domain");
 for(const [name,identity] of Object.entries(manifest.files))pin(raw("current/"+name),identity,"Manifest current complete file:"+name);
 for(const [name,identity] of Object.entries(pins))pin(raw("current/"+name),identity,"Controller fixed dependency:"+name);
 need(fileMap.files.length===12&&new Set(fileMap.files.map(r=>r.path)).size===12&&fileMap.file_count===12,"Twelve exact prospective new paths");
 for(const row of fileMap.files){need(row.mode==="100644"&&(row.path.startsWith(".github/public-p196-shared/")||row.path===".github/workflows/verify-public-p196-shared.yml"),"Narrow path/mode:"+row.path);pin(raw("current/"+row.path.split("/").pop()),row.identity,"Map whole body:"+row.path);}
 const rendered=new Function("return ("+raw("workflow-renderer")+")")()(manifest.files,R["current/control_manifest.json"].identity,cfg);
 need(rendered===Y,"Exact full37-job workflow renderer");
 const testMap=parse("test-map");
 need(testMap.files.length===11&&testMap.required_cases===65&&testMap.current_outcomes===null&&testMap.native_execution===false,"Exact inert11-file/65-case fixture map");
 for(const row of testMap.files)pin(raw("current/"+row.path),row.identity,"Fixture dependency:"+row.path);
 need(eq(testMap.commands,[{argv:["python3","-I","-B","test_public_full.py","--out","original-public-cases.json"],expected_cases:25},{argv:["python3","-I","-B","test_public_schedule.py","--out","shared-public-cases.json"],expected_cases:40}]),"Exact two fixture invocations");
 const methods=r=>Array.from(r.matchAll(/^    def (test\d+_\w+)\(self\):/gm),x=>x[1]);
 need(methods(raw("current/test_public_full.py")).length===25&&new Set(methods(raw("current/test_public_full.py"))).size===25,"Twenty-five literal prior Python fixture methods");
 need(methods(F).length===40&&new Set(methods(F)).size===40,"Forty exact new Python fixture methods");
 for(let i=1;i<=40;i++)need(methods(F).some(n=>n.startsWith("test"+String(i).padStart(2,"0")+"_")),"Complete new fixture method:"+i);
 add(F,["S.plan(","restore(f)","S.emit(","N.selected_compilation(","S.delivery(","S.preserve_partial(","float(pin[\"bytes\"])","with self.assertRaisesRegex(ValueError,\"Imported prerequisite\")","kernel-replay-ok.json","test35_final_full_verifier_domain_cannot_recompile_current_modules","test39_original_per_module_and_product_caps_remain_literal"],"Meaningful actual-fixture path");
 const oldD=raw("prior/public_full_verify.py");
 function method(code,name){const a=code.indexOf("    def "+name+"(");if(a<0)return null;let b=code.indexOf("\n    def ",a+6),c=code.indexOf("\ndef main(",a+6);if(b<0||c>=0&&c<b)b=c;return code.slice(a,b<0?code.length:b);}
 const unchangedNames=["__init__","remaining","command","git","inputs","source_key","check_after","runtime_unchanged","call_evidence","diagnostics","write_executable","shim","checker_source"];
 for(const name of unchangedNames){const old=method(oldD,name);if(old!==null)need(old===method(D,name),"Whole unchanged controller method:"+name);}
 const originalVerify=method(oldD,"verify"),currentVerify=method(D,"verify");
 need(originalVerify!==null&&currentVerify!==null,"Whole full-verifier methods present");
 let expectedVerify=originalVerify;
 for(const q of corr.pairs[0].ordered_spans)if(expectedVerify.includes(q.before))expectedVerify=expectedVerify.replace(q.before,q.after);
 need(expectedVerify===currentVerify,"Whole final verifier differs only by explicit current product merge/domain guards");
 add(D,["min(18480,self.remaining(900))","C.need(replays=={}","self.current_compilation_calls()==[]","str(self.repo/\"tools/verify.py\"),\"--report-json\"","ledger_body==original[\"phases\"][\"kernel_replay\"][\"accepted_module_keys\"]","C.match(native/row[\"path\"],identity,16777216)","V.accept(original,self.source,self.config,replay_rows,self.runtime)","V.literals(literals,self.config[\"audits\"])","All25 current owned fixtures before any public native execution","All40 shared-product fixtures before native execution","C.limits(cpu=20880,address=8589934592)()","self.check_after()"],"Literal/fresh gate");
 add(C,["-j1 -s65536 -DElab.async=false -DwarningAsError=true","(67108864,67108864)","ulimit -v 8388608","ulimit -t 1200","1200s","type(record.get(\"returncode\")) is int"],"Literal common guard");
 add(A,["COMMON_BATCHES = 32","DOWNSTREAM_GROUPS = 4","MANIFEST_CAP = 16777216","old=P.plan(modules,graph,weights)","multiplicity[n]>1","all(set(graph[n])<=shared for n in shared)","(-weights[n],n)","len(ordered)*index//COMMON_BATCHES","\"duplicated_compilation_memberships\":0","[\"/usr/bin/true\"]","delivered=delivery(C.encoded(delivered),selection,index,provider)","set(p.name for p in products.iterdir())==expected","\"Exact complete earlier manifest lineage\"","\"Exact prerequisite product bytes\"","\"Imported prerequisite bytes remain completely unchanged\"","same(P.census(payload,set(own),caps),rows","\"kernel_replay_acceptance\":False","\"private_cache\":False","\"inherited_replay_keys\":0","value.get(\"kernel_replay_acceptance\") is False","type(value.get(\"inherited_replay_keys\")) is int","type(value.get(\"partition\")) is int","validate_calls(value[\"compiled_calls\"]","C.successful(value[\"compile_command\"])","same(value[\"compile_command\"][\"argv\"],command(selection,number)","p196.public-full.unaccepted-shared-partial.v1"],"Current shared admission guard");
 add(A,["len(calls)==len(own)","name in own and name not in seen","same(m[\"context\"],context_pin","same(m[\"compilation_source_before\"],pins[name]","same(m[\"compilation_source_after\"],pins[name]","type(m[\"per_module_wall_seconds\"]) is int","type(m[\"per_module_address_space\"]) is int","C.encoded(a)==C.encoded(b)"],"Current whole native-call source/type guard");
 add(N,["selected_compilation(context,args,repo) if kind==\"lean\"","if domain is None:return None","candidate.resolve()==candidate","module in domain[\"modules\"]","Previously compiled or unselected P196 source cannot be rebuilt","len(selected)<=1","source_after==compilation[\"identity\"]","C.run([target[\"bounded_path\"],*effective]","before==after","C.match(target[\"native_path\"],target[\"native_identity\"])"],"Current compiler boundary");
 const jobName=i=>i<32?"common"+String(i).padStart(2,"0"):i<36?"tail"+(i-32):"verify";
 const pred=i=>Array.from({length:i<32?i:i<36?32:36},(_,n)=>n);
 const jobs=Array.from(Y.matchAll(/^  (common\d{2}|tail\d|verify):$/gm),m=>({name:m[1],at:m.index}));
 need(jobs.length===37&&eq(jobs.map(x=>x.name),Array.from({length:37},(_,i)=>jobName(i))),"Complete deterministic37-job domain");
 let dependencyEdges=0;
 for(let i=0;i<37;i++){
  const text=Y.slice(jobs[i].at,i<36?jobs[i+1].at:Y.length),required=pred(i);dependencyEdges+=required.length;
  const needs=text.match(/^    needs: \[([^\]]*)\]$/m);
  need(required.length?needs&&needs[1]===required.map(jobName).join(", "):needs===null,"Exact predecessor jobs:"+jobName(i));
  need(text.includes("          ref: "+cfg.snapshot.commit),"Exact fixed source snapshot:"+jobName(i));
  need(text.includes("          persist-credentials: false")&&!text.includes("persist-credentials: true"),"No checkout credentials retained:"+jobName(i));
  need(text.includes("--index "+i+" --out")&&text.includes("--artifact-map \"$RUNNER_TEMP/public-shared-delivery.json\""),"Exact delivery input:"+jobName(i));
  need(text.includes("--manifest-sha256 "+R["current/control_manifest.json"].identity.sha256),"Exact whole manifest digest:"+jobName(i));
  need(text.includes("    timeout-minutes: 360")&&text.includes("        timeout-minutes: 350"),"Unchanged workflow/driver finite wall:"+jobName(i));
  need(text.includes("artifact-ids: ${{ steps.delivery.outputs.artifact_ids }}")&&text.includes("merge-multiple: false"),"Only exact same-run artifacts:"+jobName(i));
  need(text.includes("        if: always()")&&text.includes("p196-public-shared-evidence-"),"Complete diagnostics on every outcome:"+jobName(i));
  if(i<36){need(text.includes("--mode compile --partition "+i+" "),"Exact compilation stage:"+jobName(i));need(text.includes("p196-public-shared-${{ github.run_id }}-${{ github.run_attempt }}-"+String(i).padStart(2,"0")),"Exact current product name:"+jobName(i));need(text.includes("if: success()")&&text.includes("if: failure()")&&text.includes("partial-public-objects"),"Complete/partial output separation:"+jobName(i));}
  else need(text.includes("--mode verify ")&&!text.includes("id: objects")&&!text.includes("partial-public-objects"),"Final verifier has no compilation producer output");
 }
 need(dependencyEdges===660,"Exact complete same-run producer dependency edges");
 need(Y.includes("  contents: read")&&!/contents:\s*write|actions:\s*write|id-token:/.test(Y),"Read-only workflow permissions");
 need(Y.includes("cancel-in-progress: false")&&Y.includes("paths:\n      - .github/workflows/verify-public-p196-shared.yml\n      - .github/public-p196-shared/**"),"Narrow trigger; no implicit cancellation");
 need(!Y.includes("actions/cache")&&!Y.includes("workflow_dispatch")&&!Y.includes("git push"),"No cache restore, manual dispatch or ref publication");
 const uses=Array.from(Y.matchAll(/uses: ([^\n]+)/g),m=>m[1]);
 need(uses.every(x=>["actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"].includes(x)),"All actions at exact reviewed full commit");
 const runBlocks=Array.from(Y.matchAll(/^        run: \|\n((?:          .*\n)*)/gm),m=>m[1]);
 need(runBlocks.length===74&&Math.max(...runBlocks.map(x=>x.length))<21000,"All74 complete run blocks within finite script limit");
 const observation=parse("graph-summary"),g=observation.summary;
 need(eq(g.snapshot,cfg.snapshot)&&g.native_executed===false&&g.native_acceptance===false,"Actual graph observation has exact snapshot/no native acceptance");
 need(eq(g.current_four_plan,cfg.closed_prefix_schedule.literal_four_plan)&&eq(g.graph,cfg.closed_prefix_schedule.measured_graph),"Exact measured graph/four-plan recomputation joins");
 const models4=g.partition_models["4"]||g.partition_models[4]||g.partition_models.find?.(x=>x.partition_count===4||x.partitions===4);
 need(models4!==undefined,"Actual four-way metric present");
 need(g.current64_affected_modules===4672||g.current64_affected_modules?.count===4672,"Qualified current64 impact4672");
 need(cfg.closed_prefix_schedule.expected_common_modules===6741&&cfg.closed_prefix_schedule.expected_exclusive_modules===751&&6741+751===7492&&Math.ceil(6741/32)===211,"Exact measured6741/751 and211 common batch ceiling");
 const repair=parse("current64-selection");need(repair.files.length===64||Object.keys(repair.files).length===64,"Complete exact64 source selection");
 const root=parse("current-root-provider"),toolsTree=parse("current-tools-provider");need(root.truncated===false&&root.sha===cfg.snapshot.tree&&T(H,root.tree).sha===root.sha,"Fresh retained complete current root provider");
 need(root.tree.find(x=>x.path==="lean").sha===cfg.snapshot.lean_tree,"Exact canonical Lean tree identity");
 need(root.tree.find(x=>x.path==="tools").sha===toolsTree.sha&&toolsTree.truncated===false&&T(H,toolsTree.tree).sha===toolsTree.sha,"Exact complete tools provider/root join");
 for(const name of ["verify.py","lean_source.py","registry_fragments.py"]){const row=toolsTree.tree.find(x=>x.path===name),want=cfg.native_files["tools/"+name];need(row&&row.type==="blob"&&row.mode==="100644"&&row.sha===want.git_blob&&row.size===want.bytes,"Literal current verifier tool:"+name);}
 const primary=parse("primary-observation");need(primary.sources.length===8,"Eight complete primary source inputs");
 for(const row of primary.sources)pin(raw("primary/"+row.role),row.identity,"Exact primary reference:"+row.role);
 add(raw("primary/lake-run"),["leanTrace := Hash.ofString ws.lakeEnv.leanGithash"],"Pinned Lake context source");
 add(raw("primary/download-action"),["const isSingleArtifactDownload = !!inputs.name","artifactIds = artifactIdList.map","path.join(resolvedPath, artifact.name)","expectedHash: artifact.digest"],"Pinned download directory/digest source");
 for(const name of ["builder-failure-1","builder-failure-2","pair-observer-failure"]){const failure=parse(name);need(failure.schema.includes("failure"),"Retained exact author observation:"+name);}
 function modelPlan(graph,weights){
  const names=Object.keys(graph).sort(),reject=(v,l)=>{if(!v)throw Error(l);};
  reject(names.length>0&&eq(names,Object.keys(weights).sort()),"domain");
  for(const n of names){reject(/^P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(n),"module");reject(Number.isSafeInteger(weights[n])&&weights[n]>=0,"weight");reject(Array.isArray(graph[n])&&new Set(graph[n]).size===graph[n].length&&graph[n].every(x=>names.includes(x)),"dependency");}
  const visiting=new Set(),visited=new Set();function visit(n){reject(!visiting.has(n),"cycle");if(visited.has(n))return;visiting.add(n);for(const d of graph[n])visit(d);visiting.delete(n);visited.add(n);}for(const n of names)visit(n);
  const targets=[[],[],[],[]],totals=[0,0,0,0];for(const n of [...names].sort((a,b)=>weights[b]-weights[a]||a.localeCompare(b))){const i=[0,1,2,3].sort((a,b)=>totals[a]-totals[b]||a-b)[0];targets[i].push(n);totals[i]+=Math.max(1,weights[n]);}
  const closures=targets.map(t=>{const c=new Set(t),todo=[...t];while(todo.length){for(const d of graph[todo.pop()])if(!c.has(d)){c.add(d);todo.push(d);}}return c;});
  const mult=Object.fromEntries(names.map(n=>[n,closures.filter(c=>c.has(n)).length])),shared=new Set(names.filter(n=>mult[n]>1));
  reject([...shared].every(n=>graph[n].every(d=>shared.has(d))),"sharedclosed");
  const done=new Set(),order=[];while(done.size<shared.size){const ready=[...shared].filter(n=>!done.has(n)&&graph[n].every(d=>done.has(d))).sort((a,b)=>weights[b]-weights[a]||a.localeCompare(b));reject(ready.length>0,"topology");order.push(ready[0]);done.add(ready[0]);}
  const parts=[];for(let i=0;i<32;i++)parts.push({index:i,targets:order.slice(Math.floor(order.length*i/32),Math.floor(order.length*(i+1)/32)),predecessors:pred(i)});
  for(let i=0;i<4;i++)parts.push({index:32+i,targets:[...closures[i]].filter(n=>!shared.has(n)).sort(),predecessors:pred(32+i)});
  const owners={};for(const p of parts){const prior=new Set(p.predecessors.flatMap(i=>parts[i].targets));for(const n of p.targets){reject(!Object.hasOwn(owners,n),"duplicate");reject(graph[n].every(d=>prior.has(d)||p.targets.includes(d)),"closure");owners[n]=p.index;}}
  reject(eq(Object.keys(owners).sort(),names),"cover");return{parts,owners,shared:[...shared].sort(),order,multiplicity:mult,old_memberships:closures.reduce((s,c)=>s+c.size,0),new_memberships:names.length};
 }
 for(let sample=0;sample<24;sample++){
  const count=1+sample%10,graph={},weights={};for(let i=0;i<count;i++){const n="P196.N"+String(i).padStart(2,"0");graph[n]=[];for(let j=0;j<i;j++)if((sample*17+i*7+j*3)%5<2)graph[n].push("P196.N"+String(j).padStart(2,"0"));weights[n]=(sample+i*13)%19;}
  const result=modelPlan(graph,weights),reordered=modelPlan(Object.fromEntries(Object.entries(graph).reverse()),Object.fromEntries(Object.entries(weights).reverse()));
  need(eq(result,reordered),"JS deterministic independent DAG model:"+sample);
  need(result.new_memberships===count&&result.old_memberships>=count,"JS complete unique compilation ownership:"+sample);
  let accumulated=new Set();for(const part of result.parts.slice(0,32)){for(const n of part.targets){need(graph[n].every(d=>accumulated.has(d)),"JS common topological prefix:"+sample+":"+n);accumulated.add(n);}}
  need(eq([...accumulated].sort(),result.shared),"JS exact common prefix union:"+sample);
  models.push({kind:"qualified_JS_DAG_model",sample,modules:count,shared:result.shared.length,old_memberships:result.old_memberships,new_memberships:result.new_memberships});
 }
 const badGraphs=[
  [{},{}], [{"P196.A":["P196.A"]},{"P196.A":1}],
  [{"P196.A":["P196.B"]},{"P196.A":1}], [{"P196.A":[]},{"P196.A":true}],
  [{"P196.A":[]},{"P196.A":-1}], [{"P196.A":[]},{"P196.A":1.25}],
  [{"../A":[]},{"../A":1}], [{"P196.A":[],"P196.B":["P196.A","P196.A"]},{"P196.A":1,"P196.B":1}],
  [{"P196.A":["P196.B"],"P196.B":["P196.A"]},{"P196.A":1,"P196.B":1}]
 ];
 for(let i=0;i<badGraphs.length;i++){let refused=false;try{modelPlan(...badGraphs[i]);}catch{refused=true;}need(refused,"JS malformed graph/typed-domain refusal:"+i);models.push({kind:"qualified_JS_refusal",case:i,refused});}
 const actualFixtureGraph={"P196.A":[],"P196.B":["P196.A"],"P196.C":["P196.A"],"P196.D":["P196.B"],"P196.E":["P196.B"],"P196.F":["P196.C"]},m=modelPlan(actualFixtureGraph,Object.fromEntries(Object.keys(actualFixtureGraph).map(n=>[n,1])));
 need(m.shared.length>0&&m.parts[32].targets.length>0,"Owned fixture has real restored prefix and downstream delta");
 need(m.parts.some(p=>!p.targets.length),"Owned fixture exercises explicit empty-batch noop");
 const guard=(v,expected,fields)=>fields.every(k=>typeof v[k]===typeof expected[k]&&eq(v[k],expected[k]));
 const current={run_id:"42",attempt:"1",repository:"fixture/repo",head:"a".repeat(40)},fields=Object.keys(current);
 need(guard(current,current,fields),"JS current same-run typed join");
 for(const [field,bad] of [["run_id",42],["run_id","41"],["attempt","2"],["head","b".repeat(40)],["repository","other/repo"]]){need(!guard({...current,[field]:bad},current,fields),"JS prior/typed provider refusal:"+field+":"+String(bad));models.push({kind:"qualified_JS_provider_refusal",field});}
 need(S.actual_python_outcomes===null&&S.current_native_outcomes===null&&S.current_product_DATA===null&&S.execution_authority===null&&S.native_acceptance===null&&S.actual_candidate===null,"SOURCE contains no fabricated runtime, product, candidate or authority");
 need(S.original_endpoint_requests===0&&S.ref_mutation===false&&S.private_restore===false&&S.protected_cache_selected===false,"No original endpoint, ref, private restore or protected cache action");
 return {schema:"p196.public-full.shared-stage.source-check-result.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),records:Object.keys(R).length,conditions:checks.length,checks,qualified_JS_models:models.length,models,
  current_controls:R["file-map"].identity,correspondence:R["correspondence"].identity,required_cases:{literal:25,new_shared:40,total:65},actual_python_outcomes:null,native_outcomes:null,source_snapshot:cfg.snapshot,workflow:{jobs:37,compilation_producers:36,common_batches:32,downstream_groups:4,dependency_edges:dependencyEdges,run_blocks:runBlocks.length,maximum_run_block_characters:Math.max(...runBlocks.map(x=>x.length))},
  old_four_compilation_memberships:21299,proposed_unique_compilation_memberships:7492,all_fresh_same_object_replays_required:7492,all_literal_audits_required:5,
  qualification:"Complete source and exact correspondence checks plus explicitly qualified JavaScript models. No Python, Lake warm reuse, artifact acquisition, compiler, checker, audit, elapsed-success or final repository acceptance is inferred."};
};
