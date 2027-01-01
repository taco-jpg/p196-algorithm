return function(H,sourceRaw,externalRawByRole={},mode="check"){
 const source=JSON.parse(sourceRaw),R={},checks=[];
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),check=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
 const samePin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 check("package.schema",source.schema==="p196.public-canonical-delta.SOURCE.v1");
 check("package.exact-record-domain",Array.isArray(source.records)&&new Set(source.records.map(r=>r.role)).size===source.records.length&&source.records.length===source.record_count);
 let total=0;
 for(const r of source.records){
  const raw=Object.hasOwn(r,"complete_utf8")?r.complete_utf8:externalRawByRole[r.role];
  check("record."+r.role,typeof raw==="string"&&samePin(H.pin(raw),r.pin));R[r.role]=raw;total+=r.pin.bytes;
 }
 check("package.exact-external-domain",eq(Object.keys(externalRawByRole).sort(),source.records.filter(r=>!Object.hasOwn(r,"complete_utf8")).map(r=>r.role).sort()));
 const J=r=>JSON.parse(R[r]);
 const sel=J("selection.json"),proposal=J("inputs/accepted-proposal.json"),closure=J("inputs/source-closure.json");
 const old=J("inputs/prior-native-SOURCE.json"),driver=R["canonical_delta_verify.py"],contract=R["canonical_delta_contract.py"],tests=R["test_canonical_delta.py"];
 const template=J("root_binding.actual-pending-CI-adoption.json"),actual=J("actual/Root-detached33.json"),boundary=J("proof/native-boundary-summary.json");
 const fixed=source.fixed_files;
 const oldDriver=old.records.driver.complete_utf8;
 check("prior.whole-driver",samePin(H.pin(oldDriver),old.records.driver.identity));
 check("prior.literal-selected-driver",old.records.driver.identity.git_blob==="832185c43daa24507ef12f23f52d8a3a615bfa3d");
 const oldInput=JSON.parse(old.records.input.complete_utf8);
 for(const [name,pin]of Object.entries(fixed))check("fixed."+name,samePin(H.pin(R[name]),pin));
 check("fixed.seven",Object.keys(fixed).length===7);
 for(const name of ["public_common.py","public_products.py","public_native_call.py"]){
  check("literal.prior-control."+name,oldDriver.includes(JSON.stringify(fixed[name])));
  check("literal.selected-control."+name,driver.includes(JSON.stringify(fixed[name])));
 }
 const def=(raw,name,indent=4)=>{const prefix=" ".repeat(indent)+"def "+name+"(",start=raw.indexOf(prefix);if(start<0)throw Error("DEF:"+name);let end=raw.indexOf("\n"+" ".repeat(indent)+"def ",start+prefix.length);const nextClass=raw.indexOf("\ndef ",start+prefix.length);if(nextClass>=0&&(end<0||nextClass<end))end=nextClass;if(end<0)end=raw.length;return raw.slice(start,end<raw.length?end+1:end);};
 const pair=J("proof/driver-correspondence.json");
 check("pair.driver-before-after",samePin(H.pin(oldDriver),pair.before)&&samePin(H.pin(driver),pair.after));
 let forward=oldDriver,back=driver;
 for(const r of [...pair.spans].reverse()){check("pair.driver-before."+r.before_offset,oldDriver.slice(r.before_offset,r.before_offset+r.before.length)===r.before);forward=forward.slice(0,r.before_offset)+r.after+forward.slice(r.before_offset+r.before.length);}
 for(const r of [...pair.spans].reverse()){check("pair.driver-after."+r.after_offset,driver.slice(r.after_offset,r.after_offset+r.after.length)===r.after);back=back.slice(0,r.after_offset)+r.before+back.slice(r.after_offset+r.after.length);}
 check("pair.driver-complete-forward",forward===driver);check("pair.driver-complete-inverse",back===oldDriver);
 check("pair.driver-exact-spans",eq(new Function(R["helpers/exact-line-diff.js"])()(oldDriver,driver),pair.spans)&&pair.spans.length===36);
 check("pair.fourteen-literal-methods",pair.literal_methods.length===14);
 for(const r of pair.literal_methods){const before=def(oldDriver,r.name),after=def(driver,r.name);check("literal.method."+r.name,before===after&&samePin(H.pin(before),r.identity));}
 check("pair.prepare-whole",def(oldDriver,"prepare")===pair.prepare.before&&def(driver,"prepare")===pair.prepare.after);
 check("pair.prepare-single-call",pair.prepare.edits.length===1&&pair.prepare.before.split(pair.prepare.edits[0].old).length===2&&pair.prepare.before.replace(pair.prepare.edits[0].old,pair.prepare.edits[0].new)===pair.prepare.after);
 const correction=J("history/renderer-pin-order-correction.json");
 check("pair.renderer-before",samePin(H.pin(correction.before_complete_utf8),correction.before));
 check("pair.renderer-after",correction.after_complete_utf8===R["renderer.js"]&&samePin(H.pin(correction.after_complete_utf8),correction.after));
 let rebuilt=correction.before_complete_utf8,restored=correction.after_complete_utf8;
 for(const r of [...correction.spans].reverse()){check("pair.renderer-selected-before",rebuilt.slice(r.offset,r.offset+r.before.length)===r.before);rebuilt=rebuilt.slice(0,r.offset)+r.after+rebuilt.slice(r.offset+r.before.length);check("pair.renderer-selected-after",restored.slice(r.offset,r.offset+r.after.length)===r.after);restored=restored.slice(0,r.offset)+r.before+restored.slice(r.offset+r.after.length);}
 check("pair.renderer-complete-inverse",rebuilt===R["renderer.js"]&&restored===correction.before_complete_utf8&&correction.production_runtime_controls_changed===false);
 check("history.failed-observer-retained",J("history/driver-correspondence-observer-failure.json").submitted_sources_changed===false);
 check("scope.selected-source-package",sel.canonical_source.git_blob==="c01c3f0a9b6c01d209dbe81c485411b59de515c8"&&samePin(sel.canonical_proposal,H.pin(R["inputs/accepted-proposal.json"]))&&samePin(sel.source_closure,H.pin(R["inputs/source-closure.json"])));
 check("scope.counts",eq(sel.counts,{old_modules:7492,new_modules:33,dependency_modules:19,closure_modules:52,old_lean_leaves:8182,new_lean_leaves:8218,old_registry_fragments:685,new_registry_fragments:688,public_declarations:266,new_registry_projects:3,physical_additions:36}));
 const sourceRows=[...sel.new_sources,...sel.current_dependencies],rowMap=new Map(sourceRows.map(r=>[r.module,r]));
 check("scope.distinct-52",sourceRows.length===52&&rowMap.size===52&&sel.new_sources.length===33&&sel.current_dependencies.length===19);
 const closed=new Map([...closure.new_modules,...closure.current_modules].map(r=>[r.module,r]));
 const newPairs=new Map(proposal.pairs.map(r=>[r.canonical_module,r]));
 const publicNames=[];
 for(const r of sourceRows){
  const c=closed.get(r.module);check("source.closure."+r.module,!!c&&r.path===c.path&&samePin(r.source,c.source)&&eq(r.imports,c.imports));
  check("source.path."+r.module,r.path==="lean/"+r.module.replaceAll(".","/")+".lean");
  check("source.imports."+r.module,r.imports.every(x=>x==="Std"||rowMap.has(x)));
  if(newPairs.has(r.module)){
   const pair=newPairs.get(r.module);check("source.whole-after."+r.module,samePin(H.pin(pair.after_complete_utf8),r.source)&&pair.canonical_path===r.path);
   publicNames.push(...r.public_declarations);
  }
 }
 check("scope.all-33-afterimages",sel.new_sources.every(r=>newPairs.has(r.module))&&newPairs.size===33);
 check("scope.public266",publicNames.length===266&&new Set(publicNames).size===266);
 const visited=new Set();
 for(const module of sel.topological_order){check("closure.order."+module,rowMap.has(module)&&!visited.has(module)&&rowMap.get(module).imports.every(x=>x==="Std"||visited.has(x)));visited.add(module);}
 check("closure.complete-order",visited.size===52&&eq(sel.topological_order,closure.topological_order));
 const registryPaths=new Map(proposal.registry.map(r=>[r.path,r]));
 const endpoints=[];
 for(const r of sel.registry){
  const prior=registryPaths.get(r.path);check("registry.literal."+r.project,!!prior&&samePin(H.pin(prior.complete_utf8),r.identity)&&eq(JSON.parse(prior.complete_utf8),{[r.project]:r.contract}));
  endpoints.push(...r.contract.endpoints);
  check("registry.owner."+r.project,r.contract.endpoints.every(n=>sel.new_sources.some(s=>s.module===r.contract.endpoint_modules[n]&&s.public_declarations.includes(n))));
 }
 check("registry.complete",sel.registry.length===3&&registryPaths.size===3&&eq([...endpoints].sort(),[...publicNames].sort())&&new Set(endpoints).size===266);
 check("operations36.exact",sel.operations.length===36&&new Set(sel.operations.map(r=>r.path)).size===36);
 const expectedOperations=proposal.operations.map(r=>({operation:r.operation,path:r.path,before:r.before,after:{mode:r.after.mode,type:r.after.type,git_blob:r.after.git_blob,bytes:r.after.bytes}}));
 check("operations36.projection",eq(sel.operations,expectedOperations));
 for(const r of sel.operations)check("operations36.typed."+r.path,r.operation==="A"&&r.before===null&&eq(Object.keys(r.after).sort(),["bytes","git_blob","mode","type"])&&r.after.mode==="100644"&&r.after.type==="blob");
 const queries=J("type-query-plan.json");check("queries.count",queries.records.length===33&&queries.explicit_names===266);
 for(const r of sel.new_sources){
  const q=queries.records.find(x=>x.module===r.module);
  const body="import "+r.module+"\nset_option pp.all true\nset_option pp.universes true\nset_option pp.width 1000000\n"+r.public_declarations.map(n=>"#check @"+n+"\n#print axioms "+n+"\n").join("");
  check("queries.literal."+r.module,!!q&&q.complete_utf8===body&&samePin(q.identity,H.pin(body))&&samePin(q.source,r.source)&&eq(q.public_names,r.public_declarations));
 }
 for(const key of ["toolchain","lean_commit","lean_native_sha256","checker","installer","resource_policy"])check("native.policy."+key,eq(sel[key],oldInput[key]));
 check("native.fixed-flags",R["public_common.py"].includes('FIXED_FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]'));
 check("native.no-private-or-ref",sel.private_restore===false&&sel.live7492_controls_changed===false&&sel.original_Actions_endpoint_requests===0&&sel.production_ledger_composition===false&&sel.whole_repository_native_acceptance===null);
 for(const [name,pin]of Object.entries(sel.fixed_native_inputs))check("native.control."+name,samePin(pin,oldInput.native_files[name]));
 const owned=[...tests.matchAll(/^    def (test[0-9]+_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 check("tests.exact24",owned.length===24&&new Set(owned).size===24&&owned.every((n,i)=>n.startsWith("test"+String(i+1).padStart(2,"0")+"_")));

 const requiredContract=[
  'type(value["bytes"]) is int','set(value)=={"mode","type","git_blob","bytes"}','PurePosixPath(value).as_posix()==value',
  'set(new_modules(selection)).isdisjoint(dependency_modules(selection))','set(rows[module]["imports"])-{"Std"}<=visited',
  'type(row["files"]) is int and 112010<=row["files"]<=120000','binding["target"]["files"]==binding["baseline"]["files"]+36',
  'len(before)==8187 and len(after)==8223','after==expected','len(graph)==7525','wanted==set(rows)',
  'all(not(set(deps)&new) for module,deps in graph.items() if module not in new)',
  'report["base"]==binding["baseline"]["commit"]','report["source_commit"]==binding["target"]["commit"]',
  'replay["module_count"]==replay["requested_replay_count"]==33','replay["batch_size"]==1',
  'replay["accepted_unchanged_count"]==replay["incomplete_count"]==0','phases["axioms"]["endpoint_entries_checked"]==266',
  'len(compilation)==52','set(objects)==set(replays)==set(rows)','len(calls)==1',
  'm["object_before"]==m["object_after"]==objects[module]','m["compilation_source_before"]==m["compilation_source_after"]==rows[module]["source"]',
  'binding["whole_repository_native_acceptance"] is None'
 ];
 requiredContract.forEach((s,i)=>check("contract.guard."+i,contract.includes(s)));
 const requiredDriver=[
  'C.need(not (self.repo/"lean/.lake").exists()','[target["commit"],baseline["commit"]]',
  'D.check_transition(before,after,self.selection)','D.check_graph(self.source,self.selection)',
  'set(x.decode("utf-8") for x in changed.split(b"\\0") if x)==',
  'result["expected"]==result["ran"]==len(names)==24','result["cases"]==[{"name":n,"status":"PASS"} for n in names]',
  'not ledger.exists() and not ledger.is_symlink() and self.current_compilation_calls()==[]',
  'not generated.exists() or not any(generated.rglob("*.olean"))',
  'str(self.repo/"tools/verify.py"),"--changed"','self.binding["baseline"]["commit"],"--report-json",str(report_path)',
  'D.accept_report(report,self.source,self.selection,self.binding)','for index,module in enumerate(D.dependency_modules(self.selection))',
  '["lake","env",str(checker),module]','body=D.type_audit(row)','observed=C.observe_axioms(output,row["public_declarations"])',
  'len(type_records)==33 and sum(len(row["public_names"]) for row in type_records)==266',
  'final_objects==objects and C.strict(ledger.read_bytes())==accepted',
  'D.accept_calls(self.current_compilation_calls(),replays,objects,self.selection,',
  'P.census(payload,set(objects),caps)==rows','self.check_after()','self.runtime_unchanged()',
  'old7492_evidence_join=None,inherited_native_or_replay_credit=0','full_current_native_acceptance=False,Root_acceptance=None',
  'signal.alarm(20880);C.limits(cpu=20880,address=8589934592)()','runtime.fixtures();runtime.preflight();runtime.verify()'
 ];
 requiredDriver.forEach((s,i)=>check("driver.guard."+i,driver.includes(s)));
 for(const bad of ["S.restore(","P.merge(","git push","--no-kernel-replay","warningAsError=false","--admit"])check("driver.absent."+bad,!driver.includes(bad));
 for(const snippet of [
  'C.run([sys.executable,"-I","-B","-c","print(\'synthetic-owned-child\')"]',
  'raise SystemExit(7)','self.reject(C.successful,bad)','C.cleanup_owned(),{"killed":[],"remaining":{}}',
  'value["operations"][0]["after"]["sha256"]="a"*64',
  'compilation[1]=compilation[0]','value["phases"]["kernel_replay"]["accepted_unchanged_count"]=1',
  '["metadata"]["object_after"]["olean"]=pin(b"changed-object")'
 ])check("tests.meaningful."+H.pin(snippet).git_blob,tests.includes(snippet));
 const T=new Function(R["helpers/raw-tree.js"])();
 const commitProvider=actual.actual_commit_provider;
 check("actual.commit-provider-pin",samePin(H.pin(commitProvider.complete_provider_utf8),commitProvider.identity));
 const commit=JSON.parse(commitProvider.complete_provider_utf8);
 check("actual.commit",commit.sha==="65c44c4c8efc03545ac181d06e017a959db26262"&&commit.tree.sha==="0dff31cc9976b7caebdab318237996ccaebeefd5"&&eq(commit.parents.map(r=>r.sha),["9d2ea7767e50b3f4494d81e620ed6aeb817bf767"]));
 check("actual.fresh-commit",R["actual/fresh-target-commit.json"]===commitProvider.complete_provider_utf8);
 check("actual.snapshot",eq(actual.snapshot,{commit:commit.sha,tree:commit.tree.sha,Lean:sel.target_lean_tree,files:112046,sole_parent:commit.parents[0].sha}));
 check("actual.no-ref-or-acceptance",actual.ref_writes===0&&actual.physical_cursor_changed===false&&actual.native_acceptance===null);
 const providerMap=new Map();
 for(const r of actual.actual_directory_providers){
  const raw=r.provider.complete_provider_utf8,j=JSON.parse(raw);
  check("actual.provider.pin."+r.path,samePin(H.pin(raw),r.provider.identity)&&eq(j,r.provider.parsed));
  check("actual.provider.native."+r.path,j.truncated===false&&T(H,j.tree).sha===j.sha&&!providerMap.has(r.path));providerMap.set(r.path,j);
 }
 check("actual.provider-domain",providerMap.size===25);
 check("actual.root-whole",providerMap.get("").sha===commit.tree.sha&&R["actual/fresh-target-root.json"]===actual.actual_directory_providers.find(r=>r.path==="").provider.complete_provider_utf8);
 check("actual.Lean-whole",providerMap.get("lean").sha===sel.target_lean_tree&&R["actual/fresh-target-Lean.json"]===actual.actual_directory_providers.find(r=>r.path==="lean").provider.complete_provider_utf8);
 const minimal=rows=>rows.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const [path,j]of providerMap){
  if(!path)continue;const split=path.lastIndexOf("/"),parent=split<0?"":path.slice(0,split),name=path.slice(split+1);
  check("actual.ancestry."+path,providerMap.has(parent)&&providerMap.get(parent).tree.some(r=>r.path===name&&r.type==="tree"&&r.sha===j.sha));
 }
 check("actual.only-reviewed-operations",eq(actual.operations.map(r=>({operation:r.operation,path:r.path,before:r.before,after:{mode:r.after.mode,type:r.after.type,git_blob:r.after.git_blob,bytes:r.after.bytes}})),sel.operations));
 for(const r of sel.operations){
  const n=r.path.lastIndexOf("/"),parent=r.path.slice(0,n),name=r.path.slice(n+1);
  check("actual.leaf."+r.path,providerMap.get(parent)?.tree.some(x=>x.path===name&&x.type===r.after.type&&x.mode===r.after.mode&&x.sha===r.after.git_blob&&x.size===r.after.bytes));
 }
 for(const pair of boundary.changed_directory_pairs){
  const path=pair.path?"lean/"+pair.path:"lean";
  check("actual.boundary.after."+path,eq(minimal(providerMap.get(path).tree),minimal(pair.after.entries))&&T(H,pair.after.entries).sha===pair.after.git_tree);
  if(pair.before)check("actual.boundary.before."+path,T(H,pair.before.entries).sha===pair.before.git_tree);
 }
 check("actual.root-before-inverse",T(H,boundary.root_pair.before_native_entries).sha===template.baseline.tree&&boundary.whole_inverse_repository_tree===template.baseline.tree);
 check("actual.root-after",eq(minimal(providerMap.get("").tree),minimal(boundary.root_pair.after_native_entries))&&T(H,boundary.root_pair.after_native_entries).sha===template.target.tree);
 check("actual.root-other12-literal",eq(boundary.root_pair.before_native_entries.filter(r=>r.path!=="lean"),boundary.root_pair.after_native_entries.filter(r=>r.path!=="lean")));
 check("actual.binding-template",template.Root_source_adoption===null&&template.selection_status==="PENDING_ROOT_ACTUAL_BINDING"&&template.target.commit===commit.sha&&template.target.tree===commit.tree.sha&&template.target.lean_tree===sel.target_lean_tree&&samePin(template.physical_actual,H.pin(R["actual/Root-detached33.json"])));

 const renderer=new Function(R["renderer.js"])(),seven=Object.fromEntries(Object.keys(fixed).map(n=>[n,R[n]]));
 const model=J("models/actual-render-binding.json");
 check("models.synthetic-authority-only",samePin(model.Root_source_adoption,H.pin("QUALIFIED SYNTHETIC CI SOURCE ADOPTION FOR RENDERER TEST ONLY\n")));
 const rendered=renderer(H,seven,model,"render"),renderRaw=JSON.stringify(rendered,null,2)+"\n";
 check("models.exact-render",renderRaw===R["models/actual-render.json"]);
 const files=renderer(H,seven,model,"files");
 check("renderer.ten-additive-files",Object.keys(files).length===10&&rendered.operations.length===10&&rendered.operations.every(r=>r.operation==="A"&&r.before===null&&samePin(H.pin(files[r.path]),r.identity)));
 const workflow=rendered.workflow;
 for(const text of ["contents: read","cancel-in-progress: false","fetch-depth: 2","persist-credentials: false","timeout-minutes: 360","timeout-minutes: 350","if: always()","if: success()","include-hidden-files: true","overwrite: false","sha256sum --check --strict","--manifest-sha256",template.target.commit])check("workflow.literal."+text,workflow.includes(text));
 for(const bad of ["contents: write","actions: write","download-artifact","cache@","git push","workflow_dispatch:"])check("workflow.absent."+bad,!workflow.includes(bad));
 check("workflow.only-new-trigger",workflow.includes(sel.new_workflow_path)&&workflow.includes(sel.new_control_directory+"/**"));
 check("workflow.run-bound",workflow.split("run: |\n")[1].split("      - name:")[0].length<21000);
 const modelResults=[];const clone=x=>JSON.parse(JSON.stringify(x));
 function refuse(name,change,expected){
  const b=clone(model),raw={...seven};change(b,raw);let err=null;try{renderer(H,raw,b,"render");}catch(e){err=e.message;}
  check("model."+name,typeof err==="string"&&(!expected||err.startsWith(expected)));modelResults.push({name,status:"EXPECTED_REFUSAL",message:err,qualification:"JavaScript renderer model only; no Python or real authority."});
 }
 refuse("missing-Root-adoption",b=>b.Root_source_adoption=null,"EXACT_ROOT_RECORD_PINS");
 refuse("missing-physical-evidence",b=>b.physical_actual=null,"EXACT_ROOT_RECORD_PINS");
 refuse("boolean-file-count",b=>b.target.files=true,"SNAPSHOT:");
 refuse("noninteger-file-count",b=>b.target.files=112046.5,"SNAPSHOT:");
 refuse("over-cap",b=>b.target.files=120001,"SNAPSHOT:");
 refuse("wrong-native-tree",b=>b.target.lean_tree="1".repeat(40),"EXACT_36");
 refuse("changed-old-native-tree",b=>b.baseline.lean_tree="1".repeat(40),"EXACT_36");
 refuse("same-source-commit",b=>b.target.commit=b.baseline.commit,"EXACT_36");
 refuse("wrong-addition-count",b=>b.target.files++,"EXACT_36");
 refuse("extra-binding-field",b=>b.unselected=true,"EXACT_BINDING_FIELDS");
 refuse("private-restore",b=>b.private_restore=true,"NO_AUTHORITY_PROMOTION");
 refuse("remote-ref",b=>b.remote_ref_writes=true,"NO_AUTHORITY_PROMOTION");
 refuse("original-endpoint",b=>b.original_Actions_endpoint_requests=1,"NO_AUTHORITY_PROMOTION");
 refuse("boolean-endpoint-count",b=>b.original_Actions_endpoint_requests=false,"NO_AUTHORITY_PROMOTION");
 refuse("whole-native-credit",b=>b.whole_repository_native_acceptance=true,"NO_AUTHORITY_PROMOTION");
 refuse("wrong-selection",b=>b.selection.git_blob="0".repeat(40),"EXACT_SOURCE_SELECTION");
 refuse("decorated-pin",b=>b.selection.extra=0,"EXACT_ROOT_RECORD_PINS");
 refuse("control-byte-change",(b,r)=>r["canonical_delta_verify.py"]+="\n","WHOLE_CONTROL:");
 refuse("missing-control",(b,r)=>delete r["public_native_call.py"],"EXACT_SEVEN_CONTROL_BODIES");
 let nullError=null;try{renderer(H,seven,template);}catch(e){nullError=e.message;}check("model.unselected-template-refuses",nullError==="EXACT_ROOT_RECORD_PINS");
 const orderModel=clone(model);orderModel.selection={git_blob:model.selection.git_blob,sha256:model.selection.sha256,bytes:model.selection.bytes};
 check("model.pin-order-is-not-authority",eq(renderer(H,seven,orderModel).operations.filter(r=>r.path!==sel.new_control_directory+"/root_binding.json"&&r.path!==sel.new_control_directory+"/control_manifest.json"&&r.path!==sel.new_workflow_path),rendered.operations.filter(r=>r.path!==sel.new_control_directory+"/root_binding.json"&&r.path!==sel.new_control_directory+"/control_manifest.json"&&r.path!==sel.new_workflow_path)));
 const face=J("interface.json");
 check("interface.exact-actual",eq(face.actual_snapshot,template.target)&&eq(face.actual_baseline,template.baseline)&&samePin(face.physical_actual,template.physical_actual)&&face.Root_CI_source_adoption===null);
 check("interface.actual-null",Object.values(face.actual).every(v=>v===null));
 if(mode==="render-model")return renderRaw;
 if(mode!=="check")throw Error("EXACT_MODE");
 return {schema:"p196.public-canonical-delta.source-check.v1",status:"PASS_SOURCE_ONLY",
  record_count:source.records.length,record_bytes:total,record_set:H.pin(JSON.stringify(source.records.map(({role,pin})=>({role,pin})))+"\n"),
  conditions:checks.length,checks,qualified_renderer_models:modelResults,
  counts:{new_modules:33,existing_dependencies:19,fresh_compile_domain:52,fresh_official_replay_domain:52,public_type_axiom_queries:266,owned_cases:24,CI_additions:10,actual_source_additions:36,actual_source_directory_providers:25},
  source_snapshot:template.target,literal_prior_methods:pair.literal_methods,driver_whole_inverse_spans:pair.spans.length,
  Root_CI_adoption:null,actual_owned_cases:null,actual_native_compile:null,actual_official_replay:null,actual_types_axioms:null,
  CI_materialized:false,ref_writes:0,original_Actions_endpoint_requests:0,whole_repository_native_acceptance:null,
  qualification:"Authenticates complete selected source, static predicates, exact correspondence, actual source-tree providers and qualified JavaScript renderer models. It does not execute Python, Lean, the official checker or any CI job."};
};