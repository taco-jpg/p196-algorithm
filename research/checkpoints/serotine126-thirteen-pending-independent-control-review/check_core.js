function checkThirteenCore(C,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>canon(a)===canon(b),F=C.files,G=C.gate,I=C.author_inputs,J=p=>JSON.parse(F[p]),B="thirteen-pending-baseline/";
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),manifest=J("CURRENT_CORE_FILE_MANIFEST.json"),prep=J("PREPARATION_MANIFEST.json");
 const byId=new Map(C.known_sources.map(x=>[x.id==="TwoFiveRepair"?"TwoFive":x.id,x]));
 const order=["1912","31614","13160","392","13169","394","689","1911","369","13169width7","13169threepred","TwoFive","FourEven"];
 const parents=["d0603f5ed4aad0fa47b44000ab9c0a44d3f680ca"];
 add("actual core identity/tree",C.core==="32772e912f4900c5b3c3b96860ffa14792f24269"&&C.core_metadata.sha===C.core&&C.core_metadata.tree.sha==="b52949a3abab5613591582979e927594bf8a0e09");
 add("actual sole reviewed-source parent",eq(C.core_metadata.parents.map(x=>x.sha),parents));
 add("165 complete unique current files",manifest.entries.length===164&&Object.keys(F).length===165&&manifest.complete_current_text_files_including_manifest===165&&new Set(manifest.entries.map(x=>x.path)).size===164);
 for(const e of manifest.entries){const p=H(F[e.path]),a=C.path_bindings[e.path]?.entry;add("complete current file "+e.path,p.bytes===e.bytes&&p.sha256===e.sha256&&p.git_blob===e.git_blob&&a?.sha===e.git_blob&&a?.size===e.bytes&&a?.type==="blob");}
 const mh=H(F["CURRENT_CORE_FILE_MANIFEST.json"]);
 add("manifest self object",mh.bytes===48007&&mh.git_blob==="82bf33e06488a669c2eb6a59d493f967223b95bb"&&mh.sha256==="efc0fadc235a6b95051fba40eeb55a3d610fb94085a1efaf8e3c72d34fffb822"&&C.path_bindings["CURRENT_CORE_FILE_MANIFEST.json"].entry.sha===mh.git_blob);
 add("core remains unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&contract.reviewed_commit===null&&contract.source_snapshot===null);
 add("fixed13/full14/39/old6",scope.new_module_count===13&&scope.new_endpoint_count===14&&scope.new_native_stages===39&&scope.old_module_count===6);
 add("exact authorized order",eq(prep.explicit_order,order)&&scope.targets.length===13&&eq(scope.targets.map(x=>x.module),order.map(id=>byId.get(id).module)));
 const targets=[],inventory=[];
 for(let index=0;index<order.length;index++){
  const id=order[index],k=byId.get(id),short=k.module.split(".").at(-1),sp="sources/"+short+".lean.txt",ap="sources/ImportedAudit"+(index+1)+".lean.txt",rp="reviews/"+short+".COMBINED_REVIEW.json";
  const source=F[sp],audit=F[ap],review=F[rp],p=JSON.parse(review);
  for(const [role,text]of [["source",source],["audit",audit]]){const h=H(text),z=k[role];add(id+" exact selected "+role,h.git_blob===z.git_blob_sha1&&h.sha256===z.sha256&&h.bytes===z.bytes);}
  add(id+" exact genuine report",eq(H(review),k.report_pin));
  add(id+" genuine native report contract",p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.reviewed_commit===k.source.commit&&p.module===k.module&&eq(p.endpoints,k.endpoints)&&eq(p.blockers,[])&&p.checks_failed===0&&p.native_acceptance===false&&p.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const pub={},rawPub={},exp={},rawExp={};
  for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const name=k.module+"."+m[1],start=m.index+m[0].length,end=source.indexOf(":=",start);rawPub[name]=source.slice(start,end);pub[name]=rawPub[name].trim();}
  const examples=[...audit.matchAll(/^example\b/gm)];
  examples.forEach((m,j)=>{const start=m.index+m[0].length,end=audit.indexOf(":=",start);rawExp[k.endpoints[j]]=audit.slice(start,end);exp[k.endpoints[j]]=rawExp[k.endpoints[j]].trim();});
  add(id+" full and raw maps exact",eq(pub,k.full_public_types)&&eq(exp,k.full_expanded_types)&&eq(rawPub,k.raw_public_types)&&eq(rawExp,k.raw_expanded_types)&&eq(pub,exp)&&eq(rawPub,rawExp)&&eq(pub,p.full_public_types)&&eq(exp,p.full_expanded_types)&&examples.length===(id==="392"?2:1));
  const preamble=audit.slice(0,examples[0]?.index??0);
  add(id+" standalone audit scope",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(preamble)&&/^set_option autoImplicit false$/m.test(preamble)&&/^set_option Elab.async false$/m.test(preamble));
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),sc=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),ac=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),resolved=sc.map(x=>x.includes(".")?x:k.module+"."+x);
  add(id+" exact imports/namespaces/axiom endpoints",eq(imports,k.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[k.module])&&eq(resolved,k.endpoints)&&eq(ac,k.endpoints)&&eq([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[k.module])&&eq([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[k.module]));
  const target={module:k.module,endpoints:k.endpoints,source_origin_commit:k.source.commit,source_origin_path:k.source.path,source_path:G+"/"+sp,source_bytes:k.source.bytes,source_sha256:k.source.sha256,source_git_blob:k.source.git_blob_sha1,audit_origin_commit:k.audit.commit,audit_origin_path:k.audit.path,audit_path:G+"/"+ap,audit_bytes:k.audit.bytes,audit_sha256:k.audit.sha256,audit_git_blob:k.audit.git_blob_sha1,imports,source_axiom_commands:sc,audit_axiom_commands:ac,source_axiom_namespace:k.module,source_axiom_resolved_endpoints:resolved,explicit_imported_types:k.endpoints.length,original_source_review:{commit:k.report_commit,path:k.report_path,...k.report_pin,local_file:rp},source_or_audit_edited:false};
  targets.push(target);inventory.push({module:k.module,endpoints:k.endpoints,full_public_types:pub,full_expanded_types:exp,raw_public_types:rawPub,raw_expanded_types:rawExp});
  add(id+" independent complete target descriptor",eq(scope.targets[index],target));
  for(const role of ["source","audit"]){const q=p[role],z=k[role];add(id+" native "+role+" pin fields",q.commit===z.commit&&q.path===z.path&&q.bytes===z.bytes&&q.sha256===z.sha256&&q.git_blob_sha1===z.git_blob_sha1);}
 }
 const modules=targets.map(x=>x.module),endpoints=targets.flatMap(x=>x.endpoints),descriptor=H(canon(targets)).sha256;
 add("independent descriptor",descriptor==="44a0a00861b86d431c5cbf9dc0b6445c8fed683293ebb2f3d35e50a4a6fa79ff"&&descriptor===contract.target_descriptor_sha256&&descriptor===prep.target_descriptor_sha256);
 add("13 unique modules/14 unique full endpoints",modules.length===13&&new Set(modules).size===13&&endpoints.length===14&&new Set(endpoints).size===14);
 add("exact independently reconstructed type inventory",eq(J("FULL_TYPE_INVENTORY.json"),{schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:13,new_endpoint_count:14,modules:inventory}));

 const project=J("PROJECT_CLOSURE.json"),oldProject=J(B+"PROJECT_CLOSURE.json"),qualified=x=>"P196.Actual196NongrowthAdjacency."+x;
 add("six original import records exact",eq(project.old_modules,oldProject.old_modules)&&project.old_module_count===6);
 const newProject=targets.map(x=>({module:x.module,imports:x.imports,endpoints:x.endpoints}));
 add("exact selected project and order",eq(project.new_modules,newProject)&&eq(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.new_module_count===13&&project.new_endpoint_count===14&&project.new_native_stages===39);
 add("complete project edge map",eq(project.project_edges,Object.fromEntries(project.old_modules.concat(newProject).map(x=>[x.module,x.imports.filter(y=>y.startsWith("P196."))]))));
 const seen=new Set(project.old_modules.map(x=>x.module)),internal=[];
 for(const t of targets){add(t.module+" earlier completed providers only",t.imports.every(x=>seen.has(x)||x==="Std"));for(const d of t.imports)if(modules.includes(d))internal.push([t.module,d]);seen.add(t.module);}
 const wantedEdges=[["ThirteenSixteenNineWidthSeven","ThirteenSixteenNineIncomingProfile"],["ThirteenSixteenNineWidthSeven","ThreeNineTwoSixEighteenFourIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThirteenSixteenNineIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThreeNineTwoSixEighteenFourIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","SixEighteenNineIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThreeNineFourIncomingProfile"]].map(x=>x.map(qualified));
 add("exact six internal edges",eq(internal,wantedEdges));
 add("only Foundation/Global external direct imports",targets.flatMap(x=>x.imports.filter(y=>!modules.includes(y))).every(x=>["P196.Foundations.LychrelDigitSums",qualified("Actual196OuterOneGlobal")].includes(x))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 const saved=J(B+"LATEST_ORIGINAL_RESULT.json"),latch=J(B+"LATEST_ORIGINAL_LATCH.json"),oldExcluded=J(B+"BASELINE_BINDINGS.json").actual_accepted_exclusions,newAccepted=[qualified("ThirteenSevenZeroIncomingProfile"),qualified("SixThirteenNineIncomingProfile")],exclusions=oldExcluded.concat(newAccepted),baselineScope=J(B+"scope.json"),deferred=qualified("SixThirteenNineSelectedNongrowthProfile");
 add("saved measured partial partition400/0",saved.checks_passed===400&&saved.checks_failed===0&&saved.accepted_module_count===2&&saved.accepted_endpoint_count===2&&eq(saved.partition.accepted,newAccepted)&&eq(saved.partition.failed,[qualified("ThreeSixFourteenIncomingObstruction")])&&eq(saved.partition.unattempted,baselineScope.targets.slice(3).map(x=>x.module))&&eq(saved.partition.incomplete_unaccepted,[]));
 add("closed original/parser and unread artifacts preserved",latch.identity.run_id===52070197065&&latch.identity.job_id===161003028759&&latch.identity.head==="5a9dc7ad28471df0b0549b4247c7d9ad0c5e21e8"&&latch.terminal.status==="CLOSED"&&latch.terminal.count===1&&latch.parser.status==="CLOSED"&&latch.parser.count===1&&latch.artifacts.every(x=>x.status==="UNREAD"&&x.payload_requests===0));
 add("exact58+2 measured exclusions",oldExcluded.length===58&&exclusions.length===60&&new Set(exclusions).size===60&&eq(prep.known_accepted_targets_excluded,exclusions)&&eq(J("BASELINE_BINDINGS.json").actual_accepted_exclusions,exclusions));
 add("all60 accepted and unavailable-provider consumer excluded",modules.every(x=>!exclusions.includes(x)&&x!==deferred&&!x.endsWith(".TenEightFourObstruction")&&!x.endsWith(".TenSeventeenThirteenObstruction")));
 const def=J("DEFERRED_ACCEPTED_PROVIDER_CONSUMER.json");
 add("deferred consumer has no selected source/import",def.module===deferred&&def.scope_selected===false&&def.object_acquisition===0&&def.accepted_reexecution===0&&!modules.includes(deferred)&&targets.every(x=>!x.imports.includes(qualified("SixThirteenNineIncomingProfile"))));
 add("selected partition derives from actual partial result",eq([...modules].sort(),saved.partition.failed.concat(saved.partition.unattempted.filter(x=>x!==deferred)).sort())&&modules[0]===qualified("OneNineTwelveIncomingProfile")&&modules[1]===qualified("ThreeSixFourteenIncomingObstruction"));
 const controller=F["prepare_affine_nine_consumers_gate.py"],before=F[B+"prepare_affine_nine_consumers_gate.py"],delta=J("CONTROL_DELTA.json"),fn=J("FUNCTION_BINDINGS.json");
 function span(text,name){
  const matches=[...text.matchAll(new RegExp("^"+name+"\\s*=\\s*","gm"))];if(matches.length!==1)throw Error("global count "+name);
  const m=matches[0],start=m.index,valueStart=start+m[0].length;let i=valueStart,depth=0,string=false,escaped=false;
  for(;i<text.length;i++){const c=text[i];if(string){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')string=false;continue;}if(c==='"'){string=true;continue;}if(c==="["||c==="{")depth++;if(c==="]"||c==="}"){depth--;if(depth===0){i++;break;}}if(depth===0&&c==="\n")break;}
  const value=JSON.parse(text.slice(valueStart,i).trim());if(text[i]==="\n")i++;return{start,end:i,value};
 }
 const assign=(s,n)=>span(s,n).value;
 function replace(text,a,b){const i=text.indexOf(a);if(i<0||text.indexOf(a,i+a.length)>=0)throw Error("nonunique substitution");return text.slice(0,i)+b+text.slice(i+a.length);}
 let expected=replace(before,'"""Inactive sixteen new modules/full-seventeen successor with six original import-only modules."""','"""Inactive thirteen new modules/full-fourteen successor with six original import-only modules."""');
 const inputPins=JSON.parse(JSON.stringify(assign(before,"INPUT_PINS")));for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=H(F[name]);inputPins[name]={bytes:p.bytes,sha256:p.sha256};}
 const globals={EXPECTED_MODULES:modules,EXPECTED_ENDPOINTS:endpoints,TARGET_DESCRIPTOR_SHA:descriptor,INPUT_PINS:inputPins};
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const old=assign(before,name),value=old.filter(x=>!x.startsWith("reviews/")),at=old.findIndex(x=>x.startsWith("reviews/"));value.splice(at,0,...targets.map(x=>x.original_source_review.local_file));globals[name]=value;}
 for(const [name,value]of Object.entries(globals)){const s=span(expected,name);expected=expected.slice(0,s.start)+name+"="+JSON.stringify(value,null,1)+"\n"+expected.slice(s.end);add("exact current global "+name,eq(assign(controller,name),value));}

 const literals=[
 [
  "assert scope[\"schema\"]==\"p196-r95-affine-nine-consumers-fixed-sixteen-scope-v1\"",
  "assert scope[\"schema\"]==\"p196-r95-affine-nine-consumers-fixed-thirteen-scope-v1\""
 ],
 [
  "assert scope[\"new_module_count\"]==16 and scope[\"new_endpoint_count\"]==17",
  "assert scope[\"new_module_count\"]==13 and scope[\"new_endpoint_count\"]==14"
 ],
 [
  "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==48",
  "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==39"
 ],
 [
  "assert review[\"new_module_count\"]==16 and review[\"new_endpoint_count\"]==17",
  "assert review[\"new_module_count\"]==13 and review[\"new_endpoint_count\"]==14"
 ],
 [
  "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==48",
  "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==39"
 ],
 [
  "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==16",
  "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==13"
 ],
 [
  "assert project[\"new_endpoint_count\"]==17 and project[\"new_native_stages\"]==48",
  "assert project[\"new_endpoint_count\"]==14 and project[\"new_native_stages\"]==39"
 ],
 [
  "assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)",
  "assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12)"
 ],
 [
  "assert len(self.receipts)==48 and len(self.accepted)==16",
  "assert len(self.receipts)==39 and len(self.accepted)==13"
 ],
 [
  "\"modules\":self.accepted,\"endpoint_count\":17,\"explicit_imported_types\":17",
  "\"modules\":self.accepted,\"endpoint_count\":14,\"explicit_imported_types\":14"
 ],
 [
  "\"strict_compilations\":16,\"official_same_object_replays\":16,\"native_processes\":48",
  "\"strict_compilations\":13,\"official_same_object_replays\":13,\"native_processes\":39"
 ]
];
 for(const [a,b]of literals)expected=replace(expected,a,b);
 add("independent whole controller reconstruction",expected===controller);
 add("18 controller and3 workflow full frames",delta.controller.literal_substitutions.length===18&&delta.workflow.substitutions.length===3&&delta.controller.complete_before===before&&delta.controller.complete_after===controller);
 let forward=before;for(const p of delta.controller.literal_substitutions){add("controller frame "+p.reason,eq(H(p.before),p.before_pin)&&eq(H(p.after),p.after_pin)&&forward.split(p.before).length===2);forward=replace(forward,p.before,p.after);}
 let inverse=controller;for(const p of [...delta.controller.literal_substitutions].reverse())inverse=replace(inverse,p.after,p.before);
 add("complete controller forward/restoration inverse",forward===controller&&inverse===before&&eq(H(before),delta.controller.before)&&eq(H(controller),delta.controller.after));
 function regions(text){
  const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let pos=0;for(const line of lines){offsets.push(pos);pos+=line.length;}
  const out=[];for(let i=0;i<lines.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;let end=i+1;while(end<lines.length&&(!lines[end].trim()||/^ */.exec(lines[end])[0].length>m[1].length))end++;const start=offsets[i],stop=end<lines.length?offsets[end]:text.length,parents=out.filter(x=>x.start<start&&x.end>start).map(x=>x.short);out.push({name:parents.concat(m[3]).join("."),short:m[3],kind:m[2],start,end:stop,body:text.slice(start,stop)});}return out;
 }
 const br=regions(before),ar=regions(controller);
 add("independent35-region inventory",br.length===35&&ar.length===35&&eq(br.map(x=>[x.name,x.kind]),ar.map(x=>[x.name,x.kind])));
 const changed=ar.filter((x,i)=>x.body!==br[i].body).map(x=>x.name);
 add("only four callables and enclosing class changed",eq(changed,["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute"]));
 for(let i=0;i<br.length;i++){const x=br[i],y=ar[i],z=fn.controller.regions[i];add("whole Python region "+x.name,z.name===x.name&&z.kind===x.kind&&eq(z.before,H(x.body))&&eq(z.after,H(y.body))&&z.unchanged===(x.body===y.body));}
 const nested=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=br.filter(x=>x.kind==="def"&&!nested.includes(x.name));
 add("28of32 whole callables and both closures exact",callables.length===32&&callables.filter(x=>ar.find(y=>y.name===x.name).body===x.body).length===28&&nested.every(n=>br.find(x=>x.name===n).body===ar.find(x=>x.name===n).body));
 for(const name of ["load_scope","bind_control_review","preflight","NativeGate.execute"]){const f=fn.controller.changed_whole_functions.find(x=>x.name===name),b=br.find(x=>x.name===name),a=ar.find(x=>x.name===name);add("whole changed callable frame "+name,f.complete_before===b.body&&f.complete_after===a.body&&eq(f.before_pin,H(b.body))&&eq(f.after_pin,H(a.body)));}
 add("completed-audit import guard preserved",br.find(x=>x.name==="NativeGate.direct_dependencies").body===ar.find(x=>x.name==="NativeGate.direct_dependencies").body&&ar.find(x=>x.name==="NativeGate.direct_dependencies").body.includes('assert module in self.accepted, "new import has not completed its own expanded audit"'));
 const execute=ar.find(x=>x.name==="NativeGate.execute").body;
 add("acceptance follows compile replay audit integrity",execute.indexOf('self.stage(index,"compile",target)')<execute.indexOf('self.stage(index,"replay",target)')&&execute.indexOf('self.stage(index,"replay",target)')<execute.indexOf('self.stage(index,"audit",target)')&&execute.indexOf('self.stage(index,"audit",target)')<execute.indexOf("self.accepted[module]=accepted")&&execute.indexOf("self.require_integrity()")<execute.indexOf("self.accepted[module]=accepted")&&execute.includes("assert audit_axioms==compile_axioms"));

 const wb=F[B+"research-serotine95-affine-nine-consumers.yml.txt"],wa=F["research-serotine95-affine-nine-consumers.yml.txt"];
 const labels=[
 [
  "name: Verify Serotine95 sixteen new affine consumers with seventeen complete endpoints",
  "name: Verify Serotine95 thirteen new affine consumers with fourteen complete endpoints"
 ],
 [
  "- name: Check sixteen reviewed modules, seventeen endpoints and six original imports",
  "- name: Check thirteen reviewed modules, fourteen endpoints and six original imports"
 ],
 [
  "- name: Sixteen strict compiles, official same-object replays and seventeen-type imported audits",
  "- name: Thirteen strict compiles, official same-object replays and fourteen-type imported audits"
 ]
];
 let expectedWorkflow=wb;for(const [a,b]of labels)expectedWorkflow=replace(expectedWorkflow,a,b);
 let wback=wa;for(const p of [...delta.workflow.substitutions].reverse())wback=replace(wback,p.after,p.before);
 add("three exact workflow labels and inverse",expectedWorkflow===wa&&wback===wb&&delta.workflow.complete_before===wb&&delta.workflow.complete_after===wa&&eq(H(wb),delta.workflow.before)&&eq(H(wa),delta.workflow.after));
 add("workflow executable bodies exact",wb.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n")===wa.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n"));
 add("strict Lean flags and original allowlist unchanged",eq(assign(before,"FLAGS"),assign(controller,"FLAGS"))&&eq(assign(controller,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&eq(assign(before,"EXPECTED_OLD_MODULES"),assign(controller,"EXPECTED_OLD_MODULES")));
 add("resource/original authority guards preserved",['CAP=8*1024**3','BUDGET=1200','assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"','assert "LEAN4CHECKER" not in os.environ','assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==111'].every(x=>before.includes(x)&&controller.includes(x)));
 for(const name of I.unchanged_files)add("unchanged original/restoration "+name,F[name]===F[B+name]);
 const grafts=J("ORIGINAL_GIT_BINDINGS.json");
 add("111 original graft records exact",grafts.grafts.length===111&&grafts.original_payload_downloads===0&&F["ORIGINAL_GIT_BINDINGS.json"]===F[B+"ORIGINAL_GIT_BINDINGS.json"]);
 for(const x of C.unchanged_subtrees)add("immutable subtree unchanged "+x.path,x.unchanged===true&&x.before.entry.sha===x.after.entry.sha);
 add("native workflow absent in actual core",!C.workflows.metadata.tree.some(x=>x.path==="research-serotine95-affine-nine-consumers.yml"));
 const removed=newAccepted.concat(deferred).flatMap(m=>["sources/"+m.split(".").at(-1)+".lean.txt","reviews/"+m.split(".").at(-1)+".COMBINED_REVIEW.json"]).concat([14,15,16].map(i=>"sources/ImportedAudit"+i+".lean.txt")).sort(),actualRemoved=C.actual_delta.filter(x=>x.status==="removed").map(x=>x.path.slice(G.length+1)).sort();
 add("nine accepted/deferred/retired-audit removals exact",eq(actualRemoved,removed)&&eq([...manifest.removed_active_paths].sort(),removed));
 add("complete140-path actual delta",C.actual_delta.length===140&&C.actual_delta.filter(x=>x.status==="added").length===98&&C.actual_delta.filter(x=>x.status==="modified").length===33&&C.actual_delta.every(x=>x.path.startsWith(G+"/")));
 add("all current changes are manifest-bound",C.actual_delta.filter(x=>x.status!=="removed").every(x=>Object.hasOwn(F,x.path.slice(G.length+1))));
 add("90 complete origin metadata records",C.origin_paths.length===90);
 for(const x of C.origin_paths)add("actual origin "+x.commit+":"+x.path,x.actual.entry.sha===x.expected_blob&&x.actual.entry.size===x.expected_bytes&&x.actual.entry.type==="blob");
 const meta={...C.ancestry_metadata,[C.core]:C.core_metadata};
 add("91 actual prerequisite ancestry metadata records",Object.keys(C.ancestry_metadata).length===91);
 for(const m of I.metadata){const a=meta[m.sha];add("actual ancestry "+m.sha,!!a&&a.tree.sha===m.tree.sha&&eq(a.parents.map(x=>x.sha),m.parents.map(x=>x.sha)));}
 function chain(target){const q=[[C.core]],visited=new Set();while(q.length){const p=q.shift(),last=p.at(-1);if(last===target)return p;if(visited.has(last))continue;visited.add(last);for(const parent of meta[last]?.parents??[])q.push(p.concat(parent.sha));}return null;}
 const required=[...new Set(order.flatMap(id=>{const k=byId.get(id);return[k.source.commit,k.audit.commit,k.report_commit,k.final];}).concat(I.baseline_core,I.baseline_final,I.retired,I.base,I.baseline_control_reports.root.commit,I.baseline_control_reports.independent.commit))],paths={};
 for(const sha of required){paths[sha]=chain(sha);add("positive required ancestry "+sha,Array.isArray(paths[sha]));}
 const publications=J("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json");
 add("qualified source-final carriers exact",eq(publications.targets.map(x=>x.actual_final_carrier),order.map(id=>byId.get(id).final))&&publications.source_final_copy_does_not_substitute_for_actual_ancestry===true);
 for(const p of publications.actual_required_ancestry_paths)add("complete prepared positive path "+p.required_ancestor,parents.includes(p.path[0])&&p.path.at(-1)===p.required_ancestor&&p.path.slice(0,-1).every((sha,i)=>meta[sha]?.parents.some(x=>x.sha===p.path[i+1])));
 for(const role of ["root","independent"]){const R=JSON.parse(I.baseline_control_reports[role].content);add("actual preserved baseline "+role+" control",R.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&R.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&R.reviewed_commit===I.baseline_core&&R.checks_failed===0&&eq(R.blockers,[])&&R.new_module_count===16&&R.new_endpoint_count===17&&R.old_module_count===6&&R.new_native_stages===48);}
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 add("native control contract fixed schema/counts",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===13&&contract.new_endpoint_count===14&&contract.new_native_stages===39&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[])&&eq(Object.keys(contract.roles).sort(),Object.keys(roles).sort()));
 for(const [role,path]of Object.entries(roles))add("complete native role "+role,eq(contract.roles[role],{path:G+"/"+path,...H(F[path])}));
 const readiness=J("READINESS.json");
 add("no current activation/intake approval",readiness.activation_allowed===false&&readiness.root_control_review===null&&readiness.independent_control_review===null&&readiness.activation_base===null&&readiness.original_intake_required===false&&readiness.new_native_calls===0&&readiness.additional_85_import_closure_included===false&&prep.activation_allowed===false&&prep.current_controls.root===null&&prep.current_controls.independent===null&&prep.expected_native_head===null);
 add("separate exact author reproduction488/0",C.author_reproduction.checks_passed===488&&C.author_reproduction.checks_failed===0&&C.author_reproduction.generated_files===93&&C.author_reproduction.exact_file_equality===true);
 add("49 returned input parts",J("preparation/thirteen_pending/INPUTS_MANIFEST.json").parts.length===49&&C.author_reproduction.logs.length===1);

 const priorTypes=J(B+"FULL_TYPE_INVENTORY.json"),currentTypes=J("FULL_TYPE_INVENTORY.json"),oldTargets=baselineScope.targets;
 const fullArgumentVectors={};
 function args(raw){let depth=0,start=-1,out=[];for(let i=0;i<raw.length;i++){const c=raw[i];if(c===":"&&depth===0)break;if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth===0){const group=raw.slice(start,i),j=group.indexOf(":");if(j<0)throw Error("Untyped explicit binder");out.push(...group.slice(0,j).trim().split(/\s+/));}}}return out;}
 for(let index=0;index<targets.length;index++){const target=targets[index],id=order[index],old=oldTargets.find(x=>x.module===target.module),p=JSON.parse(F[target.original_source_review.local_file]),ty=currentTypes.modules[index],bt=priorTypes.modules.find(x=>x.module===target.module);
  add(id+" complete public interface unchanged from prior16",eq(ty,bt));
  for(const ep of target.endpoints){const a=args(ty.raw_public_types[ep]);fullArgumentVectors[ep]=a;add(id+" full caller order "+ep,eq(a,Array.isArray(p.argument_order)&&target.endpoints.length===1?p.argument_order:p.argument_order[ep])&&a.length===(p.explicit_argument_counts?.[ep]??a.length));}
  if(id!=="31614"){add(id+" unchanged prior source audit and genuine origins",target.source_origin_commit===old.source_origin_commit&&target.source_origin_path===old.source_origin_path&&target.source_git_blob===old.source_git_blob&&target.source_sha256===old.source_sha256&&target.source_bytes===old.source_bytes&&target.audit_origin_commit===old.audit_origin_commit&&target.audit_origin_path===old.audit_origin_path&&target.audit_git_blob===old.audit_git_blob&&target.audit_sha256===old.audit_sha256&&target.audit_bytes===old.audit_bytes&&eq(target.original_source_review,old.original_source_review));}
 }
 const repair=J("SOURCE_INDEX_REPAIR_BINDINGS.json"),ri=I.repair,ct=I.targets.find(x=>x.id==="31614"),oldS=ri.old_source.content,newS=ct.source.content,rf=ri.exact_frame;
 add("exact37-byte source insertion at5750",rf.offset===5750&&rf.before===""&&rf.after==="simp only [Nat.reduceAdd] at hquot\n  "&&oldS.slice(0,rf.offset)+rf.after+oldS.slice(rf.offset)===newS&&H(newS).bytes-H(oldS).bytes===37);
 add("complete source restoration inverse",newS.slice(0,rf.offset)+newS.slice(rf.offset+rf.after.length)===oldS&&eq(H(oldS),rf.before_full_pin)&&eq(H(newS),rf.after_full_pin));
 add("repaired source current authentic identity",ct.source.commit==="73924adc58b7c5211ff04762258fbacf6b6f0dbd"&&H(newS).git_blob==="8f7877c2fad6a8de6db9889b0ac805348220a981"&&H(newS).sha256==="3c13771e061b2a77d96d86bb603024cd410865162e0aa5bf92929a4e0f39734a");
 add("unchanged complete repaired audit",ct.audit.content===ri.old_audit.content&&H(ct.audit.content).git_blob==="362aad566fe056441a725fd935c0e772803a05f1");
 function decls(t){const m=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return m.map((x,i)=>{let e=i+1<m.length?m[i+1].index:t.length,z=t.indexOf("\n#print axioms",x.index);if(z>=0&&z<e)e=z;const whole=t.slice(x.index,e),a=whole.indexOf(":=");return{name:x[3],private:!!x[1],whole,type:whole.slice(x[0].length,a),body:whole.slice(a+2)};});}
 const od=decls(oldS),nd=decls(newS),declChanged=nd.filter((x,i)=>x.whole!==od[i]?.whole).map(x=>x.name);
 add("all13 repair declaration types unchanged",od.length===13&&nd.length===13&&nd.every((x,i)=>x.name===od[i].name&&x.type===od[i].type&&x.private===od[i].private));
 add("only designated private proof differs",eq(declChanged,["growing_three_six_fourteen_impossible"])&&eq(declChanged,repair.changed_private_declaration)&&nd.find(x=>x.name===declChanged[0]).private);
 add("public proof complete unchanged",nd.filter(x=>!x.private).every(x=>x.body===od.find(y=>y.name===x.name).body));
 add("current genuine repair origin and final",ct.review.commit==="43d8a71020909386a9f20e0012401349f970b446"&&ct.review_final==="d0603f5ed4aad0fa47b44000ab9c0a44d3f680ca");
 const md=J("METADATA_DELTA.json");add("eleven complete metadata frames",md.frames.length===11&&md.complete_frames===true);
 for(const f of md.frames){const beforeRole=f.before_origin.commit===I.baseline_core?I.baseline[f.path]:I.base_documents[f.path];add("complete reversible metadata frame "+f.path,f.complete_after===F[f.path]&&eq(H(f.complete_before),f.before_pin)&&eq(H(f.complete_after),f.after_pin)&&beforeRole?.content===f.complete_before&&beforeRole.commit===f.before_origin.commit&&beforeRole.path===f.before_origin.path&&H(beforeRole.content).git_blob===f.before_origin.git_blob&&H(beforeRole.content).sha256===f.before_origin.sha256&&H(beforeRole.content).bytes===f.before_origin.bytes);}
 return{schema:"p196-r126-thirteen-pending-independent-core-checks-v1",status:"CORE_CHECKS_COMPLETE_FINAL_BINDING_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,expected_descriptor:descriptor,expected_order:order,complete_current_files:165,selected_modules:13,full_types:14,stages:39,old_imports:6,old_grafts:111,accepted_exclusions:60,internal_edges:internal,actual_ancestry_paths:paths,full_argument_vectors:fullArgumentVectors,author_reproduction_separate:true,native_actions:0,original_requests:0,ref_mutations:0};
}

