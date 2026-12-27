function checkSixteenCore(C,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>canon(a)===canon(b),F=C.files,G=C.gate,I=C.author_inputs,J=p=>JSON.parse(F[p]),B="sixteen-pending-baseline/";
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),manifest=J("CURRENT_CORE_FILE_MANIFEST.json"),prep=J("PREPARATION_MANIFEST.json");
 const byId=new Map(C.known_sources.map(x=>[x.id==="TwoFiveRepair"?"TwoFive":x.id,x]));
 const order=["137","6139","31614","13160","392","13169","394","689","1911","1912","369","6139selected","13169width7","13169threepred","TwoFive","FourEven"];
 const parents=["3153ceb776a19c6b4611c61280db0ae5b3fb8026","e966a11f427b9d0d4b20a6bbaeb646507fb0e0d6","81fa50aad1aa72b787a6598f4513ff05bd34575e","bbfdaeb3fd62e0c6c1967345bbb0fba9951f4a72"];
 add("actual core identity/tree",C.core==="352d7f495ed5114d511be9e7fa317c8d497843c3"&&C.core_metadata.sha===C.core&&C.core_metadata.tree.sha==="316473ca9df69eea7c9795dbe7f0d6db3f071a3e");
 add("actual ordered four parents",eq(C.core_metadata.parents.map(x=>x.sha),parents));
 add("177 complete unique current files",manifest.entries.length===176&&Object.keys(F).length===177&&manifest.complete_current_text_files_including_manifest===177&&new Set(manifest.entries.map(x=>x.path)).size===176);
 for(const e of manifest.entries){const p=H(F[e.path]),a=C.path_bindings[e.path]?.entry;add("complete current file "+e.path,p.bytes===e.bytes&&p.sha256===e.sha256&&p.git_blob===e.git_blob&&a?.sha===e.git_blob&&a?.size===e.bytes&&a?.type==="blob");}
 const mh=H(F["CURRENT_CORE_FILE_MANIFEST.json"]);
 add("manifest self object",mh.bytes===53986&&mh.git_blob==="83bd45b64c97e6d18b165f82ae59e19ae81d66ba"&&mh.sha256==="317521d3a8dbc408b737cf197466bdef1b7ba583ca710e347f496feba89c2767"&&C.path_bindings["CURRENT_CORE_FILE_MANIFEST.json"].entry.sha===mh.git_blob);
 add("core remains unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&contract.reviewed_commit===null&&contract.source_snapshot===null);
 add("fixed16/full17/48/old6",scope.new_module_count===16&&scope.new_endpoint_count===17&&scope.new_native_stages===48&&scope.old_module_count===6);
 add("exact authorized order",eq(prep.explicit_order,order)&&scope.targets.length===16&&eq(scope.targets.map(x=>x.module),order.map(id=>byId.get(id).module)));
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
 add("independent descriptor",descriptor==="a54965de5dcf19d0a6319394486e1e0961678dad9500bd280a685938eb785b71"&&descriptor===contract.target_descriptor_sha256&&descriptor===prep.target_descriptor_sha256);
 add("16 unique modules/17 unique full endpoints",modules.length===16&&new Set(modules).size===16&&endpoints.length===17&&new Set(endpoints).size===17);
 add("exact independently reconstructed type inventory",eq(J("FULL_TYPE_INVENTORY.json"),{schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:16,new_endpoint_count:17,modules:inventory}));

 const project=J("PROJECT_CLOSURE.json"),oldProject=J(B+"PROJECT_CLOSURE.json"),qualified=x=>"P196.Actual196NongrowthAdjacency."+x;
 add("six original import records exact",eq(project.old_modules,oldProject.old_modules)&&project.old_module_count===6);
 const newProject=targets.map(x=>({module:x.module,imports:x.imports,endpoints:x.endpoints}));
 add("exact selected project and order",eq(project.new_modules,newProject)&&eq(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.new_module_count===16&&project.new_endpoint_count===17&&project.new_native_stages===48);
 add("complete project edge map",eq(project.project_edges,Object.fromEntries(project.old_modules.concat(newProject).map(x=>[x.module,x.imports.filter(y=>y.startsWith("P196."))]))));
 const seen=new Set(project.old_modules.map(x=>x.module)),internal=[];
 for(const t of targets){add(t.module+" earlier completed providers only",t.imports.every(x=>seen.has(x)||x==="Std"));for(const d of t.imports)if(modules.includes(d))internal.push([t.module,d]);seen.add(t.module);}
 const wantedEdges=[["SixThirteenNineSelectedNongrowthProfile","SixThirteenNineIncomingProfile"],["SixThirteenNineSelectedNongrowthProfile","ThreeSixFourteenIncomingObstruction"],["ThirteenSixteenNineWidthSeven","ThirteenSixteenNineIncomingProfile"],["ThirteenSixteenNineWidthSeven","ThreeNineTwoSixEighteenFourIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThirteenSixteenNineIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThreeNineTwoSixEighteenFourIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","SixEighteenNineIncomingProfile"],["ThirteenSixteenNineThreePredecessorProfile","ThreeNineFourIncomingProfile"]].map(x=>x.map(qualified));
 add("exact eight internal edges",eq(internal,wantedEdges));
 add("only Foundation/Global external direct imports",targets.flatMap(x=>x.imports.filter(y=>!modules.includes(y))).every(x=>["P196.Foundations.LychrelDigitSums",qualified("Actual196OuterOneGlobal")].includes(x))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 const saved=J(B+"LATEST_ORIGINAL_RESULT.json"),latch=J(B+"LATEST_ORIGINAL_LATCH.json"),oldExcluded=J(B+"BASELINE_BINDINGS.json").actual_accepted_exclusions,newAccepted=[qualified("Actual196WidthPositiveClock"),qualified("TwoSixteenElevenObstruction"),qualified("ElevenThreeNineIncomingProfile")],exclusions=oldExcluded.concat(newAccepted);
 add("saved measured partial partition370/0",saved.checks_passed===370&&saved.checks_failed===0&&saved.accepted_module_count===3&&saved.accepted_endpoint_count===3&&eq(saved.partition.accepted,newAccepted)&&eq(saved.partition.failed,[qualified("TwoFiveUpperEvenIncomingProfile")])&&eq(saved.partition.unattempted,[qualified("FourElevenEvenThirdIncomingProfile")])&&eq(saved.partition.incomplete_unaccepted,[]));
 add("closed original/parser and unread artifacts preserved",latch.identity.run_id===52064159950&&latch.identity.job_id===160983808895&&latch.identity.head==="99bab87ef28ebeb3cb5a8ff5d45224033efd0296"&&latch.terminal.state==="CLOSED1"&&latch.terminal.requests===1&&latch.parser.state==="CLOSED1"&&latch.parser.invocations===1&&latch.artifacts.every(x=>x.state==="UNREAD0"&&x.payload_requests===0));
 add("exact55+3 exclusions",oldExcluded.length===55&&exclusions.length===58&&new Set(exclusions).size===58&&eq(prep.known_accepted_targets_excluded,exclusions)&&eq(J("BASELINE_BINDINGS.json").actual_accepted_exclusions,exclusions));
 add("all58 accepted and104/101713 excluded",modules.every(x=>!exclusions.includes(x)&&!x.endsWith(".TenEightFourObstruction")&&!x.endsWith(".TenSeventeenThirteenObstruction")));
 const controller=F["prepare_affine_nine_consumers_gate.py"],before=F[B+"prepare_affine_nine_consumers_gate.py"],delta=J("CONTROL_DELTA.json"),fn=J("FUNCTION_BINDINGS.json");
 function span(text,name){
  const matches=[...text.matchAll(new RegExp("^"+name+"\\s*=\\s*","gm"))];if(matches.length!==1)throw Error("global count "+name);
  const m=matches[0],start=m.index,valueStart=start+m[0].length;let i=valueStart,depth=0,string=false,escaped=false;
  for(;i<text.length;i++){const c=text[i];if(string){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')string=false;continue;}if(c==='"'){string=true;continue;}if(c==="["||c==="{")depth++;if(c==="]"||c==="}"){depth--;if(depth===0){i++;break;}}if(depth===0&&c==="\n")break;}
  const value=JSON.parse(text.slice(valueStart,i).trim());if(text[i]==="\n")i++;return{start,end:i,value};
 }
 const assign=(s,n)=>span(s,n).value;
 function replace(text,a,b){const i=text.indexOf(a);if(i<0||text.indexOf(a,i+a.length)>=0)throw Error("nonunique substitution");return text.slice(0,i)+b+text.slice(i+a.length);}
 let expected=replace(before,'"""Inactive five new modules/full-five successor with six original import-only modules."""','"""Inactive sixteen new modules/full-seventeen successor with six original import-only modules."""');
 const inputPins=JSON.parse(JSON.stringify(assign(before,"INPUT_PINS")));for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=H(F[name]);inputPins[name]={bytes:p.bytes,sha256:p.sha256};}
 const globals={EXPECTED_MODULES:modules,EXPECTED_ENDPOINTS:endpoints,TARGET_DESCRIPTOR_SHA:descriptor,INPUT_PINS:inputPins};
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const old=assign(before,name),value=old.filter(x=>!x.startsWith("reviews/")),at=old.findIndex(x=>x.startsWith("reviews/"));value.splice(at,0,...targets.map(x=>x.original_source_review.local_file));globals[name]=value;}
 for(const [name,value]of Object.entries(globals)){const s=span(expected,name);expected=expected.slice(0,s.start)+name+"="+JSON.stringify(value,null,1)+"\n"+expected.slice(s.end);add("exact current global "+name,eq(assign(controller,name),value));}

 const literals=[
 ['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-sixteen-scope-v1"'],
 ['assert scope["new_module_count"]==5 and scope["new_endpoint_count"]==5','assert scope["new_module_count"]==16 and scope["new_endpoint_count"]==17'],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==15','assert scope["old_module_count"]==6 and scope["new_native_stages"]==48'],
 ['assert review["new_module_count"]==5 and review["new_endpoint_count"]==5','assert review["new_module_count"]==16 and review["new_endpoint_count"]==17'],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==15','assert review["old_module_count"]==6 and review["new_native_stages"]==48'],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==5','assert project["old_module_count"]==6 and project["new_module_count"]==16'],
 ['assert project["new_endpoint_count"]==5 and project["new_native_stages"]==15','assert project["new_endpoint_count"]==17 and project["new_native_stages"]==48'],
 ['assert index in (0,1,2,3,4)','assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)'],
 ['assert len(self.receipts)==15 and len(self.accepted)==5','assert len(self.receipts)==48 and len(self.accepted)==16'],
 ['"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5','"modules":self.accepted,"endpoint_count":17,"explicit_imported_types":17'],
 ['"strict_compilations":5,"official_same_object_replays":5,"native_processes":15','"strict_compilations":16,"official_same_object_replays":16,"native_processes":48']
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
 const labels=[["name: Verify Serotine95 five new affine consumers with five complete endpoints","name: Verify Serotine95 sixteen new affine consumers with seventeen complete endpoints"],["- name: Check five reviewed modules, five endpoints and six original imports","- name: Check sixteen reviewed modules, seventeen endpoints and six original imports"],["- name: Five strict compiles, official same-object replays and five-type imported audits","- name: Sixteen strict compiles, official same-object replays and seventeen-type imported audits"]];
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
 const removed=newAccepted.flatMap(m=>["sources/"+m.split(".").at(-1)+".lean.txt","reviews/"+m.split(".").at(-1)+".COMBINED_REVIEW.json"]).sort(),actualRemoved=C.actual_delta.filter(x=>x.status==="removed").map(x=>x.path.slice(G.length+1)).sort();
 add("six accepted active-copy removals exact",eq(actualRemoved,removed)&&eq([...manifest.removed_active_paths].sort(),removed));
 add("complete171-path actual delta",C.actual_delta.length===171&&C.actual_delta.filter(x=>x.status==="added").length===140&&C.actual_delta.filter(x=>x.status==="modified").length===25&&C.actual_delta.every(x=>x.path.startsWith(G+"/")));
 add("all current changes are manifest-bound",C.actual_delta.filter(x=>x.status!=="removed").every(x=>Object.hasOwn(F,x.path.slice(G.length+1))));
 add("87 complete origin metadata records",C.origin_paths.length===87);
 for(const x of C.origin_paths)add("actual origin "+x.commit+":"+x.path,x.actual.entry.sha===x.expected_blob&&x.actual.entry.size===x.expected_bytes&&x.actual.entry.type==="blob");
 const meta={...C.ancestry_metadata,[C.core]:C.core_metadata};
 add("80 actual ancestry metadata records",Object.keys(C.ancestry_metadata).length===80);
 for(const m of I.metadata){const a=meta[m.sha];add("actual ancestry "+m.sha,!!a&&a.tree.sha===m.tree.sha&&eq(a.parents.map(x=>x.sha),m.parents.map(x=>x.sha)));}
 function chain(target){const q=[[C.core]],visited=new Set();while(q.length){const p=q.shift(),last=p.at(-1);if(last===target)return p;if(visited.has(last))continue;visited.add(last);for(const parent of meta[last]?.parents??[])q.push(p.concat(parent.sha));}return null;}
 const required=[...new Set(order.flatMap(id=>{const k=byId.get(id);return[k.source.commit,k.audit.commit,k.report_commit,k.final];}).concat(I.baseline_core,I.baseline_final,I.retired,I.base,I.baseline_control_reports.root.commit,I.baseline_control_reports.independent.commit))],paths={};
 for(const sha of required){paths[sha]=chain(sha);add("positive required ancestry "+sha,Array.isArray(paths[sha]));}
 const publications=J("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json");
 add("qualified source-final carriers exact",eq(publications.targets.map(x=>x.actual_final_carrier),order.map(id=>byId.get(id).final))&&publications.source_final_copy_does_not_substitute_for_actual_ancestry===true);
 for(const p of publications.actual_required_ancestry_paths)add("complete prepared positive path "+p.required_ancestor,parents.includes(p.path[0])&&p.path.at(-1)===p.required_ancestor&&p.path.slice(0,-1).every((sha,i)=>meta[sha]?.parents.some(x=>x.sha===p.path[i+1])));
 for(const role of ["root","independent"]){const R=JSON.parse(I.baseline_control_reports[role].content);add("actual preserved baseline "+role+" control",R.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&R.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&R.reviewed_commit===I.baseline_core&&R.checks_failed===0&&eq(R.blockers,[])&&R.new_module_count===5&&R.new_endpoint_count===5&&R.old_module_count===6&&R.new_native_stages===15);}
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 add("native control contract fixed schema/counts",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===16&&contract.new_endpoint_count===17&&contract.new_native_stages===48&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[])&&eq(Object.keys(contract.roles).sort(),Object.keys(roles).sort()));
 for(const [role,path]of Object.entries(roles))add("complete native role "+role,eq(contract.roles[role],{path:G+"/"+path,...H(F[path])}));
 const readiness=J("READINESS.json");
 add("no current activation/intake approval",readiness.activation_allowed===false&&readiness.root_control_review===null&&readiness.independent_control_review===null&&readiness.activation_base===null&&readiness.original_intake_required===false&&readiness.new_native_calls===0&&readiness.additional_85_import_closure_included===false&&prep.activation_allowed===false&&prep.current_controls.root===null&&prep.current_controls.independent===null&&prep.expected_native_head===null);
 add("separate exact author reproduction520/0",C.author_reproduction.checks_passed===520&&C.author_reproduction.checks_failed===0&&C.author_reproduction.generated_files===100&&C.author_reproduction.exact_file_equality===true);
 add("54 returned input parts",J("preparation/sixteen_pending/INPUTS_MANIFEST.json").parts.length===54&&C.author_reproduction.logs.length===1);
 return{schema:"p196-r126-sixteen-pending-independent-core-checks-v1",status:"CORE_CHECKS_COMPLETE_FINAL_BINDING_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,expected_descriptor:descriptor,expected_order:order,complete_current_files:177,selected_modules:16,full_types:17,stages:48,old_imports:6,old_grafts:111,accepted_exclusions:58,internal_edges:internal,actual_ancestry_paths:paths,author_reproduction_separate:true,native_actions:0,original_requests:0,ref_mutations:0};
}
