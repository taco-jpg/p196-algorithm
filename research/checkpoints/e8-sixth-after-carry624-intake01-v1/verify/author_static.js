function verifySixthCarryIntake(B,H,G,D) {
  "use strict";
  const checks=[],A=B.artifacts,C=B.config;
  const js=x=>JSON.stringify(H.canon(x)),clone=x=>JSON.parse(JSON.stringify(x));
  const check=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})});
  const same=(name,a,b)=>check(name,js(a)===js(b),js(a)===js(b)?undefined:{actual:a,expected:b});
  const pin=r=>A[r].pin, txt=r=>A[r].text, obj=r=>A[r].json||JSON.parse(A[r].text);
  const M="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
  const E="NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile";
  const inverse=obj("inverse"),api=obj("api"),O=obj("current_outer"),R=obj("current_result_plan"),P=obj("sixth_proof_plan"),F=obj("carry_plan");
  const W=txt("current_wrapper"),WF=txt("current_workflow"),T=obj("sixth_target_receipt"),X=obj("sixth_master"),SA=obj("sixth_acceptance"),CA=obj("carry_acceptance"),map=obj("carry_map"),req=obj("sixth_required").records,dep=obj("dependencies");
  for(const [role,a]of Object.entries(A)){same("full ordinary identity "+role,G.textPin(a.text),a.pin);check("full readback "+role,a.full_readback===true);}
  same("fixed parent",C.fixed_parent,{commit:"d9a4c95d2f69ea0bb2f846fa3430ba0f1c22c494",tree:"26f48dfd20ff0ce36620630e513950ce5e25a5cb"});
  function pythonJSON(s){let out="",q=null,esc=false;for(let i=0;i<s.length;){const c=s[i];if(q){out+=c;i++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;continue;}if(c==='"'){q=c;out+=c;i++;continue;}const m=/^(True|False|None)\b/.exec(s.slice(i));if(m){out+=({True:"true",False:"false",None:"null"})[m[1]];i+=m[1].length;}else{out+=c;i++;}}return JSON.parse(out);}
  const K={};for(const line of W.split("\n")){const m=/^([A-Z][A-Z_0-9]*) = (.+)$/.exec(line);if(m)try{K[m[1]]=pythonJSON(m[2]);}catch{}}
  for(const [k,v]of Object.entries({REPO:O.repository,BRANCH:O.branch,WORKFLOW:O.workflow_path,SCHEMA:O.schema,BASE:O.source.base_commit,BASE_TREE:O.source.base_tree,SOURCE:O.source.commit,SOURCE_TREE:O.source.tree,SOURCE_PLAN_PATH:O.source.proof_plan_path,SOURCE_PLAN_SHA:O.source.proof_plan_sha256,SOURCE_PLAN_BYTES:O.source.proof_plan_bytes,BUNDLE_SHA:O.source.bundle.sha256,BUNDLE_BYTES:O.source.bundle.bytes,CONTROL_PREFIX:C.control_prefix,LIMITS:O.limits,PARENT:O.accepted_parent,HELPERS:O.helpers,SOURCE_BINDING:O.source,ORIGINAL_INTAKE:O.original_intake,APPROVALS:O.approvals,EXPECTED_RESULT:O.expected_result,TARGET_ORDER:[M],ACCEPTED_TARGET_ORDER:[M],RESULT_ARTIFACT:O.artifacts.original_result,TARGET_COUNTS:P.target_counts,PARENT_ANCESTRY:obj("carry_receipt").ancestry}))same("wrapper constant "+k,K[k],v);
  same("base delta artifact constants",{base:O.artifacts.base,delta:O.artifacts.delta},K.ARTIFACTS);
  same("selected result controller",K.RESULT_CONTROL,Object.fromEntries(Object.entries(O.result_intake).filter(([k])=>k!=="plan")));
  same("result fixed plan constants",K.RESULT_PLAN_CONTROL,Object.fromEntries(Object.entries(R).filter(([k])=>!["status","transport_artifact"].includes(k))));
  same("result original transport exact",R.transport_artifact,obj("sixth_transport"));
  same("parent input exact",O.accepted_parent,X.native_input_contract);
  same("parent proof input exact",P.native_input,X.native_input_contract);
  same("source helper required",P.required_result_intake,{path:R.intake_path,sha256:pin("carry_restore").sha256,bytes:pin("carry_restore").bytes});
  same("original and current intake same helper",[P.intake_sha256,F.intake_sha256,R.intake_sha256,O.original_intake.controller_sha256,O.result_intake.controller_sha256],[pin("carry_restore").sha256,pin("carry_restore").sha256,pin("carry_restore").sha256,pin("carry_restore").sha256,pin("carry_restore").sha256]);
  same("exact runtime across source parent result",P.runtime,F.runtime);same("result runtime same",R.runtime,P.runtime);
  same("intake limits unchanged",O.limits,obj("baseline_outer").limits);same("result limits unchanged",R.limits,obj("baseline_result_plan").limits);
  same("source plan target order",P.target_order,[M]);same("source plan endpoint list",P.modules[M].endpoints,[E]);
  same("source plan target source",P.modules[M].sha256,pin("sixth_source").sha256);same("source bytes",P.modules[M].bytes,pin("sixth_source").bytes);
  same("source plan target counts",P.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:1,restored_endpoints:0,new_endpoints:1});
  same("source plan runtime helper",P.runner_sha256,K.NATIVE_GATE);
  same("Sixth root schema",SA.schema,"p196.e8.sixth03-native01-root-semantic-acceptance.v1");same("Sixth root status",SA.status,"ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT");
  same("Sixth exact source root",SA.source,pin("sixth_source"));same("Sixth exact master root",SA.master,pin("sixth_master"));same("Sixth target receipt root",SA.target_receipt,pin("sixth_target_receipt"));
  same("Sixth original native tuple",SA.native,{head:"0dee579d163d21e6ef60b6fa015dbfbff981211e",run:52173257909,job:161333094714,attempt:1,conclusion:"success"});
  same("Sixth module endpoint",[SA.module,SA.endpoint,SA.accepted_module_count,SA.accepted_endpoint_count],[M,E,1,1]);
  check("root adoption checks",SA.root_adoption_checks.length===12&&SA.root_adoption_checks.every(x=>x.pass===true));
  same("all standard axioms",SA.standard_axioms,{[E]:["propext","Classical.choice","Quot.sound"]});
  for(const [role,key]of [["carry_map","map"],["carry_receipt","receipt"],["carry_plan","plan"]]){same("accepted parent pin "+key,SA.accepted_inputs[key],pin(role));same("Carry actual input pin "+key,CA.actual_input[key],pin(role));}
  same("Sixth accepted input scope",[SA.accepted_inputs.kind,SA.accepted_inputs.pairs,SA.accepted_inputs.required_suppliers,SA.accepted_inputs.other_input_map_union],["ACTUAL_CARRY_ON_TAIL624",624,104,false]);
  same("Carry root schema status",[CA.schema,CA.status],["p196.e8-actual-carry-tail624-original-intake-root-admission.v1","ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT"]);
  check("historical failed Sixth exclusion retained",CA.excluded===M&&CA.predecessor.all623_complete_records_unchanged===true);
  same("master exact passed batch",[X.status,X.proof_gate_status,X.completed_targets,Object.keys(X.targets)],["passed","passed",[M],[M]]);
  same("master original input full count",X.reused_source_object_pairs,624);
  same("master no existing proof replay",[X.existing_pairs_compilation,X.existing_pairs_replay,X.graph_query_invoked,X.normalization_export_invoked],[false,false,false,false]);
  same("target master receipt",X.targets[M],T);
  same("target exact source object",[T.module,T.source_sha256,T.object_sha256,T.endpoints],[M,SA.source.sha256,SA.object.sha256,[E]]);
  check("target original full success",T.status==="passed"&&T.stage==="complete"&&T.source_unchanged===true&&T.object_unchanged===true&&T.object_unchanged_after_replay===true&&T.strict_object_and_replayed_object_identical===true);
  for(const k of ["build","replay","endpoint_audit"])check("original passed action "+k,T[k].exit_code===0&&T[k].wall_timeout===false&&T[k].status==="passed");
  same("target exact axioms",T.axioms,SA.standard_axioms);same("target build axioms",T.build_axioms,SA.standard_axioms);
  same("all624 names",Object.keys(map).sort(),Object.keys(X.verified_import_bindings).sort());same("actual old count",Object.keys(map).length,624);
  for(const [name,record]of Object.entries(map)){same("complete old record "+name,record,X.verified_import_bindings[name]);check("old project imports closed "+name,(record.imports||[]).filter(x=>x.startsWith("P196.")).every(x=>Object.hasOwn(map,x)));}
  check("new Sixth absent from old map",!Object.hasOwn(map,M));
  same("required104 size",Object.keys(req).length,104);
  for(const [name,record]of Object.entries(req)){same("required old record "+name,record,map[name]);check("required transitive project imports "+name,(record.imports||[]).filter(x=>x.startsWith("P196.")).every(x=>Object.hasOwn(req,x)));}
  same("complete dependency record container",dep.complete_required104_records,req);same("future Seventh old requirements",obj("seventh_dependencies").complete_required104_records,req);
  same("result expected counts",[R.transport_artifact.baseline_pair_count,R.transport_artifact.accepted_pair_count,R.transport_artifact.accepted_target_order],[624,625,[M]]);
  same("current root expected passed result",O.expected_result,{pairs:625,accepted_target_count:1,reused_existing_pair_count:624,parent_master_status:"passed",execution_sha256:pin("sixth_master").sha256,gate_manifest_sha256:pin("sixth_native_manifest").sha256,native_context_sha256:pin("sixth_native_context").sha256,native_run_id:X.native_run_id,accepted_endpoint_count:1,excluded_target_order:[],unaccepted_objects:{}});
  same("result accepted exact record",R.transport_artifact.accepted_targets,{[M]:{source_sha256:SA.source.sha256,object_sha256:SA.object.sha256,receipt_sha256:SA.target_receipt.sha256}});
  const expected=dep.expected_added_record.record;
  same("expected new record source object",[expected.source_sha256,expected.object_sha256,expected.endpoints,expected.imports],[SA.source.sha256,SA.object.sha256,[E],P.modules[M].imports]);
  same("expected original source binding",expected.provenance.original_source_binding,P.modules[M]);
  same("expected record original provenance",[expected.provenance.source_commit,expected.provenance.master_sha256,expected.provenance.target_receipt_sha256,expected.provenance.original_input_map_sha256],[X.source_commit,pin("sixth_master").sha256,pin("sixth_target_receipt").sha256,pin("carry_map").sha256]);
  check("expected record is not actual successor",dep.expected_added_record.status==="REQUIRED_RESULT_OF_UNCHANGED_INTAKE_NOT_AN_ACTUAL_EMITTED_MAP"&&expected.provenance.publication_commit===null);
  const sm=obj("sixth_source_manifest");same("LOCAL source metadata only",[sm.source_commit,sm.source_tree],[C.source.source_commit,C.source.source_tree]);same("bundle source proof transport",sm.bundle.sha256,O.source.bundle.sha256);
  for(const [path,wanted]of [[P.intake_path,pin("carry_restore")],[C.source.plan_path,pin("sixth_proof_plan")],[P.modules[M].path,pin("sixth_source")]]){const v=sm.tracked_inputs[path];check("frozen complete source file "+path,!!v);if(v)same("frozen identity "+path,{git_blob:v.git_blob,sha256:v.sha256,bytes:v.bytes},wanted);}
  same("source manifest complete tracked count",Object.keys(sm.tracked_inputs).length,518);
  same("source delta count",sm.delta.changes.length,984);
  function offsets(text,s){const a=[];for(let i=0;(i=text.indexOf(s,i))>=0;i+=s.length)a.push(i);return a;}
  function splice(text,positions,oldText,newText){let out=text;for(const pos of [...positions].reverse()){if(out.slice(pos,pos+oldText.length)!==oldText)throw Error("positioned inverse precondition");out=out.slice(0,pos)+newText+out.slice(pos+oldText.length);}return out;}
  function derive(label,d,start){let cur=start;for(let i=0;i<d.steps.length;i++){const s=d.steps[i];same(label+" before pin "+i,G.textPin(cur),s.before);same(label+" source occurrences "+i,offsets(cur,s.old_text),s.before_offsets_utf16);same(label+" count "+i,s.before_offsets_utf16.length,s.occurrences);const next=splice(cur,s.before_offsets_utf16,s.old_text,s.new_text);same(label+" result pin "+i,G.textPin(next),s.after);same(label+" positioned offsets "+i,s.after_offsets_utf16,s.before_offsets_utf16.map((x,k)=>x+k*(s.new_text.length-s.old_text.length)));same(label+" reverse "+i,splice(next,s.after_offsets_utf16,s.new_text,s.old_text),cur);cur=next;}same(label+" exact final text",cur,d.text);same(label+" exact final pin",G.textPin(cur),d.pin);return cur;}
  for(const [role,base,current]of [["wrapper","baseline_wrapper","current_wrapper"],["workflow","baseline_workflow","current_workflow"],["assembler","baseline_assembler","current_assembler"]]){same("inverse baseline pin "+role,inverse.text[role].baseline,pin(base));same("forward/reverse "+role,derive(role,inverse.text[role],txt(base)),txt(current));}
  same("exact text groups",Object.fromEntries(Object.entries(inverse.text).map(([k,x])=>[k,x.steps.length])),{wrapper:56,workflow:17,assembler:20});
  for(const x of inverse.json){const b=JSON.parse(x.baseline_full_text),c=JSON.parse(x.current_full_text),f=clone(b),r=clone(c);same("JSON baseline pin "+x.role,G.textPin(x.baseline_full_text),x.baseline);same("JSON current pin "+x.role,G.textPin(x.current_full_text),x.current);same("JSON exact changed roots "+x.role,x.changed_roots.map(y=>y.key),Object.keys(b).filter(k=>js(b[k])!==js(c[k])));for(const d of x.changed_roots){same("JSON old root "+x.role+"/"+d.key,b[d.key],d.before);same("JSON new root "+x.role+"/"+d.key,c[d.key],d.after);f[d.key]=d.after;r[d.key]=d.before;}same("JSON forward "+x.role,JSON.stringify(f,null,2)+"\n",x.current_full_text);same("JSON reverse "+x.role,JSON.stringify(r,null,2)+"\n",x.baseline_full_text);}
  same("JSON root counts",inverse.json.map(x=>x.changed_roots.length),[12,3,5]);
  const byGit=new Map(Object.values(A).map(x=>[x.pin.git_blob,x]));
  for(const h of inverse.helper_selection){const b=byGit.get(h.baseline.git_blob),c=byGit.get(h.current.git_blob);check("helper selection complete bodies "+h.role,!!b&&!!c);if(b&&c)same("helper exact inverse "+h.role,derive("helper "+h.role,h.derivation,b.text),c.text);}
  for(const [name,role,records]of [["wrapper","current_wrapper",api.complete_wrapper_declarations],["baseline wrapper","baseline_wrapper",api.baseline_wrapper_declarations],["assembler","current_assembler",api.complete_assembler_declarations],["baseline assembler","baseline_assembler",api.baseline_assembler_declarations],...api.unchanged_complete_helper_declarations.map(x=>[x.role,x.role,x.declarations])]){same("independent declaration extraction "+name,D(txt(role),G),records);for(const d of records){check("header containment "+name+"/"+d.name,Number.isInteger(d.start_utf16)&&d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.definition_end_utf16&&d.definition_end_utf16<=txt(role).length);same("header exact "+name+"/"+d.name,txt(role).slice(d.start_utf16,d.header_end_utf16),d.header);same("body exact "+name+"/"+d.name,txt(role).slice(d.start_utf16,d.definition_end_utf16),d.definition);same("header pin "+name+"/"+d.name,G.textPin(d.header),d.header_pin);same("body pin "+name+"/"+d.name,G.textPin(d.definition),d.definition_pin);}}
  const cur=D(W,G),old=D(txt("baseline_wrapper"),G),cm=cur.map(x=>({name:x.name,header_identical:x.header===old.find(y=>x.name===y.name).header,body_identical:x.definition===old.find(y=>x.name===y.name).definition}));
  same("wrapper comparison actual",cm,api.wrapper_comparison);check("all31 signatures preserved",cur.length===31&&cm.every(x=>x.header_identical));same("22 whole wrapper functions unchanged",cm.filter(x=>x.body_identical).length,22);
  same("only nine changed wrapper functions",cm.filter(x=>!x.body_identical).map(x=>x.name).sort(),["common","result_contract","exact_native_bundle","intake_plan","original_recovered","restore","actual_intake","intake","pack"].sort());
  const ca=D(txt("current_assembler"),G),ba=D(txt("baseline_assembler"),G);check("four assembler generic functions unchanged",ca.length===5&&ca.filter(x=>x.name!=="main").every(x=>x.definition===ba.find(y=>y.name===x.name).definition));
  const f=n=>cur.find(x=>x.name===n).definition;
  check("native run guard binds exact master",f("result_contract").includes('expected["native_run_id"] == '+JSON.stringify(X.native_run_id)));
  check("old run identifier absent",!/52180825476|SevenFifteenThree|sevenfifteenthree/.test(W+WF));
  check("correct reconstruction manifest argument",WF.includes('--manifest "$GITHUB_WORKSPACE/'+O.artifacts.original_result.outer_manifest.path+'"'));
  check("correct reconstruction output argument",WF.includes('--output "$GITHUB_WORKSPACE/'+O.artifacts.original_result.file.path+'"'));
  check("generated output directory correct",WF.includes('mkdir -p "$GITHUB_WORKSPACE/'+O.artifacts.original_result.file.path.split("/").slice(0,-1).join("/")+'"'));
  check("workflow exact outer SHA",WF.includes("PREFIX_PLAN_SHA256: '"+pin("current_outer").sha256+"'"));
  same("outer wrapper bytes and hash",O.runner,{path:C.control_prefix+"/hosted_prefix_intake.py",sha256:pin("current_wrapper").sha256,bytes:pin("current_wrapper").bytes});
  check("runtime pinned exact nonnegative",f("pinned").includes('type(binding["bytes"]) is int')&&f("pinned").includes('binding["bytes"] >= 0'));same("pinned declared keys",api.descriptor_shape.runtime_pinned_keys,["path","sha256","bytes"]);
  check("first attempt and caps unchanged",["first_attempt","resource_limits","command","git","check_source","main","result_archive","base_arguments","prior_phase","clean_env"].every(n=>cm.find(x=>x.name===n)?.body_identical===true));
  const directory=obj("current_directory"),obs=directory.historical_first_collector_directory_observation,entries=obs.members;
  same("complete saved outer count",entries.length,1922);same("complete saved directory unique",new Set(entries.map(x=>x.name)).size,1922);
  same("complete expanded bytes",entries.reduce((s,x)=>s+x.bytes,0),304477602);
  same("maximum regular member",Math.max(...entries.filter(x=>!x.directory).map(x=>x.bytes)),39635184);
  const selected=entries.find(x=>x.name==="result_packet/native_result.zip");
  same("selected original ZIP metadata",selected,Object.fromEntries(Object.keys(selected).map(k=>[k,directory.selected_member[k]])));
  same("selected current result bytes/hash",[directory.selected_member.bytes,directory.selected_member.sha256],[O.artifacts.original_result.file.bytes,O.artifacts.original_result.file.sha256]);
  for(const [role,count,total]of [["carry_parts",68,281242406],["sixth_outer_parts",28,114386171],["base_parts_manifest",13,50903004]]){const v=obj(role),ps=v.parts;check("parts complete "+role,ps.length===count&&new Set(ps.map(x=>x.path)).size===count);same("part total "+role,ps.reduce((s,x)=>s+x.bytes,0),total);let at=0;for(let n=0;n<ps.length;n++){const q=ps[n];check("part exact bounded metadata "+role+"/"+n,Number.isInteger(q.bytes)&&q.bytes>0&&q.bytes<=4194304&&/^[0-9a-f]{64}$/.test(q.sha256));if(q.offset!==undefined)same("part contiguous offset "+role+"/"+n,q.offset,at);at+=q.bytes;}}
  const runtime=B.runtime,paths=runtime.paths,aliases=B.aliases,bind=new Map(runtime.bindings.map(x=>[x.path,x]));
  const wfPaths=WF.split("\n").filter(x=>/^\s+\/(?:research|reports|\.github)\//.test(x)).map(x=>x.trim().slice(1));
  same("workflow complete exact sparse paths",wfPaths,paths);same("131 unique checkout leaves",[paths.length,new Set(paths).size,runtime.bindings.length],[131,131,131]);
  same("runtime alias count",aliases.length,14);same("inherited leaf count",runtime.bindings.filter(x=>x.category==="EXACT_EXISTING_FIXED_PARENT_LEAF").length,117);
  same("opaque metadata count",runtime.bindings.filter(x=>x.opaque).length,110);
  for(const a of aliases){const x=bind.get(a.path);same("new checkout binding "+a.path,x.pin,a.pin);same("new complete body "+a.path,G.textPin(a.text),a.pin);}
  function canonicalNodes(label,nodes){for(const [sha,n]of Object.entries(nodes)){check(label+" complete "+sha,n.truncated===false);same(label+" canonical "+sha,G.treeHash(n.tree),sha);}}
  canonicalNodes("fixed parent nodes",runtime.complete_fixed_parent_nodes);
  function resolve(label,path,root,nodes,wanted){let sha=root,entry;for(const component of path.split("/")){const node=nodes[sha];if(!node){check(label+" complete path "+path,false,{missing:sha});return;}entry=node.tree.find(x=>x.path===component);if(!entry){check(label+" complete path "+path,false,{component});return;}sha=entry.sha;}check(label+" regular leaf "+path,entry.type==="blob"&&entry.mode==="100644");same(label+" leaf identity "+path,entry.sha,wanted.git_blob);if(entry.size!==undefined)same(label+" leaf size "+path,entry.size,wanted.bytes);}
  for(const x of runtime.bindings)if(x.category==="EXACT_EXISTING_FIXED_PARENT_LEAF")resolve("fixed parent",x.path,runtime.fixed_parent.tree,runtime.complete_fixed_parent_nodes,x.pin);
  for(const path of runtime.generated_not_sparse_selected)check("generated archive is not checked out "+path,!paths.includes(path));
  check("no wrong Carry prefix",!paths.some(x=>x.includes("AfterCarry624")));
  function descriptors(x,out=[]){if(x&&typeof x==="object"){if(typeof x.path==="string"&&typeof x.sha256==="string"&&Number.isInteger(x.bytes))out.push(x);for(const y of Object.values(x))descriptors(y,out);}return out;}
  for(const d of descriptors(O)){if(runtime.generated_not_sparse_selected.includes(d.path))continue;const x=bind.get(d.path);check("outer actual consumer exists "+d.path,!!x);if(x)same("outer actual consumer identity "+d.path,{sha256:x.pin.sha256,bytes:x.pin.bytes},{sha256:d.sha256,bytes:d.bytes});}
  const authority=obj("execution_authority"),be=authority.primary,term=obj("executed_baseline_terminal");
  same("actually executed baseline tuple",[be.head,be.tree,be.run,be.job,be.attempt,be.conclusion],["aade2e997597febfd4011619c3a33f4637f6d459","361cc027e421bddfc1800bce1c825c939b6a643f",52195700673,161405521690,1,"success"]);
  same("actual baseline run id",term.run.id,be.run);same("actual baseline run head",term.run.head_sha,be.head);same("actual baseline run conclusion",term.run.conclusion,"success");
  const job=term.jobs.jobs.find(x=>x.id===be.job);check("actual baseline job success",!!job&&job.conclusion==="success");
  canonicalNodes("executed baseline",be.complete_control_path_binding.nodes);
  for(const b of be.complete_control_path_binding.bindings)resolve("executed baseline",b.path,be.tree,be.complete_control_path_binding.nodes,{git_blob:b.entry.sha,bytes:b.entry.size});
  const donor=obj("input_donor_execution");canonicalNodes("executed helper donor",donor.nodes);for(const b of donor.bindings)resolve("executed helper donor",b.path,donor.root,donor.nodes,{git_blob:b.entry.sha,bytes:b.entry.size});
  same("parent ancestry exact",[K.PARENT_ANCESTRY.serial_native_edges,K.PARENT_ANCESTRY.maximum_effective_ancestry_depth],[2,18]);
  check("successor ancestry guard exact",f("actual_intake").includes('ancestry["serial_native_edges"] == 3')&&f("actual_intake").includes('ancestry["maximum_effective_ancestry_depth"] == 19')&&f("actual_intake").includes('ancestry["root_input"] == parent_receipt["ancestry"]["root_input"]'));
  check("full record preservation executable",f("actual_intake").includes('all(modules[name] == item for name, item in old_modules.items())'));
  check("no new source target",!WF.includes("11779edc")&&!W.includes("EightBulkPhaseNineSeventhProfile"));
  for(const role of ["scope","contract","dependencies"])check("actual625 remains null "+role,Object.values(obj(role).actual625).every(x=>x===null));
  check("API actual625 null",api.actual625===null);check("current execution fields null",Object.values(authority.current).every(x=>x===null));
  check("no claimed performance",obj("scope").performance_unmeasured===true&&obj("contract").helper_contract.measured_performance===null);
  check("originals opaque LOCAL no author actions",obj("contract").authority.new_original_requests===0&&obj("contract").authority.binary_body_reads===0&&obj("contract").authority.LOCAL_remote_gets===0&&obj("contract").authority.proof_replay===0&&obj("contract").authority.ref_mutations===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.sixth-after-carry624.author-static-checks.v1",status:failed.length?"BLOCKED":"PASS",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,scope:"Pure ordinary-text, exact source-schema, metadata, positioned inverses and canonical saved-tree checks. No runtime, proof execution, opaque body or original acquisition.",actual625:null};
}
