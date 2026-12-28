function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}

const pythonBlocks=s=>{const ms=[...s.matchAll(/^(def|class) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[2],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));};
const pyJson=(x)=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
function stable(v){return JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);}
function checkControl(I,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:pass===true}),eq=(name,a,b)=>ok(name,stable(a)===stable(b));
 const M=Object.fromEntries(I.references.map(r=>[r.alias,r])),T=k=>{if(!M[k])throw Error("Missing complete input: "+k);return M[k].text;},J=k=>JSON.parse(T(k));
 const pin=(name,text,expected)=>eq(name,H(text),{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob});
 const include=(name,text,parts)=>ok(name,parts.every(x=>text.includes(x)));
 const meta=k=>J("metadata/"+k),cur=k=>J("current/"+k),C=cur("cases/run-52305013482/CASE.json"),P=C.providers[0],R=J("external/result"),U=J("external/union"),A=cur("INPUT_AUTHORITY.json"),plan=cur("RECEIVE_PLAN.json"),B=cur("binding/ACTUAL_SOURCE_BINDING.json"),K=cur("binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),E=cur("binding/ACTUAL_GIT_EVIDENCE.json");
 const receiver=T("current/receive_originals.py"),validator=T("current/validate_originals.py"),workflow=T("current/workflow_candidate.yml.txt"),stage=T("current/NativeGate.stage.py.txt"),old=T("baseline/receive_originals.py"),D=cur("CONTROL_DELTA.json");
 const core="8c44f0c8b920958b41823af8cf670f900ba20672",bound="daff66395d03072166a9b8f5e2798f7fce0ac475",final="1f1761ddb6356fe8dd90422e3fb90a0f703c9cf4",prefix="research/checkpoints/serotine95-receive-task42-original",module="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier";
 eq("current source, binding and final", [I.source_commit,I.binding_commit,I.author_final],[core,bound,final]);
 eq("current source prefix",I.source_prefix,prefix);eq("input count",I.reference_count,I.references.length);
 eq("input bytes",I.reference_bytes,I.references.reduce((n,x)=>n+x.pin.bytes,0));eq("unique input aliases",new Set(I.references.map(x=>x.alias)).size,I.references.length);
 for(const r of I.references){pin("complete ordinary reference "+r.alias,r.text,r.pin);ok("immutable ordinary locator "+r.alias,/^https:\/\/(?:raw\.githubusercontent\.com|api\.github\.com)\/.+/.test(r.url));}
 eq("metadata-only parser input",J("external/input").log,null);
 for(const [key,sha,parent] of [
 ["core-meta",core,"d4647d321c6a3610e86044dc4cd0eb88052b145d"],
 ["bound-meta",bound,core],["author-meta","9ae0f3ffd16bea8e76af26f2161780d88914e40d",bound],
 ["final-meta",final,"9ae0f3ffd16bea8e76af26f2161780d88914e40d"]]){
  eq("actual commit "+key,meta(key).sha,sha);eq("sole parent "+key,meta(key).parents.map(x=>x.sha),[parent]);
 }
 eq("current actual source tree",meta("core-meta").tree.sha,"cb3a50e45ab5809d9c019be9d05f87605b789f39");
 eq("binding source/tree/subtree",[B.source_commit,B.source_tree,B.source_subtree],[core,meta("core-meta").tree.sha,"06fd1f06c1f444a4a6ea3109c5175fc96916753e"]);
 eq("bound contract source identity",[K.source_commit,K.reviewed_source_commit,K.source_tree,K.source_subtree],[core,core,B.source_tree,B.source_subtree]);
 eq("exact source additions and no modifications",[B.actual_additions,B.actual_modifications,B.actual_deletions],[18,0,0]);
 eq("actual binding source files",B.files.length,18);eq("actual recursive source listing",meta("source-subtree").sha,B.source_subtree);eq("untruncated source listing",meta("source-subtree").truncated,false);
 eq("source evidence listing",E.source_listing,meta("source-subtree"));eq("source evidence commit",E.commit,meta("core-meta"));
 eq("source path chain length",E.source_path_chain.length,3);
 for(let i=0;i<3;i++){const x=E.source_path_chain[i],tree=meta("source-tree:"+i);eq("source path tree "+i,tree.sha,x.tree);eq("source path segment "+i,tree.tree.find(z=>z.path===x.segment)?.sha,x.sha);if(i<2)eq("source path link "+i,x.sha,E.source_path_chain[i+1].tree);}
 eq("source root binding",E.source_path_chain[0].tree,meta("core-meta").tree.sha);eq("source packet binding",E.source_path_chain[2].sha,B.source_subtree);
 eq("parent root binding",meta("parent-root-tree").sha,meta("source-parent-meta").tree.sha);
 eq("parent research link",meta("parent-root-tree").tree.find(x=>x.path==="research").sha,meta("parent-research-tree").sha);
 eq("parent checkpoints link",meta("parent-research-tree").tree.find(x=>x.path==="checkpoints").sha,meta("parent-checkpoints-tree").sha);
 eq("complete parent checkpoints metadata",meta("parent-checkpoints-tree"),E.parent_checkpoints_tree);
 ok("source packet absent in actual parent",!meta("parent-checkpoints-tree").tree.some(x=>x.path==="serotine95-receive-task42-original"));
 const leaf=Object.fromEntries(meta("source-subtree").tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 eq("exact eighteen source leaves",Object.keys(leaf).length,18);
 for(const f of B.files){pin("source complete binding "+f.path,T("current/"+f.path),f);eq("actual Git source leaf "+f.path,[leaf[f.path]?.type,leaf[f.path]?.sha,leaf[f.path]?.size],["blob",f.git_blob,f.bytes]);}
 for(const x of meta("source-subtree").tree.filter(x=>!x.path.includes("/")))eq("source top-level preserved at author final "+x.path,meta("directory").find(y=>y.name===x.path)?.sha,x.sha);
 for(const [f,p] of Object.entries(cur("CURRENT_FILE_MANIFEST.json").files))pin("current manifest "+f,T("current/"+f),p);
 for(const [f,p] of Object.entries(plan.input_pins))pin("prepared input "+f,T("current/"+f),p);
 for(const [key,text] of [["receiver",receiver],["validator",validator],["workflow",workflow],["prepared_plan",T("current/RECEIVE_PLAN.json")]]){
  pin("bound "+key+" pin",text,B[key+"_pin"]);pin("contract "+key+" pin",text,K[key+"_pin"]);
 }
 eq("bound schema",K.report_schema,"p196-one-bundle-task42-receiver-control-review-v1");
 eq("review directory",K.report_directory,prefix+"/control-reviews/");eq("bound author",K.author,I.source_author);
 eq("bound ready state",K.ready_to_activate,false);eq("two non-author controls",K.two_distinct_non_author_reviewers_required,true);
 eq("current binding unarmed",B.ready_to_activate,false);eq("original source parent",B.source_parent,meta("core-meta").parents[0].sha);
 const block=pythonBlocks(receiver),baseline=pythonBlocks(old),F=cur("FUNCTION_BINDINGS.json");
 eq("complete callable names",Object.keys(block),Object.keys(baseline));eq("callable count",Object.keys(block).length,26);
 eq("only four current callable changes",Object.keys(block).filter(k=>block[k]!==baseline[k]),["review_gate","publish_group","publish_batch","main"]);
 eq("twenty-two literal callables",Object.keys(block).filter(k=>block[k]===baseline[k]).length,22);
 for(const row of F.rows){pin("callable before "+row.name,baseline[row.name],row.before);pin("callable after "+row.name,block[row.name],row.after);eq("callable literal flag "+row.name,row.literal,baseline[row.name]===block[row.name]);}
 eq("literal full validator",validator,T("baseline/validate_originals.py"));eq("literal full strict stage",stage,T("baseline/NativeGate.stage.py.txt"));
 eq("validator size",H(validator).bytes,14690);eq("strict stage size",H(stage).bytes,5290);
 eq("actual producer contains exact stage once",T("external/controller").split(stage).length-1,1);
 pin("delta validator pin",validator,D.literal.validator);pin("delta stage pin",stage,D.literal.native_stage);
 for(const [which,before,after,n] of [["receiver",old,receiver,9],["workflow",T("baseline/workflow_candidate.yml.txt"),workflow,2]]){
  const d=D[which];eq(which+" frame count",d.replacements.length,n);pin(which+" baseline pin",before,d.before);pin(which+" current pin",after,d.after);
  let f=before;
  for(let i=0;i<d.replacements.length;i++){const x=d.replacements[i];eq(which+" forward frame multiplicity "+i,f.split(x.before).length-1,x.count);f=f.split(x.before).join(x.after);}
  eq(which+" complete forward",f,after);
  let b=after;
  for(let i=d.replacements.length-1;i>=0;i--){const x=d.replacements[i];eq(which+" inverse frame multiplicity "+i,b.split(x.after).length-1,x.count);b=b.split(x.after).join(x.before);}
  eq(which+" complete inverse",b,before);
 }
 const prior=meta("baseline-control");eq("prior control exact source",prior.source_commit,D.baseline.source_commit);eq("prior control status",prior.status,"PASS");
 eq("prior report actual commit",meta("baseline-control-meta").sha,"5c9325ce3819e01a2424cf6762f219c9b29d62d9");
 eq("baseline whole receiver binding",prior.receiver_sha256,H(old).sha256);eq("baseline whole validator binding",prior.validator_sha256,H(validator).sha256);
 const identity={run_id:52305013482,job_id:161761059917,run_attempt:1,head:"0b227d3fc280de75e0bd8d2a4b959e2656009382"};
 eq("actual original identity",Object.fromEntries(Object.keys(identity).map(k=>[k,C.original[k]])),identity);
 eq("saved result identity",R.identity,identity);eq("saved metadata input identity",J("external/input").identity,identity);
 eq("artifact tuple",[C.original.artifact_id,C.original.artifact_name,C.original.zip_bytes,C.original.zip_sha256,C.original.tar_member,C.original.tar_bytes,C.original.tar_sha256],[18053982265,"serotine95-affine-nine-consumers-bundle-52305013482-1",10361373,"73ca009b78c598f2b15f7e9982230670ff0b510655cc8fa90d41e30399694a41","r95-affine-nine-consumers-evidence.tar.gz",10395646,"b0823e11118a6447928f8a5189f781df08d304f3f99acafbc14d708793653727"]);
 const artifact=cur("ARTIFACT_METADATA.json").artifacts.filter(x=>x.id===C.original.artifact_id);eq("sole selected bundle metadata",artifact.length,1);
 eq("artifact exact name,size,hash,run,head",[artifact[0].name,artifact[0].size_in_bytes,artifact[0].digest,artifact[0].workflow_run.id,artifact[0].workflow_run.head_sha],[C.original.artifact_name,C.original.zip_bytes,"sha256:"+C.original.zip_sha256,identity.run_id,identity.head]);
 eq("one current provider and eight endpoints",[C.providers.length,plan.selected_module_count,plan.group_count,plan.full_endpoint_count,C.selected_member_count,plan.selected_member_count],[1,1,1,8,10,10]);
 eq("module order",plan.module_order,[module]);eq("provider module",P.module,module);
 const endpointNames=["admissible_one_five_ten_fourth_le_sixteen","actual196_one_five_ten_fourth_le_sixteen","no_admissible_into_ten_thirteen_eighteen","actual196_ten_thirteen_eighteen_impossible","actual196_ten_four_nine_zero_impossible","actual196_ten_four_eighteen_zero_impossible","actual196_one_five_thirteen_nine_incoming","actual196_one_five_thirteen_nine_return_frontier"],endpoints=endpointNames.map(x=>module+"."+x);
 eq("eight exact endpoints",P.endpoints,endpoints);eq("accepted endpoints",P.accepted_record.endpoints,endpoints);eq("numeric imported types",P.accepted_record.explicit_imported_types,8);
 eq("full selected result counts",R.fixed_counts,{modules:1,endpoints:8,native_stages:3,retained_providers:126,prospective_modules:127});
 eq("saved native acceptance status",R.status,"TRANSCRIPT_VALID_FULL_NATIVE_RESULT");eq("saved native result checks",[R.checks_passed,R.checks_failed],[150,0]);eq("saved whole cohort accepted",R.full_cohort_native_acceptance,true);
 eq("saved accepted set",R.verified_accepted_modules,[module]);eq("accepted count",[R.accepted_module_count,R.accepted_endpoint_count,R.native_stage_count],[1,8,3]);
 eq("case accepted record",P.accepted_record,R.accepted[0]);eq("separate saved accepted record",J("external/accepted"),R.accepted[0]);
 eq("complete original partition",C.original_partition,{accepted:[module],failed:[],incomplete_unaccepted:[],unattempted:[]});eq("partition same result",C.original_partition,R.partition);
 eq("no failed or unattempted selected modules",[R.failed_stages.length,R.failed_stage_axiom_diagnostics.length,R.unverified_module_scope.length],[0,0,0]);
 eq("case formal scope",C.original_scope,J("external/scope"));eq("scope copy",T("current/cases/run-52305013482/ORIGINAL_SCOPE.json"),T("external/scope"));pin("scope complete pin",T("external/scope"),C.original_scope_pin);
 const S=C.original_scope.targets[0],G=J("external/genuine");
 eq("source original authority",P.source_authority.commit,"e239adf758721315335a28fc16ca5633f7fb4cae");eq("audit original authority",P.audit_authority.commit,"8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f");
 for(const [name,authority,copy] of [["source",P.source_authority,"sources"],["audit",P.audit_authority,"audits"]]){
  pin(name+" original authority",T("external/"+name),authority);pin(name+" selected pin",T("external/"+name),P[name]);
  eq(name+" compiled original copy",T("external/compiled-"+name),T("external/"+name));
  eq(name+" receiver copy",T("current/cases/run-52305013482/"+copy+"/OneFiveThirteenNineReturnFrontier.lean.txt"),T("external/"+name));
  eq(name+" scope authority",S[name+"_origin_commit"],authority.commit);
 }
 pin("saved genuine report",T("external/genuine"),R.accepted_authority[0].source_review);
 eq("saved genuine proof source",G.source_origin_commit,P.source_authority.commit);eq("saved genuine audit source",G.audit_origin_commit,P.audit_authority.commit);
 eq("source packet preserved",C.original_source_packet_commit,"d06c3647d214c0af59e5f964caf565d65fc5d440");
 eq("scope source packet",C.original_scope.source_commit,C.original_source_packet_commit);
 eq("case type inventory",P.full_type,R.full_type_inventory.modules[0]);eq("genuine endpoints",G.endpoints,endpoints);
 const decls=declarations(T("external/source")),audits=auditExamples(T("external/audit")),counts=[7,8,7,8,9,9,9,9],rawBytes=[198,212,181,197,222,223,1073,3981];
 eq("eight explicit imported examples",audits.length,8);
 for(let i=0;i<8;i++){const e=endpoints[i],raw=rawType(decls[endpointNames[i]]),args=explicitArgs(raw);
  eq("raw source type "+e,P.full_type.raw_public_types[e],raw);eq("raw audit type "+e,P.full_type.raw_expanded_types[e],audits[i].raw);
  eq("complete audit/source type "+e,audits[i].raw,raw);eq("raw byte length "+e,H(raw).bytes,rawBytes[i]);
  eq("trimmed public type "+e,P.full_type.full_public_types[e],raw.trim());eq("trimmed audit type "+e,P.full_type.full_expanded_types[e],audits[i].raw.trim());
  eq("complete argument order "+e,P.full_type.argument_order[e],args);eq("explicit caller count "+e,args.length,counts[i]);eq("saved caller count "+e,P.full_type.explicit_argument_counts[e],counts[i]);
  eq("exact imported caller "+e,audits[i].call.replace(/\s+/g," ").trim(),[e,...args].join(" "));
  for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])eq("genuine complete "+key+" "+e,G[key][e],P.full_type[key][e]);
 }
 const sourceImports=[...T("external/source").matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
 eq("three complete imports",P.imports,sourceImports);eq("exact scope imports",S.imports,P.imports);
 eq("complete old object map size",Object.keys(C.expected_old_objects).length,126);eq("saved old map",C.expected_old_objects,R.complete_expected_old_objects);
 eq("historical union counts",[U.provider_count,U.ready_provider_count,U.source_object_files,U.ready_source_object_files,U.providers.length],[126,126,252,252,126]);
 const unionObjectMap=Object.fromEntries(U.providers.map(x=>[x.module,{bytes:x.object.bytes,sha256:x.object.sha256}]));
 eq("all original old object identities",C.expected_old_objects,unionObjectMap);
 for(const row of U.providers)eq("actual selected old object "+row.module,C.expected_old_objects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256});
 ok("Task42 excluded from historical imports",!U.order.includes(module));ok("separately retained Task33 excluded from original126",!U.order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 eq("historical versus selected prospective versus portable pool",[C.original_old_module_count,A.old_module_count,A.prospective_import_provider_count,B.historical_provider_count,B.prospective_selected_provider_count,B.known_portable_pool_before,B.known_portable_pool_after_if_admitted],[126,126,127,126,127,127,128]);
 for(const dep of P.imports){const row=U.providers.find(x=>x.module===dep);ok("direct dependency exists "+dep,!!row);eq("direct source/object pair "+dep,P.direct_dependency_pins[dep],{source:{bytes:row.source.bytes,sha256:row.source.sha256},object:{bytes:row.object.bytes,sha256:row.object.sha256}});}
 const modulePath=module.replaceAll(".","/"),object={bytes:5043904,sha256:"e454e7cef5ebe2a97c1715ad47356922dfa6eee222d49f2cbd803cd76e432374"};
 eq("accepted object full pin",P.object,object);eq("accepted object result",R.accepted[0].object,object);
 eq("selected seven role paths",P.member_paths,{source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+module+"/audit.lean.txt",accepted_record:"accepted-modules/"+module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"});
 eq("three shared members",C.shared_member_paths,{artifact_bindings:"artifact-bindings.json",dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json"});
 eq("ten distinct selected members",new Set([...Object.values(P.member_paths),...Object.values(C.shared_member_paths)]).size,10);
 const SB=cur("STAGE_RECORD_BINDINGS.json"),stagePins=[],allowedAxioms=["Classical.choice","Quot.sound","propext"],runtime=C.runtime;
 eq("exact runtime strict flags",runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]);eq("runtime resource limits",[runtime.address_space_limit_bytes,runtime.max_native_wall_seconds],[8589934592,1200]);
 eq("exact official checker",runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 eq("exact Lean runtime",runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 eq("exact three stage bindings",SB.bindings,R.stage_record_bindings);eq("three accepted receipt bindings",SB.accepted_receipts,P.accepted_record.stage_receipts);
 const names=["01-compile","01-replay","01-audit"],sizes=[2861,2809,2827],hashes=["b76995132201f16961b8f1ff23b9de9cef2a98731ac4bb55268f107e0618c44e","6c913b46727979b7141be2c16db4948a9a774e589cf11a59637f4400619e4ddc","27f3ecb735ad0d18a67756ae92c73a43e4c8fb3758e2d7b2e357e08e0cf54519"];
 eq("three stage records",R.stages.length,3);
 for(let i=0;i<3;i++){const s=R.stages[i],body={...s};delete body.name;const h=H(pyJson(body));stagePins.push(h);
  eq("saved stage serialization "+names[i],body,P.saved_stage_records[i]);eq("stage name "+i,s.name,names[i]);eq("stage module "+i,s.module,module);
  eq("stage exact byte/hash "+i,[h.bytes,h.sha256],[sizes[i],hashes[i]]);
  const wanted=SB.serialized_record_pins.find(x=>x.name===names[i]);pin("stage serialized Git/SHA pin "+i,pyJson(body),wanted);
  eq("accepted receipt "+i,P.accepted_record.stage_receipts[i],{name:names[i],sha256:h.sha256,status:"PASS"});
  eq("stage PASS conditions "+i,[s.status,s.returncode,s.timed_out,s.interrupted,s.failure,s.warning_seen],["PASS",0,false,false,null,false]);
  eq("stage source preservation "+i,s.source_hashes_before,{[module]:P.source.sha256});eq("stage source after "+i,s.source_hashes_after,s.source_hashes_before);
  eq("stage object after "+i,s.object_hashes_after,{[module]:object});eq("stage object before "+i,s.object_hashes_before,{[module]:i===0?null:object});
  eq("stage full direct dependencies "+i,s.direct_dependency_bindings,Object.fromEntries(Object.entries(P.direct_dependency_pins).map(([k,v])=>[k,v.object])));eq("stage dependency context "+i,s.dependency_context_sha256,C.dependency_context_sha256);
  eq("stage work context "+i,s.cwd,runtime.context_path);eq("stage address cap "+i,s.address_space_limit_bytes,8589934592);
  ok("stage measured wall/affinity "+i,s.elapsed_seconds>=0&&s.aggregate_wall_seconds>=s.elapsed_seconds&&s.aggregate_wall_seconds<=1200&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0]));
  const env=s.environment;eq("stage thread and locale "+i,[env.LEAN_NUM_THREADS,env.KERNEL_REPLAY_JOBS,env.KERNEL_REPLAY_BATCH_SIZE,env.LC_ALL],["1","1","1","C"]);eq("stage LEAN_PATH "+i,env.LEAN_PATH,runtime.context_path);
  eq("stage exact environment keys "+i,Object.keys(env).sort(),["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR","RUNNER_TRACKING_ID"].sort());
  if(i===1){eq("replay official flags",s.command.slice(1),["-v",module]);ok("replay official checker command",s.command[0].endsWith("/lean4checker"));eq("replay axiom record",SB.bindings[i].observed_axioms,{});}
  else {eq("Lean strict command flags "+i,s.command.slice(1,5),runtime.flags);ok("Lean command executable "+i,s.command[0].endsWith("/toolchain/bin/lean"));
   eq("Lean command task "+i,s.command.slice(5),i===0?["-o",modulePath+".olean",modulePath+".lean"]:["ImportedAudit1.lean"]);
   eq("full axiom endpoint coverage "+i,Object.keys(SB.bindings[i].observed_axioms).sort(),endpoints.slice().sort());
   for(const e of endpoints)eq("standard axiom set "+i+" "+e,SB.bindings[i].observed_axioms[e].slice().sort(),e===endpoints[2]?["Quot.sound","propext"]:allowedAxioms);
  }
 }
 eq("final accepted axiom endpoint coverage",Object.keys(P.accepted_record.observed_axioms).sort(),endpoints.slice().sort());
 for(const e of endpoints)eq("accepted standard axioms "+e,P.accepted_record.observed_axioms[e].slice().sort(),e===endpoints[2]?["Quot.sound","propext"]:allowedAxioms);
 const caps={max_metadata_bytes:1048576,max_object_bytes:5043904,max_selected_total_bytes:8263217,max_tar_gzip_bytes:10395646,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:10361373,max_zip_members:32,max_zip_uncompressed_bytes:10395646};
 eq("exact measured limits",C.limits,caps);eq("authority limits",A.caps.limits,caps);
 const sevenBytes=P.source.bytes+P.audit.bytes+P.object.bytes+H(pyJson(P.accepted_record)).bytes+stagePins.reduce((n,x)=>n+x.bytes,0);
 eq("selected seven exact byte subtotal",sevenBytes,5117489);eq("derived aggregate cap",sevenBytes+3*caps.max_metadata_bytes,caps.max_selected_total_bytes);
 const ac=J("external/accounting");eq("closed intake accounting",[ac.original_acquisitions,ac.wrapper_entries_total,ac.rejected_pre_generic_entries,ac.actual_generic_validator_entries,ac.archive_transfers],[1,2,1,1,0]);
 eq("one actual proof sequence",[ac.strict_compiles,ac.official_same_object_replays,ac.full_imported_audits,ac.old_module_builds,ac.old_module_replays],[1,1,1,0,0]);
 eq("receiver preserves wrapper qualification",[C.original_parser_entry_accounting.original_acquisitions,C.original_parser_entry_accounting.wrapper_entries,C.original_parser_entry_accounting.rejected_before_generic,C.original_parser_entry_accounting.generic_validator_entries],[1,2,1,1]);
 eq("closed original terminal/parser",[C.original_terminal_latch,C.saved_parser_latch],["CLOSED_SPENT1","CLOSED_SPENT1"]);
 eq("single unspent archive latch",[C.archive_latch.owner,C.archive_latch.state,C.archive_latch.requests,C.archive_latch.maximum_requests],["Root95","UNREQUESTED0",0,1]);
 include("current archive evidence",C.archive_latch.evidence,["d4647d321c6a3610e86044dc4cd0eb88052b145d","18053982265","two wrapper"]);
 eq("historical accepted custody still pending",[ac.permanent_git_object_custody_pending,ac.selected_provider_pool_append_performed],[true,false]);
 const fields=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"];
 eq("exact six binding fields",B.activation_fields,fields);eq("activation intent six fields",cur("ACTIVATION_INTENT.json").allowed_activation_fields,fields);
 eq("prepared inactive status",plan.status,"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 for(const k of fields.slice(1))eq("unarmed null "+k,plan[k],null);
 eq("original request caps and no retry",[plan.original_download_limit,plan.per_original_download_limit,plan.automatic_retry,plan.forbidden_ref_mutation],[1,1,false,true]);
 eq("immutable-only API mutations",plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"]);
 eq("data-only plan",[plan.native_processes,plan.accepted_proof_replays],[0,0]);eq("current workflow path",plan.workflow_path,".github/workflows/research-serotine95-receive-task42.yml");
 eq("current output prefix",plan.output_prefix,"research/checkpoints/serotine95-received-task42-original");
 eq("case output prefix",C.output_prefix,plan.output_prefix+"/run-52305013482");
 eq("forbidden workflows bound",plan.forbidden_active_workflows,K.forbidden_active_workflows);ok("native workflow excluded",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 include("current receiver prefix and tuple",receiver,['PREFIX = "'+prefix+'"',"(52305013482, 18053982265)"]);
 include("current runtime schema and non-author gate",block.review_gate,["p196-one-bundle-task42-receiver-plan-v1","p196-one-bundle-task42-receiver-control-review-v1",'report["reviewer"] != "Native117 /root/native117_retry"',"len(reviewers) == 2",'report["source_commit"] == source','report["checks_failed"] == 0','report["checks_passed"] > 0']);
 include("exact activation parent, scope and code guards",block.review_gate,['[config["activation_base"]]','config["prepared_plan_sha256"]','git_show(source, PREFIX + "/" + name) == raw','config["full_endpoint_count"] == 8','len(set(modules)) == 1','case["archive_latch"]["requests"] == 0','"CLOSED_SPENT1"']);
 include("exact allowed plan mutations",block.review_gate,['changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")','{k: v for k, v in config.items() if k not in changed}']);
 include("one persisted archive transfer",block.receive,['group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})','STATE["original_download_requests"] += 1','STATE["original_download_requests"] <= 1','record_state()','with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)']);
 ok("write latch precedes archive transfer",block.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<block.receive.indexOf('with api("actions/artifacts/"'));
 eq("only one archive request call",receiver.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)').length-1,1);
 include("strict transport operation allowlist",block.api,['method == "GET" and read_ok','method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")','suffix in ORIGINAL_ZIPS']);
 include("token-free anonymous redirected request",block.api,['parsed.scheme == "https"','not parsed.username and not parsed.password','parsed.port in (None, 443)','headers={"User-Agent": SAFE_HEADERS["User-Agent"]}','Anonymous original transfer failed; no retry']);
 include("strict archive member controls",block.receive,["Duplicate ZIP name","Special/encrypted ZIP member","Single exact raw bundle member","Actual raw tar.gz pin","Only regular nonsparse tar members","Duplicate tar member","Every exact selected original member required","Selected aggregate cap"]);
 include("partial transfer retained",block.copy_bounded,["saved.write(block)","saved.flush()","partial bytes retained"]);
 eq("two per-module stage multipliers",receiver.split('"original_stage_receipts": 3 * len(verified)').length-1,2);
 include("batch exactly three stages",block.publish_batch,['"original_stage_receipts": 3,','"received_original_requests": 1','"ref_mutations": 0']);
 include("publication after validation",block.receive,["validator.validate_original_members(case, members)","original_stage_receipts"]);
 include("full reviewed descriptor",block.publish_group,["p196-verified-original-modules-receiving-v2","selected_member_count",'case["selected_member_count"] + 6']);
 include("no automatic retry after failure",block.main,["Existing receiving directory; no retry","UNKNOWN_NO_RETRY","CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED","CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"]);
 include("current workflow commands",workflow,[prefix+"/receive_originals.py",prefix+"/validate_originals.py","fetch-depth: 0","persist-credentials: false","cancel-in-progress: false","if: always()","retention-days: 90"]);
 ok("no stale packet path in workflow",!workflow.includes("serotine95-receive-task33-original"));
 include("validator selected eight full type and receipt guards",validator,["full_type","full_public_types","observed_axioms","stage_receipts","direct_dependency_pins","expected_old_objects"]);
 ok("no native or refs subprocess call",![...receiver.matchAll(/subprocess\.[A-Za-z_]+\(([^\n]+)/g)].some(m=>!/git/.test(m[1])));
 const AR=meta("author-report"),AP=meta("author-receipt");eq("author current source",AR.source_commit,core);eq("author separate evidence counts",[AR.current_checks_passed,AR.current_checks_failed,AP.returned_checks_passed,AP.returned_checks_failed],[407,0,448,0]);
 eq("author source unchanged after core",AP.source_unchanged_after_core,true);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-task42-receiver-independent-checks-v1",source_commit:core,binding_commit:bound,author_final:final,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,stage_record_pins:stagePins,selected_exact_member_bytes:sevenBytes,reference_count:I.reference_count,reference_bytes:I.reference_bytes,author_suite_executions:0,prior_control_suite_executions:0,source_proof_replays:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0};
}
