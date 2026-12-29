"use strict";
const {H}=require("./hash_runtime.cjs");
const V=require("./review_utils.cjs");
function checkControl(B){
  const checks=[],check=(name,pass)=>checks.push({name,pass:pass===true});
  const eq=(name,a,b)=>check(name,V.equal(a,b));
  const j=s=>JSON.parse(s),pair=v=>({bytes:v.bytes,sha256:v.sha256});
  const F=B.files,Q=B.binding_files,Rf=B.refs,M=B.metadata;
  const C=j(F["cases/run-52415921890/CASE.json"]),P=j(F["RECEIVE_PLAN.json"]);
  const D=j(F["CONTROL_DELTA.json"]),S=j(Q["binding/ACTUAL_SOURCE_BINDING.json"]);
  const K=j(Q["binding/REVIEW_CONTRACT.json"]),G=j(Q["binding/ACTUAL_GIT_TREE.json"]);
  const R=j(Rf.result.text),A=j(Rf.authority.text),U=j(Rf["runtime/PROVIDER_UNION138.json"].text);
  const T=j(F["FULL_TYPE_INVENTORY.json"]),SB=j(F["STAGE_RECORD_BINDINGS.json"]);
  const IA=j(F["INPUT_AUTHORITY.json"]),RA=j(F["RUNTIME_AUTHORITY.json"]);
  const core=j(M.core_commit.text),bound=j(M.binding_commit.text),author=j(M.author_commit.text),docs=j(M.author_docs_commit.text);
  const tree=j(M.actual_core_subtree.text),finaltree=j(M.author_final_subtree.text);
  const receiver=F["receive_originals.py"],validator=F["validate_originals.py"],workflow=F["workflow_candidate.yml.txt"];
  const baseline=Rf["baseline/receive_originals.py"].text;
  const constants={source:"ee0e3ae54affaad16999e7042afcc192d054c4d8",binding:"45ab1226ad20a95f6b1cd2e34a5eb37820cc28ce",
    author:"d4da9ddae839abf2864bf8de3dc76f487ae3f862",parent:"f84f59ec019c4224861a5f13a8212fdd7dbcb5fc",
    native:"fb3da5520d9d97bf9b6c118e121e19a103a9b8e8",prefix:"research/checkpoints/serotine95-receive-next-two-return-frontier-original"};
  eq("current source identity",B.identity.core,constants.source);
  eq("current binding identity",B.identity.binding,constants.binding);
  eq("current author final",B.identity.author_final,constants.author);
  eq("current prefix",B.identity.prefix,constants.prefix);
  eq("source actual commit",core.sha,constants.source);
  eq("source actual tree",core.tree.sha,"50c1179863cb4564e76a22cb54c1c1bd445cb51d");
  eq("source sole acceptance parent",core.parents.map(p=>p.sha),[constants.parent]);
  eq("binding actual commit",bound.sha,constants.binding);
  eq("binding sole source parent",bound.parents.map(p=>p.sha),[constants.source]);
  eq("author docs sole binding parent",docs.parents.map(p=>p.sha),[constants.binding]);
  eq("author final sole docs parent",author.parents.map(p=>p.sha),[docs.sha]);
  eq("author final actual tree",author.tree.sha,B.identity.author_tree);
  eq("source binding current identity",S.source_commit,constants.source);
  eq("source binding tree",S.source_tree,core.tree.sha);
  eq("source binding actual subtree",S.source_subtree,tree.sha);
  eq("source binding current author",S.source_author,"Native117 /root/native117_retry");
  eq("bound contract current identity",K.reviewed_source_commit,constants.source);
  eq("bound contract exact schema",K.report_schema,"p196-one-bundle-next-two-return-frontier-receiver-control-review-v1");
  eq("source tree complete",tree.truncated,false);
  eq("author tree complete",finaltree.truncated,false);
  eq("core tree independent evidence",tree,G.subtree);
  eq("core commit independent evidence",core,G.commit);
  eq("core complete leaf count",tree.tree.filter(x=>x.type==="blob").length,21);
  eq("core source texts count",Object.keys(F).length,21);
  eq("core source binding count",S.source_files.length,21);
  let chain=core.tree.sha;
  for(const [i,row]of G.path_chain.entries()){
    eq("path chain parent "+i,row.parent_tree,chain);
    eq("path chain segment "+i,row.entry.path,constants.prefix.split("/")[i]);
    check("path chain type "+i,row.entry.type==="tree"&&row.entry.mode==="040000");chain=row.entry.sha;
  }
  eq("source prefix complete path chain",chain,tree.sha);
  for(const row of S.source_files){
    const rel=row.path.slice(constants.prefix.length+1),pin=H(F[rel]);
    check("whole source pin "+rel,["bytes","sha256","git_blob"].every(k=>row[k]===pin[k]));
    const leaf=tree.tree.find(x=>x.path===rel),fl=finaltree.tree.find(x=>x.path===rel);
    check("actual source leaf "+rel,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes);
    check("author final preserves "+rel,!!fl&&fl.sha===pin.git_blob&&fl.size===pin.bytes&&fl.mode==="100644");
  }
  for(const [rel,text]of Object.entries(Q)){
    const pin=H(text),leaf=finaltree.tree.find(x=>x.path===rel);
    check("actual binding preserved "+rel,!!leaf&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.mode==="100644");
  }
  for(const [id,r]of Object.entries(Rf))eq("whole ordinary ref "+id,H(r.text),r.pin);
  for(const [id,r]of Object.entries(M))eq("whole Git metadata "+id,H(r.text),r.pin);
  for(const [name,rel]of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]]){
    eq("bound contract program "+name,H(F[rel]),K[name+"_pin"]);
    eq("source binding program "+name,H(F[rel]),S[name+"_pin"]);
  }
  for(const [path,pin]of Object.entries(P.input_pins))eq("plan input "+path,H(F[path]),pin);
  eq("plan workflow full pin",H(workflow),P.workflow_pin);
  eq("plan exact CASE pin",H(F[P.cases[0].path]),P.cases[0].pin);
  eq("plan exact case count",P.cases.length,1);
  eq("source current scope",S.scope,{groups:1,modules:2,endpoints:3,original_stage_receipts:6,selected_members:17,historical_providers:138});
  eq("source current plan remains inactive",P.status,"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
  for(const key of ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])eq("unfrozen field "+key,P[key],null);
  eq("prepared authority",P.prepared_input_parent,constants.parent);
  eq("plan owner","Root95",P.owner);
  check("current author excluded",receiver.includes('report["reviewer"] != "Native117 /root/native117_retry"'));
  check("two distinct current reviewers",receiver.includes('require(len(reviewers) == 2, "Distinct non-author controls")'));
  check("six and only six mutable activation fields",receiver.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
  check("review current program pins",receiver.includes('report["receiver_sha256"] == sha(receiver_raw) and report["validator_sha256"] == sha(validator_raw)'));
  check("review current workflow and plan",receiver.includes('report["workflow_sha256"] == sha(workflow_raw) and report["prepared_plan_sha256"] == sha(prepared)'));
  check("review actual source files",receiver.includes('git_show(source, PREFIX + "/" + name) == raw'));
  check("review schema current",receiver.includes('report["schema"] == "'+K.report_schema+'"'));
  check("review pin full bytes",receiver.includes('require(pins(raw) == expected["pin"]'));
  eq("current reviewer is nonauthor",B.identity.reviewer,"Serotine134 /root/verification_access");
  check("current reviewer differs",B.identity.reviewer!==S.source_author&&B.identity.reviewer!==P.owner);
  eq("receiver frame count",D.receiver.frames.length,11);
  eq("workflow frame count",D.workflow.frames.length,2);
  for(const [kind,oldText,newText]of [["receiver",baseline,receiver],["workflow",Rf["baseline/workflow_candidate.yml.txt"].text,workflow]]){
    eq(kind+" whole before pin",H(oldText),D[kind].before_pin);
    eq(kind+" whole after pin",H(newText),D[kind].after_pin);
    const forward=V.applyFrames(oldText,D[kind].frames),inverse=V.applyFrames(newText,D[kind].frames,true);
    eq(kind+" complete forward",forward.text,newText);eq(kind+" complete inverse",inverse.text,oldText);
    for(const f of D[kind].frames){
      check(kind+" positional frame "+f.id,forward.log.some(x=>x.id===f.id&&x.occurrences===f.count)&&inverse.log.some(x=>x.id===f.id&&x.occurrences===f.count));
    }
  }
  const oldDefs=V.topDefs(baseline),newDefs=V.topDefs(receiver);
  eq("all top-level callable names",Object.keys(newDefs),Object.keys(oldDefs));
  eq("top-level callable count",Object.keys(newDefs).length,25);
  const changed=[];
  for(const name of Object.keys(newDefs)){const literal=newDefs[name]===oldDefs[name];if(!literal)changed.push(name);check("callable classification "+name,literal===D.callable_comparison.literal_names.includes(name));}
  eq("only four changed callable bodies",changed,["review_gate","publish_group","publish_batch","main"]);
  const cls=s=>s.slice(s.indexOf("class NoRedirect"),s.indexOf("\nOPENER ="));
  eq("literal redirect class and method",cls(receiver),cls(baseline));
  eq("validator whole literal",validator,Rf["baseline/validate_originals.py"].text);
  eq("validator exact length",H(validator).bytes,14690);
  eq("producer stage whole literal",F["NativeGate.stage.py.txt"],Rf["baseline/NativeGate.stage.py.txt"].text);
  eq("producer stage exact length",H(F["NativeGate.stage.py.txt"]).bytes,5290);
  const controller=Rf["runtime/prepare_next_history_gate.py"].text,stage=F["NativeGate.stage.py.txt"];
  eq("actual current controller stage occurrence",V.occurrences(controller,stage).length,1);
  check("current producer record exact",controller.includes(SB.original_record_function.text));
  eq("producer record pin",H(SB.original_record_function.text),SB.original_record_function.pin);
  eq("producer controller origin pin",H(controller),{bytes:SB.original_stage.bytes,sha256:SB.original_stage.sha256,git_blob:SB.original_stage.git_blob});
  eq("producer stage extracted pin",H(stage),SB.original_stage.extracted_pin);
  eq("both dynamic receipt multipliers literal",V.occurrences(receiver,'"original_stage_receipts": 3 * len(verified)').length,2);
  check("current fixed batch six receipts",newDefs.publish_batch.includes('"original_stage_receipts": 6,'));
  for(const id of ["baseline_native_control","baseline_v1_control"]){
    const r=j(Rf[id].text);
    check("prior corrected current PASS "+id,r.status==="PASS"&&r.source_commit===D.baseline_source&&r.checks_failed===0);
    eq("prior receiver pin "+id,r.receiver_sha256,D.receiver.before_pin.sha256);
    eq("prior literal validator pin "+id,r.validator_sha256,H(validator).sha256);
    eq("prior workflow pin "+id,r.workflow_sha256,D.workflow.before_pin.sha256);
  }
  eq("corrected baseline source",D.baseline_source,"6079e3fa7e9c7534e58da0156bd164b194b19bda");
  const identity={head:"7f27361d57a6f8cad0c08f052a739d0d474af96f",run_id:52415921890,job_id:162139352668,run_attempt:1};
  eq("accepted result identity",R.identity,identity);
  eq("accepted authority identity",A.identity,identity);
  for(const [k,v]of Object.entries(identity))eq("CASE original "+k,C.original[k],v);
  eq("current one archive artifact",C.original.artifact_id,18101220754);
  check("current only archive ID in code",receiver.includes("ORIGINAL_IDS = ((52415921890, 18101220754),)"));
  const savedMeta=j(Rf["artifact-metadata"].text),selected=savedMeta.artifacts.filter(a=>a.id===18101220754),artifact=j(F["ARTIFACT_METADATA.json"]);
  eq("exact one saved artifact selection",selected.length,1);eq("complete saved artifact metadata",artifact,selected[0]);
  eq("outer frozen size",artifact.size_in_bytes,C.original.zip_bytes);
  eq("outer frozen digest",artifact.digest,"sha256:"+C.original.zip_sha256);
  eq("outer frozen head",artifact.workflow_run.head_sha,identity.head);
  eq("outer frozen run",artifact.workflow_run.id,identity.run_id);
  eq("bundle name",artifact.name,C.original.artifact_name);
  eq("saved artifact not expired",artifact.expired,false);
  check("original run push completed success",R.original_metadata.run.event==="push"&&R.original_metadata.run.status==="completed"&&R.original_metadata.run.conclusion==="success");
  check("original job completed success",R.original_metadata.job.id===identity.job_id&&R.original_metadata.job.run_id===identity.run_id&&R.original_metadata.job.status==="completed"&&R.original_metadata.job.conclusion==="success");
  eq("original source authority",C.original_source_packet_commit,constants.native);
  eq("saved result native core",R.source_core,constants.native);
  check("saved result complete valid acceptance",R.transcript_valid===true&&R.full_cohort_native_acceptance===true&&R.checks_passed===252&&R.checks_failed===0);
  eq("saved accepted modules",R.accepted_module_count,2);eq("saved accepted endpoints",R.accepted_endpoint_count,3);eq("saved stages",R.native_stage_count,6);
  eq("saved full partition",R.partition,C.original_partition);
  eq("all accepted and no failed suffix",C.original_partition,{accepted:P.module_order,failed:[],incomplete_unaccepted:[],unattempted:[]});
  eq("CASE full cohort true",C.full_cohort_acceptance_present,true);
  eq("old context provider count",C.original_old_module_count,138);
  eq("saved result provider union pin",R.provider_union_pin,Rf["runtime/PROVIDER_UNION138.json"].pin);
  eq("current type inventory whole literal",F["FULL_TYPE_INVENTORY.json"],Rf["runtime/FULL_TYPE_INVENTORY.json"].text);
  eq("saved result whole type inventory",R.full_type_inventory,T);
  eq("current scope whole literal",F["cases/run-52415921890/ORIGINAL_SCOPE.json"],Rf["actual-frozen-scope"].text);
  eq("saved scope whole literal",Rf["frozen-scope"].text,Rf["actual-frozen-scope"].text);
  eq("CASE scope",C.original_scope,j(Rf["frozen-scope"].text));
  eq("CASE scope pin",C.original_scope_pin,H(Rf["frozen-scope"].text));
  eq("runtime closure literal",RA.contents,j(Rf["runtime/minimal-dependency-closure.json"].text));
  eq("runtime checker binary",C.runtime.checker_sha256,RA.contents.toolchain.checker.sha256);
  eq("runtime Lean binary",C.runtime.lean_sha256,RA.contents.toolchain.lean.sha256);
  eq("strict flags",C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]);
  eq("selected138 count",U.providers.length,138);eq("selected138 unique",new Set(U.providers.map(p=>p.module)).size,138);
  eq("selected138 order",U.order,U.providers.map(p=>p.module));
  const oldObjects=Object.fromEntries(U.providers.map(p=>[p.module,pair(p.object)]));
  eq("complete old CASE object map",C.expected_old_objects,oldObjects);
  eq("complete old saved result object map",R.complete_expected_old_objects,oldObjects);
  eq("complete old INPUT_AUTHORITY object map",IA.expected_old_objects,oldObjects);
  for(const p of U.providers){
    check("historical complete source/object pair "+p.module,Number.isSafeInteger(p.source.bytes)&&p.source.bytes>0&&/^[0-9a-f]{64}$/.test(p.source.sha256)&&Number.isSafeInteger(p.object.bytes)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256));
  }
  const modules=C.providers.map(p=>p.module);
  eq("selected exact module order",modules,P.module_order);
  eq("saved accepted exact module order",R.accepted.map(p=>p.module),modules);
  eq("saved authority exact module order",A.accepted.map(p=>p.module),modules);
  eq("all two providers selected",C.providers.length,2);
  eq("all three endpoints selected",C.providers.reduce((n,p)=>n+p.endpoints.length,0),3);
  eq("selected member count",C.selected_member_count,17);
  const avail=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
  const sourceMap=Object.fromEntries(C.original_scope.targets.map(p=>[p.module,p.source_sha256]));
  const emptyMap=Object.fromEntries(modules.map(m=>[m,null]));
  const receipts=[],acceptedBodies=[],interfaceRows=[];let deps=0,numeric=0,known=0;
  const LL=V.losslessJSON(Rf.result.text);
  eq("lossless ordinary JSON interpretation",V.ordinary(LL),R);
  for(const [i,p]of C.providers.entries()){
    const idx=i+1,tag=String(idx).padStart(2,"0"),name=p.module.split(".").pop();
    const source=F["cases/run-52415921890/sources/"+name+".lean.txt"],audit=F["cases/run-52415921890/audits/"+name+".lean.txt"];
    const authority=A.accepted[i],ft=p.full_type;
    eq("provider index "+idx,p.original_target_index,idx);
    eq("provider source full pin "+idx,H(source),p.source);eq("provider audit full pin "+idx,H(audit),p.audit);
    eq("source ordinary authority "+idx,source,Rf["target"+idx+"/source"].text);
    eq("audit ordinary authority "+idx,audit,Rf["target"+idx+"/audit"].text);
    eq("accepted record literal "+idx,p.accepted_record,R.accepted[i]);
    eq("accepted authority record literal "+idx,p.accepted_record,authority.accepted_record);
    eq("accepted object literal "+idx,p.object,authority.object);
    eq("original stage records literal "+idx,p.saved_stage_records,authority.original_stage_records.map(s=>Object.fromEntries(Object.entries(s).filter(([k])=>k!=="name"))));
    eq("full type inventory literal "+idx,ft,T.modules[i]);
    eq("accepted authority full inventory "+idx,ft,authority.full_type_inventory);
    eq("source origin literal "+idx,p.source_authority,authority.source_origin);
    eq("audit origin literal "+idx,p.audit_authority,authority.audit_origin);
    const imports=[...source.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
    eq("whole direct imports "+idx,imports,p.imports);
    eq("accepted direct imports "+idx,imports,authority.imports);
    eq("direct dependency exact set "+idx,Object.keys(p.direct_dependency_pins).sort(),[...imports].sort());
    for(const dep of imports){eq("complete direct source/object "+idx+" "+dep,p.direct_dependency_pins[dep],avail[dep]);deps++;}
    const ex=V.auditExamples(audit);eq("all imported examples "+idx,ex.length,p.endpoints.length);
    for(const [ei,ep]of p.endpoints.entries()){
      const raw=V.rawHeader(source,ep.split(".").pop()),eraw=ex[ei].raw,args=V.binderNames(raw);
      eq("complete raw public type "+ep,raw,ft.raw_public_types[ep]);
      eq("complete public type "+ep,raw.trim(),ft.full_public_types[ep]);
      eq("complete raw imported type "+ep,eraw,ft.raw_expanded_types[ep]);
      eq("complete imported type "+ep,eraw.trim(),ft.full_expanded_types[ep]);
      eq("same full imported/public statement "+ep,raw.trim(),eraw.trim());
      eq("complete ordered caller binders "+ep,args,ft.argument_order[ep]);
      eq("numeric argument count "+ep,args.length,ft.explicit_argument_counts[ep]);
      const body=ex[ei].body.replace(/^by\s+exact\s+/,"");
      eq("exact direct/by-exact caller "+ep,body,ep+" "+args.join(" "));
      check("source print command "+ep,source.includes("#print axioms "+ep));
      check("audit print command "+ep,audit.includes("#print axioms "+ep));
      const axs=p.accepted_record.observed_axioms[ep];
      check("standard accepted axiom set "+ep,Array.isArray(axs)&&new Set(axs).size===axs.length&&axs.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
      interfaceRows.push({module:p.module,endpoint:ep,raw_bytes:H(raw).bytes,caller_count:args.length,raw_type_pin:H(raw)});
    }
    const ar=p.accepted_record;
    check("standalone acceptance only "+idx,ar.status==="STANDALONE_ACCEPTED_MODULE"&&ar.canonical_replay_key===null&&ar.trace===null&&ar.canonical_verifier_invoked===false&&ar.ledger_written===false);
    check("no old replay credit "+idx,ar.old_module_builds===0&&ar.old_module_replays===0&&ar.old_mathematical_credit===0);
    eq("accepted source pin "+idx,{bytes:ar.source_bytes,sha256:ar.source_sha256},pair(p.source));
    eq("accepted source head "+idx,ar.source_commit,identity.head);
    eq("accepted source packet "+idx,ar.original_source_packet_commit,constants.native);
    eq("accepted context hash "+idx,ar.dependency_context_sha256,C.dependency_context_sha256);
    eq("accepted endpoints "+idx,ar.endpoints,p.endpoints);
    eq("accepted complete endpoint count "+idx,ar.explicit_imported_types,p.endpoints.length);
    const before={...emptyMap};for(let n=0;n<i;n++)before[modules[n]]=C.providers[n].object;
    const after={...before,[p.module]:p.object};
    for(const [ki,kind]of ["compile","replay","audit"].entries()){
      const si=i*3+ki,s=R.stages[si],ln=LL.stages[si],saved=p.saved_stage_records[ki];
      const withoutName=Object.fromEntries(Object.entries(ln).filter(([k])=>k!=="name")),raw=V.pythonJSON(withoutName)+"\n",pin=H(raw);
      receipts.push({name:tag+"-"+kind,...pin,numeric_tokens:V.numericTokens(withoutName)});
      numeric+=V.numericTokens(withoutName).length;known+=pin.bytes;
      eq("stage current name "+si,s.name,tag+"-"+kind);
      eq("stage saved body "+si,V.ordinary(withoutName),saved);
      eq("stage full serialization pin "+si,pin,((x)=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}))(SB.serialized_record_pins[si]));
      eq("stage accepted hash "+si,pin.sha256,ar.stage_receipts[ki].sha256);
      eq("stage binding hash "+si,pin.sha256,R.stage_record_bindings[si].receipt_sha256);
      check("all original PASS flags "+si,s.status==="PASS"&&s.returncode===0&&s.failure===null&&!s.warning_seen&&!s.timed_out&&!s.interrupted);
      eq("stage module "+si,s.module,p.module);eq("stage kind "+si,s.kind,kind);
      eq("whole source map before "+si,s.source_hashes_before,sourceMap);
      eq("whole source map after "+si,s.source_hashes_after,sourceMap);
      eq("whole object map before "+si,s.object_hashes_before,kind==="compile"?before:after);
      eq("whole object map after "+si,s.object_hashes_after,after);
      eq("stage object-only dependencies "+si,s.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,avail[dep].object])));
      eq("stage context hash "+si,s.dependency_context_sha256,C.dependency_context_sha256);
      eq("stage actual working directory "+si,s.cwd,C.runtime.context_path);
      const lean=R.stages[i*3].command[0],checker=ar.checker.path,path=p.module.replace(/\./g,"/");
      const command=kind==="compile"?[lean,...C.runtime.flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...C.runtime.flags,"ImportedAudit"+idx+".lean"];
      eq("stage official command "+si,s.command,command);
      check("runtime paths original "+si,lean.endsWith("/runtime/toolchain/bin/lean")&&checker.endsWith("/runtime/checker/.lake/build/bin/lean4checker"));
      eq("same checker binary "+si,ar.checker.sha256,C.runtime.checker_sha256);
      check("environment exact bounded keys "+si,V.equal(Object.keys(s.environment).sort(),["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR",...(s.environment.RUNNER_TRACKING_ID!==undefined?["RUNNER_TRACKING_ID"]:[])].sort()));
      check("single native threads "+si,s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
      check("native environment paths "+si,s.environment.LEAN_PATH===C.runtime.context_path&&s.environment.LEAN_SYSROOT===lean.split("/").slice(0,-2).join("/")&&s.environment.LC_ALL==="C");
      check("single CPU and exact memory "+si,s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&s.address_space_limit_bytes===C.runtime.address_space_limit_bytes);
      check("bounded original stage clocks "+si,["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(s[k])&&s[k]>=0&&s[k]<=C.runtime.max_native_wall_seconds));
      check("stage log pin metadata only "+si,/^[0-9a-f]{64}$/.test(s.log_sha256));
    }
    const abody=V.pythonJSON(LL.accepted[i])+"\n",apin=H(abody);
    eq("accepted record serialization "+idx,apin,((x)=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}))(SB.serialized_accepted_record_pins[i]));
    acceptedBodies.push({module:p.module,...apin});known+=apin.bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
    const expectedPaths={source:"actual-target-files/"+p.module.replace(/\./g,"/")+".lean",object:"actual-target-files/"+p.module.replace(/\./g,"/")+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/"+tag+"-compile.json",replay_receipt:"stages/"+tag+"-replay.json",audit_receipt:"stages/"+tag+"-audit.json"};
    eq("exact seven selected member paths "+idx,p.member_paths,expectedPaths);
    avail[p.module]={source:pair(p.source),object:p.object};
  }
  eq("exact five full direct dependency pairs",deps,5);
  eq("six receipts total",receipts.length,6);
  eq("all61 original numeric tokens",numeric,61);
  eq("stage metadata numeric count",SB.original_numeric_token_count,numeric);
  eq("serialized receipt names",receipts.map(x=>x.name),SB.accepted_receipts.map(x=>x.name));
  eq("all original stage bindings literal",SB.bindings,R.stage_record_bindings);
  eq("CASE accepted records literal",C.original_accepted_records,R.accepted);
  eq("three shared member paths",C.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"});
  eq("all unique17 paths",new Set([...Object.values(C.shared_member_paths),...C.providers.flatMap(p=>Object.values(p.member_paths))]).size,17);
  eq("known selected bytes",known,5190602);
  eq("known selected cap metadata",known,IA.caps.known_selected_bytes);
  eq("three shared1MiB caps",C.limits.max_selected_total_bytes,known+3*1048576);
  eq("exact selected total cap",C.limits.max_selected_total_bytes,8336330);
  eq("largest selected object cap",C.limits.max_object_bytes,Math.max(...C.providers.map(p=>p.object.bytes)));
  eq("largest selected object exact",C.limits.max_object_bytes,3706864);
  eq("exact ZIP cap",C.limits.max_zip_bytes,10877496);
  eq("exact ZIP identity size",C.original.zip_bytes,C.limits.max_zip_bytes);
  eq("exact inner gzip cap",C.limits.max_tar_gzip_bytes,10918440);
  eq("exact ZIP uncompressed cap",C.limits.max_zip_uncompressed_bytes,10918440);
  eq("exact inner identity size",C.original.tar_bytes,C.limits.max_tar_gzip_bytes);
  eq("inner saved tuple",R.original_inner_bundle,{member:C.original.tar_member,bytes:C.original.tar_bytes,sha256:C.original.tar_sha256,mode:"standalone"});
  eq("unchanged total uncompressed cap",C.limits.max_total_uncompressed_bytes,134217728);
  eq("current archive owner and latch",((x)=>({owner:x.owner,state:x.state,requests:x.requests,maximum_requests:x.maximum_requests}))(C.archive_latch),{owner:"Root95",state:"UNREQUESTED0",requests:0,maximum_requests:1});
  eq("closed original and parser",[C.original_terminal_latch,C.saved_parser_latch],["CLOSED_SPENT1","CLOSED_SPENT1"]);
  const invocation=j(Rf["parser-execution-metadata"].text);
  check("saved original/parser accounting only",invocation.actual_original_requests===1&&invocation.actual_parser_invocations===1&&invocation.synthetic_parser_invocations===0&&invocation.artifact_archive_requests===0);
  check("no received carrier claim",invocation.received_carrier===null&&S.current_received_carrier===null);
  const guards=[
    ["persist unknown before ZIP",'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})'],
    ["persist state before request",'record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"'],
    ["single ZIP access",'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:'],
    ["bounded transfer failure bytes",'Transfer exceeds frozen byte limit; partial bytes retained'],
    ["exact ZIP hash",'len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]'],
    ["exact inner hash",'len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]'],
    ["safe ZIP type",'mode in (0, stat.S_IFREG, stat.S_IFDIR) and not item.flag_bits & 1'],
    ["ZIP duplicate rejection",'len({item.filename for item in infos}) == len(infos)'],
    ["one exact ZIP member",'len(regular) == 1 and regular[0].filename == original["tar_member"]'],
    ["regular tar only",'item.isfile() and not item.issparse() and not item.linkname'],
    ["tar duplicate rejection",'item.name not in seen'],
    ["tar extent cap",'item.offset_data + item.size <= uncompressed_size'],
    ["selected aggregate cap",'selected_total <= limits["max_selected_total_bytes"]'],
    ["all selected members required",'set(members) == set(wanted)'],
    ["anonymous signed redirect",'anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})'],
    ["no signed credential forwarding",'parsed.scheme == "https" and allowed and not parsed.username and not parsed.password and parsed.port in (None, 443)'],
    ["fail closed no retry",'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"'],
    ["additive destination only",'tree_lookup(base_tree, path, cache) is None'],
    ["publication exact scope",'path.startswith(prefix + "/")'],
    ["actual publication parent",'[p["sha"] for p in actual["parents"]] == [parent]'],
    ["actual publication Git leaf",'leaf["sha"] == pins(raw)["git_blob"] and leaf["size"] == len(raw)'],
    ["current output join",'case["output_prefix"] == config["output_prefix"] + "/" + case["case_id"]'],
    ["strict API write allowlist",'method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")'],
    ["original closed gate",'case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'],
    ["failure bytes preserved",'group[key] = pins(path.read_bytes())']
  ];
  for(const [name,needle]of guards)check("source guard "+name,receiver.includes(needle));
  eq("single literal archive statement",V.occurrences(receiver,'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:').length,1);
  check("no refs endpoint in executable",!receiver.includes('"git/refs')&&!receiver.includes("'git/refs"));
  check("no subprocess proof invocation",!receiver.includes("subprocess.Popen")&&V.occurrences(receiver,"subprocess.check_output(").length===2);
  check("closed transcript endpoint absent",!receiver.includes('"/logs"')&&!receiver.includes('"/logs?"'));
  check("workflow current paths",!workflow.includes("return-frontier-five")&&V.occurrences(workflow,constants.prefix).length===4);
  check("workflow source syntax before receive",workflow.indexOf("python3 -m py_compile")<workflow.indexOf("python3 -u"));
  check("workflow one receiver invocation",V.occurrences(workflow,"receive_originals.py receive").length===1);
  check("workflow immutable git reachability",workflow.includes("fetch-depth: 0")&&workflow.includes("persist-credentials: false"));
  check("workflow resource caps",workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600"));
  check("workflow always retains evidence",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true"));
  eq("source-only author remains distinct",j(Rf.author_report.text).author,S.source_author);
  check("author evidence only attributed",j(Rf.author_report.text).source_checks===393&&j(Rf.author_report.text).binding_checks===63&&j(Rf.author_returned.text).checks_failed===0);
  check("author returned CJS qualification",j(Rf.author_returned.text).whole_returned_cjs===true&&j(Rf.author_returned.text).node_cli==="SUPPLIED_NOT_EXECUTED");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"serotine134-current-next2-receiver-source-checks-v1",source_commit:constants.source,binding_commit:constants.binding,
    checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed,
    derived:{top_level_callables:25,literal_top_level_callables:21,literal_redirect_method:1,receiver_frames:11,workflow_frames:2,
      interfaces:interfaceRows,receipts,accepted_records:acceptedBodies,numeric_token_count:numeric,direct_dependency_pairs:deps,
      historical_providers:138,known_selected_bytes:known,selected_total_cap:C.limits.max_selected_total_bytes,
      ordinary_reference_count:Object.keys(Rf).length,ordinary_reference_bytes:Object.values(Rf).reduce((n,r)=>n+r.pin.bytes,0),
      core_texts:Object.keys(F).length,binding_texts:Object.keys(Q).length,actual_metadata_texts:Object.keys(M).length},
    operations:{receiver_invocations:0,validator_invocations:0,original_requests:0,archive_requests:0,transcript_parser_invocations:0,native_processes:0,proof_replays:0,opaque_body_reads:0,ref_mutations:0}};
}
module.exports={checkControl};
