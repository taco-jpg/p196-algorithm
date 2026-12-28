"use strict";
function sorted(v){return Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;}
function same(a,b){return JSON.stringify(sorted(a))===JSON.stringify(sorted(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}


function pythonJSON(v){return JSON.stringify(sorted(v),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}
function blocks(s){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));}
function pair(v){return {bytes:v.bytes,sha256:v.sha256};}
function run(input,H){
 const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});}
 const R=Object.fromEntries(input.references.map(r=>[r.key,r])),text=k=>R[k].content,J=k=>JSON.parse(text(k));
 const prefix="research/checkpoints/serotine95-receive-four-clock-repair-original",core="f11b77fbd33cba918412e9c5f250bbfed2ee890a";
 const current=p=>text("current:"+p),C=p=>J("current:"+p);
 const receiver=current("receive_originals.py"),validator=current("validate_originals.py"),workflow=current("workflow_candidate.yml.txt"),stage=current("NativeGate.stage.py.txt");
 const b=blocks(receiver),old=blocks(text("baseline:receive_originals.py")),delta=C("CONTROL_DELTA.json"),plan=C("RECEIVE_PLAN.json"),c=C("cases/run-52323865770/CASE.json");
 const bound=J("sealed:binding/ACTUAL_SOURCE_BINDING.json"),contract=J("sealed:binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),root=J("authority:0"),account=J("authority:2"),union=J("current-authority:1"),st=C("STAGE_RECORD_BINDINGS.json"),g=input.git_evidence;
 const mods=c.providers.map(p=>p.module),scope=c.original_scope,types={},wanted=new Set(Object.values(c.shared_member_paths));
 for(const r of input.references)ck("whole ordinary input "+r.key,r.complete===true&&pinEq(H(r.content),r.hash)&&/^[a-f0-9]{40}$/.test(r.ref));
 ck("reference keys unique",Object.keys(R).length===input.references.length);
 ck("actual single-parent source",same(g.commits[core].parents.map(x=>x.sha),["32ca80aa3252b44445fe91a92fb4e3806fe2f0ac"]));
 ck("actual core tree",g.commits[core].tree.sha===bound.source_tree&&g.corePath.leaf.sha===bound.source_subtree);
 const ds=g.diffs[core];
 ck("only22 source additions",ds.length===22&&ds.every(x=>x.status==="ADD"&&x.path.startsWith(prefix+"/")&&x.after.mode==="100644"));
 for(const f of bound.files){const r=R["current:"+f.path],leaf=ds.find(x=>x.path===prefix+"/"+f.path)?.after;ck("actual current Git leaf "+f.path,!!r&&pinEq(r.hash,f)&&leaf?.sha===f.git_blob&&leaf.size===f.bytes);}
 ck("bound22 files",bound.files.length===22);
 const lineage=["32ca80aa3252b44445fe91a92fb4e3806fe2f0ac",core,"57ae460614fc9cd8948a6b2e877fbaecc77467b8","b0b6fefa97d917974fb4898127cc2e96c7ad64b4","2214605d70102e0a66f67330db615eeb576477f4"];
 for(let i=2;i<lineage.length;i++){const k=lineage[i],d=g.diffs[k];ck("actual documentary sole-parent "+k,same(g.commits[k].parents.map(x=>x.sha),[lineage[i-1]]));ck("additive documentary scope "+k,d.every(x=>x.status==="ADD"&&x.path.startsWith(prefix+"/"))&&d.length===[2,14,2][i-2]);}
 ck("final exact subtree",g.finalPath.leaf.sha==="d6901c646bbbea2d0b5ef30efe6b9c5fc30aafc8");
 let forward=text("baseline:receive_originals.py");
 for(const [i,f] of delta.receiver_frames.entries()){ck("receiver frame count "+i,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
 ck("whole receiver forward",forward===receiver);let inverse=receiver;
 for(const f of [...delta.receiver_frames].reverse())inverse=inverse.split(f.after).join(f.before);
 ck("whole receiver inverse",inverse===text("baseline:receive_originals.py"));
 let wf=text("baseline:workflow_candidate.yml.txt");
 for(const [i,f] of delta.workflow_frames.entries()){ck("workflow frame count "+i,wf.split(f.before).length-1===f.count);wf=wf.split(f.before).join(f.after);}
 ck("whole workflow forward",wf===workflow);
 ck("literal validator",validator===text("baseline:validate_originals.py"));
 ck("all26 callable names",same(Object.keys(b),Object.keys(old))&&Object.keys(b).length===26);
 for(const n of delta.literal_callable_names)ck("literal mechanism "+n,b[n]===old[n]);
 ck("exact four changed callables",same(Object.keys(b).filter(n=>b[n]!==old[n]),delta.changed_callable_names));
 ck("22 literal mechanisms",delta.literal_callable_names.length===22);
 ck("both dynamic receipt formulas",receiver.split("3 * len(verified)").length-1===2);
 ck("batch12 receipts",b.publish_batch.includes('"original_stage_receipts": 12,'));
 ck("strict original stage",H(stage).bytes===5290&&H(stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d"&&text("current-authority:2").includes(stage));
 ck("literal producer serializer",pinEq(H(st.original_record_function.text),st.original_record_function.pin)&&text("current-authority:2").includes(st.original_record_function.text));
 const baseReview=J("authority:7");
 ck("baseline distinct non-author control",baseReview.status==="PASS"&&baseReview.source_commit===delta.baseline.source_commit&&baseReview.reviewer==="Serotine134 /root/verification_access"&&baseReview.checks_failed===0&&baseReview.checks_passed>0);
 ck("current schema",contract.report_schema==="p196-one-bundle-four-clock-repair-receiver-control-review-v1"&&bound.current_control_schema===contract.report_schema);
 ck("actual current binding identity",bound.source_commit===core&&contract.source_commit===core&&contract.reviewed_source_commit===core);
 ck("strict inactive current status",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&bound.ready_to_activate===false&&contract.ready_to_activate===false);
 for(const k of ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])ck("pending Root activation field "+k,plan[k]===null);
 ck("exact six mutable plan fields",same(bound.activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
 for(const [role,path] of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]]){const pin=H(current(path));ck("current contract/binding "+role,pinEq(pin,bound[role+"_pin"])&&pinEq(pin,contract[role+"_pin"]));}
 ck("bound current full source files",same(contract.current_source_files,bound.files));
 ck("current input14 pins",Object.keys(plan.input_pins).length===14);
 for(const [p,pin] of Object.entries(plan.input_pins))ck("prepared input "+p,pinEq(H(current(p)),pin));
 ck("exact one-group four-module nine-endpoint31member scope",plan.group_count===1&&plan.selected_module_count===4&&plan.full_endpoint_count===9&&plan.selected_member_count===31&&c.providers.length===4&&same(mods,plan.module_order));
 ck("actual case pin",pinEq(H(current(plan.cases[0].path)),plan.cases[0].pin));
 ck("closed original/parser and unspent archive",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 ck("one ordinary saved original admission",account.original_acquisitions===1&&account.wrapper_entries_total===1&&account.actual_generic_validator_entries===1&&account.archive_transfers===0);
 ck("saved full native acceptance456",root.transcript_valid===true&&root.full_cohort_native_acceptance===true&&root.checks_passed===456&&root.checks_failed===0&&root.accepted_module_count===4&&root.accepted_endpoint_count===9&&root.native_stage_count===12);
 ck("complete current original partition",same(root.partition,c.original_partition)&&same(root.partition.accepted,mods)&&["failed","unattempted","incomplete_unaccepted"].every(k=>root.partition[k].length===0));
 ck("verified accepted exact4",same(root.verified_accepted_modules,mods)&&same(c.original_accepted_records,c.providers.map(p=>p.accepted_record)));
 ck("original source769",c.original_source_packet_commit===root.source_core&&root.source_core==="769b6a2083131473efb4b6eb6ac80fa8253b0ecd");
 ck("actual frozen scope byte equality",current("cases/run-52323865770/ORIGINAL_SCOPE.json")===text("current-authority:0")&&pinEq(H(text("current-authority:0")),c.original_scope_pin));
 ck("frozen scope4/9/12/126",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.old_module_count===126&&same(scope.targets.map(t=>t.module),mods));
 const o=c.original,om=J("authority:1");
 ck("original identity exact",o.run_id===52323865770&&o.job_id===161825172236&&o.run_attempt===1&&o.head==="6830ca35cab705ff9ffa8ddee1ac7bf67b0ba78a"&&o.artifact_id===18063705293);
 ck("saved Root original run/job/head",root.original_metadata.run.id===o.run_id&&root.original_metadata.job.id===o.job_id&&root.original_metadata.run.head_sha===o.head&&root.original_metadata.run.run_attempt===o.run_attempt&&root.original_metadata.job.conclusion==="success");
 ck("exact ordinary artifact metadata",same(C("ARTIFACT_METADATA.json"),account.archive_metadata));
 const art=C("ARTIFACT_METADATA.json").artifacts.filter(a=>a.id===o.artifact_id);
 ck("unique current bundle artifact",art.length===1&&art[0].size_in_bytes===o.zip_bytes&&art[0].digest==="sha256:"+o.zip_sha256&&art[0].workflow_run.id===o.run_id&&art[0].workflow_run.head_sha===o.head&&art[0].name===o.artifact_name);
 ck("exact ZIP and inner pins",o.zip_bytes===11056801&&o.zip_sha256==="75ed25f43bfae856e82785742143f1b290a35ed8288397188f7c01ed496a9b93"&&o.tar_bytes===11094300&&o.tar_sha256==="01b6077e6c98fd993fb5116c593b78ff7b2891b0229c6185b4062f302371eb97"&&o.tar_member===account.inner_bundle.member&&o.tar_sha256===account.inner_bundle.sha256);
 ck("historical126 context",c.original_old_module_count===126&&union.provider_count===126&&union.source_object_files===252&&Object.keys(c.expected_old_objects).length===126);
 ck("whole old object membership",same(c.expected_old_objects,root.complete_expected_old_objects)&&same(Object.keys(c.expected_old_objects).sort(),union.providers.map(p=>p.module).sort()));
 for(const p of union.providers)ck("original historical object "+p.module,same(c.expected_old_objects[p.module],pair(p.object)));
 ck("exact accepted union pin",pinEq(H(text("current-authority:1")),root.provider_union_pin));
 ck("historical dependency context identity",c.dependency_context_sha256===c.providers[0].accepted_record.dependency_context_sha256&&c.providers.every(p=>p.accepted_record.dependency_context_sha256===c.dependency_context_sha256));
 ck("prospective130 only",bound.historical_provider_count===126&&bound.prospective_selected_provider_count===130&&bound.retention_performed===false&&account.selected_provider_pool_append_performed===false);
 ck("separate Task33/42 excluded",!mods.some(m=>/OneSixFourteenEightReturnObstruction|OneFiveThirteenNineReturnFrontier/.test(m))&&scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false);
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const expectedSource=Object.fromEntries(c.providers.map(p=>[p.module,p.source.sha256]));
 const before=Object.fromEntries(mods.map(m=>[m,null]));let knownBytes=0;
 for(let i=0;i<c.providers.length;i++){
  const p=c.providers[i],name=p.module,short=name.split(".").pop(),sp="cases/"+c.case_id+"/sources/"+short+".lean.txt",ap="cases/"+c.case_id+"/audits/"+short+".lean.txt";
  const source=current(sp),audit=current(ap),ex=extract(source,audit,name);types[name]=ex;
  ck("exact source/audit original origins "+short,source===text("current-authority:"+(7+i))&&audit===text("current-authority:"+(11+i))&&pinEq(H(source),p.source)&&pinEq(H(audit),p.audit));
  ck("current source/audit authority locators "+short,R["current-authority:"+(7+i)].ref===p.source_authority.commit&&R["current-authority:"+(7+i)].path===p.source_authority.path&&R["current-authority:"+(11+i)].ref===p.audit_authority.commit&&R["current-authority:"+(11+i)].path===p.audit_authority.path);
  const review=J("current-authority:"+(3+i));
  ck("prior complete genuine "+short,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.source_origin===p.source_authority.commit&&review.audit_origin===p.audit_authority.commit);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("complete current API "+short+" "+key,same(ex[key],p.full_type[key])&&same(ex[key],review[key]));}
  ck("literal complete source/audit types "+short,same(ex.raw_public_types,ex.raw_expanded_types)&&same(ex.endpoints,p.endpoints)&&same(ex.endpoints,p.full_type.endpoints));
  for(const ep of ex.endpoints)ck("complete imported caller "+ep,ex.calls[ep].name===ep&&same(ex.calls[ep].args,ex.argument_order[ep])&&ex.calls[ep].args.length===ex.explicit_argument_counts[ep]);
  ck("full axiom print inventories "+short,same([...source.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),ex.endpoints)&&same([...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),ex.endpoints));
  ck("saved exact accepted record "+short,same(p.accepted_record,J("authority:"+(3+i)))&&same(p.accepted_record,c.original_accepted_records[i])&&p.accepted_record.status==="STANDALONE_ACCEPTED_MODULE");
  ck("accepted exact source/object/runtime "+short,p.accepted_record.source_commit===o.head&&p.accepted_record.original_source_packet_commit===c.original_source_packet_commit&&p.accepted_record.source_sha256===p.source.sha256&&p.accepted_record.source_bytes===p.source.bytes&&same(p.accepted_record.object,p.object)&&p.accepted_record.checker.sha256===c.runtime.checker_sha256);
  ck("standalone no canonical promotion "+short,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&!p.accepted_record.canonical_verifier_invoked&&!p.accepted_record.ledger_written);
  ck("accepted endpoint/axiom scope "+short,same(p.accepted_record.endpoints,p.endpoints)&&p.accepted_record.explicit_imported_types===p.endpoints.length&&same(Object.keys(p.accepted_record.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(p.accepted_record.observed_axioms).every(a=>new Set(a).size===a.length&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  ck("original import order "+short,same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),p.imports)&&same(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const dep of p.imports)ck("SAME preceding accepted dependency "+short+" "+dep,available[dep]&&same(p.direct_dependency_pins[dep],available[dep]));
  const expectedPaths={source:"actual-target-files/"+name.replace(/\./g,"/")+".lean",object:"actual-target-files/"+name.replace(/\./g,"/")+".olean",audit:"original-target-inputs/"+name+"/audit.lean.txt",accepted_record:"accepted-modules/"+name+".json"};
  for(const kind of ["compile","replay","audit"])expectedPaths[kind+"_receipt"]="stages/"+String(i+1).padStart(2,"0")+"-"+kind+".json";
  ck("all7 exact original member names "+short,same(p.member_paths,expectedPaths)&&p.original_target_index===i+1&&Object.values(expectedPaths).every(path=>!wanted.has(path)));
  Object.values(expectedPaths).forEach(path=>wanted.add(path));
  ck("three saved receipts "+short,p.saved_stage_records.length===3&&p.accepted_record.stage_receipts.length===3);
  const after={...before,[name]:p.object};
  for(const [j,kind] of ["compile","replay","audit"].entries()){
   const n=String(i+1).padStart(2,"0")+"-"+kind,save=p.saved_stage_records[j],raw=root.stages.find(x=>x.name===n),expected={...raw};delete expected.name;
   ck("whole saved stage metadata "+n,!!raw&&same(save,expected));
   ck("stage PASS failure flags "+n,save.kind===kind&&save.module===name&&save.status==="PASS"&&save.returncode===0&&save.failure===null&&save.warning_seen===false&&save.timed_out===false&&save.interrupted===false);
   ck("whole source state "+n,same(save.source_hashes_before,expectedSource)&&same(save.source_hashes_after,expectedSource));
   ck("whole object state "+n,same(save.object_hashes_before,kind==="compile"?before:after)&&same(save.object_hashes_after,after));
   ck("original stage direct dependency/context "+n,save.dependency_context_sha256===c.dependency_context_sha256&&same(save.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object]))));
   const receipt=p.accepted_record.stage_receipts[j],pin=H(pythonJSON(save)),declared=st.serialized_record_pins.find(x=>x.name===n),rb=root.stage_record_bindings.find(x=>x.name===n);
   ck("exact canonical original receipt "+n,pinEq(pin,declared)&&receipt.name===n&&receipt.status==="PASS"&&receipt.sha256===pin.sha256&&rb.receipt_sha256===pin.sha256&&rb.status==="PASS");
   knownBytes+=pin.bytes;
  }
  const apin=H(pythonJSON(p.accepted_record)),arp=st.serialized_accepted_record_pins.find(x=>x.module===name);
  ck("canonical original accepted record "+short,pinEq(apin,arp));
  knownBytes+=apin.bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
  available[name]={source:pair(p.source),object:p.object};before[name]=p.object;
 }
 ck("nine complete imported endpoint types",Object.values(types).reduce((n,x)=>n+x.endpoints.length,0)===9);
 ck("31 exact selected members",wanted.size===31&&c.selected_member_count===31);
 ck("original stage binding inventory",same(st.bindings,root.stage_record_bindings)&&st.serialized_record_pins.length===12&&st.serialized_accepted_record_pins.length===4);
 ck("frozen byte caps",c.limits.max_zip_bytes===o.zip_bytes&&c.limits.max_tar_gzip_bytes===o.tar_bytes&&c.limits.max_zip_uncompressed_bytes===o.tar_bytes&&c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes)));
 ck("exact aggregate cap",knownBytes+3*1048576===c.limits.max_selected_total_bytes&&c.limits.max_selected_total_bytes===10212592);
 ck("bounded inherited metadata/tar caps",c.limits.max_metadata_bytes===1048576&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_tar_members===4096&&c.limits.max_zip_members===32);
 const snippets=[
 ["exact parent and absent output",'[row["sha"] for row in commit["parents"]] == [config["activation_base"]]','tree_lookup(commit["tree"]["sha"], config["output_prefix"], {}) is None'],
 ["six binding fields",'("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")','"Only six binding fields may change"'],
 ["two current non-author controls",'report["reviewer"] != "Native117 /root/native117_retry"','len(reviewers) == 2'],
 ["actual source/program pins",'git_show(source, PREFIX + "/" + name) == raw','pins(raw) == expected["pin"]'],
 ["one request cap",'STATE["original_download_requests"] <= 1','"UNKNOWN_NO_RETRY"'],
 ["closed parser latches",'case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"','case["archive_latch"]["requests"] == 0'],
 ["regular bounded original extraction",'item.isfile() and not item.issparse() and not item.linkname','set(members) == set(wanted)'],
 ["no automatic retry failure retention",'"FAILED_NO_AUTOMATIC_RETRY"','"retained_zip"'],
 ["immutable descriptor v2",'"p196-verified-original-modules-receiving-v2"','"canonical_keys": {module: None for module in verified}'],
 ["exact additive publication",'len(files) == case["selected_member_count"] + 6','"received_original_requests": 1'],
 ];
 for(const [name,...ss] of snippets)ck("retained executable guard "+name,ss.every(x=>receiver.includes(x)));
 ck("archive latch persisted before transfer",b.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<b.receive.indexOf('with api("actions/artifacts/')&&b.receive.slice(0,b.receive.indexOf('with api("actions/artifacts/')).includes("record_state()"));
 ck("single archive request call site",(receiver.match(/original_redirect=True/g)||[]).length===1&&!receiver.includes("/logs"));
 ck("only immutable Git mutations",same(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&!receiver.includes('"git/refs')&&plan.forbidden_ref_mutation===true);
 ck("no compiler/replay process path",!/\b(lake|lean4checker)\b.*subprocess|subprocess\.(run|Popen|call|check_call)\(\[["'](?:lean|lake)/.test(receiver)&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 ck("workflow current prefix only",workflow.includes(prefix+"/receive_originals.py receive")&&!workflow.includes("serotine95-receive-task42-original")&&workflow.includes("persist-credentials: false")&&workflow.includes("if: always()"));
 ck("validator all4 source maps/same-object checks",validator.includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&validator.includes('stage["object_hashes_before"] == (before if kind == "compile" else after)')&&validator.includes('stage["object_hashes_after"] == after'));
 ck("validator full historical context",validator.includes('set(context["dependencies"]) == set(case["expected_old_objects"])')&&validator.includes('pair(context["dependencies"][module]["object"]) == expected'));
 ck("validator accepted record and receipt equality",validator.includes('record == provider["accepted_record"] == accepted[module]')&&validator.includes('receipt["sha256"] == sha(raw)')&&validator.includes('stage == saved[0]'));
 ck("validator bounded standard axioms",validator.includes('ALLOWED = {"propext", "Classical.choice", "Quot.sound"}')&&validator.includes('set(values) <= ALLOWED'));
 ck("current source no author self-approval",contract.two_distinct_non_author_reviewers_required===true&&bound.two_distinct_non_author_controls_required===true&&contract.author==="Native117 /root/native117_retry");
 ck("author617 separate",J("sealed:author_checks/CHECKS.json").checks_passed===617&&J("sealed:author_checks/CHECKS.json").checks_failed===0);
 const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
 return {schema:"p196-four-clock-repair-receiver-independent-current-checks-v1",status:failed?"FAIL":"PASS",checks_passed:passed,checks_failed:failed,checks,source_commit:core,complete_ordinary_inputs:input.references.length,ordinary_input_bytes:input.references.reduce((n,r)=>n+r.hash.bytes,0),current_receiver_invocations:0,validator_invocations:0,original_parser_invocations:0,native_processes:0,archive_requests:0,original_requests:0,opaque_body_reads:0,ref_mutations:0,prior_suites_replayed:0};
}

function checkReport(report,input,H){
 const C=[];const ck=(name,ok)=>C.push({name,pass:!!ok}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),J=k=>JSON.parse(R[k].content);
 const binding=J("sealed:binding/ACTUAL_SOURCE_BINDING.json"),contract=J("sealed:binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),plan=J("current:RECEIVE_PLAN.json"),cas=J("current:cases/run-52323865770/CASE.json");
 ck("exact current report schema",report.schema===contract.report_schema);
 ck("current PASS with positive fresh checks",report.status==="PASS"&&report.checks_failed===0&&report.checks_passed===503);
 ck("exact executable authority",report.source_commit===binding.source_commit&&report.reviewed_source_commit===binding.source_commit);
 ck("two separate authorship roles disclosed",report.current_source_author==="Native117 /root/native117_retry"&&report.baseline_receiver_author==="Native117 /root/native117_retry");
 ck("non-author current reviewer",report.reviewer==="Serotine425 /root/v1_minimal_review"&&report.reviewer!==contract.author);
 ck("actual source/binding/final authority",report.binding_commit==="57ae460614fc9cd8948a6b2e877fbaecc77467b8"&&report.author_packet_final==="2214605d70102e0a66f67330db615eeb576477f4");
 for(const [role,path] of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]])ck("report current "+role+" pin",report[role+"_sha256"]===H(R["current:"+path].content).sha256&&pinEq(report[role+"_pin"],binding[role+"_pin"]));
 for(const key of contract.required_report_fields)ck("mandatory runtime report field "+key,Object.hasOwn(report,key));
 ck("correct receiver counts",report.group_count===1&&report.selected_module_count===4&&report.full_endpoint_count===9&&report.selected_member_count===31&&report.original_stage_receipts===12);
 ck("historical126 prospective130 retained",report.historical_context_provider_count===126&&report.prospective_selected_provider_count===130&&report.retention_performed===false);
 ck("exact four full API inventories",same(report.full_type_inventory,cas.providers.map(p=>p.full_type)));
 ck("complete module/source/audit/object bindings",same(report.accepted_module_bindings,cas.providers.map(p=>({module:p.module,source_authority:p.source_authority,audit_authority:p.audit_authority,object:p.object,endpoints:p.endpoints,original_target_index:p.original_target_index,imports:p.imports,direct_dependency_pins:p.direct_dependency_pins}))));
 ck("current archive remains unrequested",report.archive_latch.state==="UNREQUESTED0"&&report.archive_latch.requests===0&&report.archive_latch.maximum_requests===1);
 ck("closed original wrapper generic counts",same(report.original_entry_accounting,{original_acquisitions:1,wrapper_entries:1,generic_validator_entries:1,status:"CLOSED"}));
 ck("no current execution or intake",["receiver_invocations","validator_invocations","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"].every(k=>report[k]===0));
 ck("prior suites reused without new credit",report.prior_suite_replays===0&&report.prior_baseline_control.new_check_credit===0&&report.author_checks_attributed.checks_passed===617);
 ck("current prior contribution disclosed",report.reviewer_qualification.historical_task33_framework_authorship===true&&report.reviewer_qualification.first_target_clock_review_and_runtime_controls===true&&report.reviewer_qualification.current_receiver_authorship===false);
 ck("all substantive findings",report.findings.length===18&&report.findings.every(f=>f.id&&f.finding&&f.evidence&&f.significance));
 ck("complete inputs bound",report.complete_ordinary_reference_count===input.references.length&&report.complete_ordinary_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("no candidate correction or theorem claim",report.source_changed_during_review===false&&report.blockers.length===0&&report.new_lean_acceptance_claim===false&&report.original196_status==="UNDECIDED");
 ck("Root owns actual activation",report.ready_for_root_activation_binding===true&&report.activation_performed===false);
 return {schema:"p196-four-clock-repair-receiver-current-report-contract-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}
module.exports={run,extract,pythonJSON,sorted,checkReport};

