"use strict";
// Pure static checker; no network, process, Lean, replay, or provider calls.
function reviewRawFourControl(I,U){
 const checks=[],details={functions:[],types:[],original_inputs:[],ancestry:[]};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const hash=s=>U.sha256(U.utf8encode(s)), size=s=>U.utf8encode(s).length;
 function ck(id,ok,detail=null){checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});}
 function bind(id,r,pin){ck(id,!!r&&size(r.content)===pin.bytes&&hash(r.content)===pin.sha256&&(r.git_blob_sha1||r.git_blob)===pin.git_blob,{bytes:r&&size(r.content),sha256:r&&hash(r.content),git_blob:r&&(r.git_blob_sha1||r.git_blob)});}
 function spanMap(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^(def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/.exec(lines[i]);if(!m)continue;let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^[ \t]/.test(lines[j])))j++;out[m[1]+" "+m[2]]=lines.slice(i,j).join("\n");}return out;}
 function reconstruct(label,before,after,rs){let x=before;for(const r of rs){const n=x.split(r.before).length-1;ck(label+"."+r.id,n===r.count,{occurrences:n,expected:r.count});x=x.split(r.before).join(r.after);}ck(label+".whole_forward",x===after);let y=after;for(const r of [...rs].reverse())y=y.split(r.after).join(r.before);ck(label+".whole_inverse",y===before);}
 const C=I.controller.content,W=I.workflow.content,B=I.baseline_controller.content,BW=I.baseline_workflow.content,D=I.delta,S=I.scope;
 bind("controller.exact",I.controller,{bytes:61410,sha256:"d3490b77b12630cd655221520fbaa8e5a09a7b04765eed1a56035be2cbe0a71b",git_blob:"84f7719fd0bc4295bd471ac353fe9449f96f096f"});
 bind("workflow.exact",I.workflow,{bytes:3267,sha256:"bed19d03f39af0a5492c99be845355ed03a1dfa3109d24efdf700e48b90a3714",git_blob:"02fa148729de0d581e6f97fd6dfe08dcc060b040"});
 ck("baseline.controller_and_workflow_pins",hash(B)===D.baseline.controller_sha256&&hash(BW)===D.baseline.workflow_sha256&&(I.baseline_controller.git_blob||I.baseline_controller.git_blob_sha1)===D.baseline.controller_git_blob&&(I.baseline_workflow.git_blob||I.baseline_workflow.git_blob_sha1)===D.baseline.workflow_git_blob);
 ck("delta.exact_counts",D.controller.replacements.length===18&&D.workflow.replacements.length===5);
 reconstruct("controller",B,C,D.controller.replacements);reconstruct("workflow",BW,W,D.workflow.replacements);
 const before=spanMap(B),after=spanMap(C);
 ck("functions.names",eq(Object.keys(before),Object.keys(after))&&Object.keys(after).length===25);
 const changed=[];
 for(const name of Object.keys(after)){
  const a=before[name],b=after[name],match=D.controller.function_bindings.find(f=>f.name===name);
  const obs={name,baseline:{bytes:size(a),sha256:hash(a)},prepared:{bytes:size(b),sha256:hash(b)},byte_equal:a===b};
  details.functions.push(obs);if(a!==b)changed.push(name);
  ck("span."+name,!!match&&eq(match,obs));
 }
 ck("functions.only_four_changed",eq(changed,["def load_scope","def preflight","class NativeGate","def collect"]),{changed});
 let ng=before["class NativeGate"];
 for(const r of D.controller.replacements.filter(r=>["cohort_receipt_cardinality","cohort_endpoint_type_counts","cohort_native_stage_counts","cohort_log_marker"].includes(r.id)))ng=ng.split(r.before).join(r.after);
 ck("native_gate.full_reconstruction",ng===after["class NativeGate"]);
 function method(s,name){const ms=[...s.matchAll(/^    def ([a-z_]+)\(/gm)],i=ms.findIndex(m=>m[1]===name);if(i<0)throw Error(name);return s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length);}
 for(const name of ["__init__","sources","objects","require_integrity","direct_dependencies","stage"]){
  const a=method(before["class NativeGate"],name).replaceAll("R95_DEEPER_CONTROLS4","R95_FIFTH_TUPLE_COVER4"),b=method(after["class NativeGate"],name);
  ck("native_method."+name,a===b);
 }
 ck("strict.flags",C.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 ck("native.limits",C.includes("CAP=8*1024**3\nBUDGET=1200")&&W.includes("ulimit -v 8388608")&&W.includes("ulimit -t 1200")&&W.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ck("native.aggregate_budget",C.includes("remaining=BUDGET-(time.monotonic()-self.started)")&&C.includes("process.wait(timeout=remaining)")&&C.includes('assert remaining>0, "aggregate native wall budget exhausted"'));
 ck("native.same_object",C.includes('command=[self.checker,"-v",module]')&&C.includes('assert after_object==before_object, "same-object replay/audit changed an object"')&&C.includes('assert after_object[other]==before_object[other], "object changed outside its single compile stage"'));
 ck("native.exact_axioms",C.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}')&&C.includes("assert audit_axioms==compile_axioms")&&C.includes('assert set(compile_axioms)==set(target["endpoints"])')&&C.includes('assert set(audit_axioms)==set(target["endpoints"])'));
 ck("native.failure_records",C.includes('record("stages/"+name+".started.json"')&&C.includes('record("stages/"+name+".json",receipt)')&&C.includes('assert passed, name+" failed; actual evidence retained"')&&C.includes('record("native-attempt-result.json"'));
 ck("native.partial_acceptance_only_after_three_stages",C.indexOf('record("accepted-modules/"+module+".json",accepted)')>C.indexOf('assert audit_axioms==compile_axioms')&&C.includes('"stage_receipts":self.receipts[-3:]')&&C.includes('"completed_modules":list(gate.accepted),"produced_objects":gate.produced'));
 ck("native.receipt_real_origins",C.includes('"original_source_packet_commit":target["source_commit"]')&&C.includes('"original_source_packet_commits":self.scope["source_commits"]')&&C.includes('"trace":None,"canonical_replay_key":None'));
 ck("collect.all_audits",C.includes("for index in range(1,5):")&&C.includes('"original-target-inputs"')&&C.includes('"actual-target-files"'));
 ck("collect.compact_log_complete_artifacts",!C.includes("R95_B64")&&!/base64\.b64encode/.test(C)&&C.includes('with tarfile.open(bundle,"w:gz")')&&W.includes("evidence.tar.gz")&&W.includes("include-hidden-files: true")&&(W.match(/if: always\(\)/g)||[]).length===4);
 ck("workflow.read_only",W.includes("permissions:\n  contents: read\n  actions: read")&&!W.includes("contents: write")&&W.includes("fetch-depth: 0")&&W.includes("cancel-in-progress: false"));
 ck("workflow.real_scope_only",W.includes("branches: [research/serotine95-mixed-prefix-20261224]")&&!W.includes("workflow_dispatch"));
 ck("preflight.event_attempt_and_no_override",C.includes('assert os.environ.get("GITHUB_EVENT_NAME")=="push"')&&C.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&C.includes('assert "LEAN4CHECKER" not in os.environ'));
 ck("preflight.two_activation_paths_and_protected_trees",C.includes('assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}')&&C.includes('assert git("diff","--exit-code",base,"--","lean","tools")==b""')&&C.includes('assert git("merge-base","--is-ancestor",base,"HEAD")==b""'));
 ck("preflight.origin_fetch_and_exact_bytes",C.includes('commits.add(target["source_commit"])')&&C.includes('commits.add(target["original_source_review"]["commit"])')&&C.includes('assert git("show",origin)==path.read_bytes()')&&C.includes('assert original_review==review_path.read_bytes()'));
 ck("preflight.root_review_bound",C.includes('assert git("rev-parse",root_origin).decode().strip()==root_review["git_blob"]')&&C.includes('assert git("show",root_origin)==root_path.read_bytes()'));
 ck("scope.unfrozen",S.status==="UNFROZEN"&&S.activation_base===null&&S.root_control_review===null&&I.readiness.status==="UNFROZEN"&&I.readiness.activation_base===null&&I.readiness.root_control_review===null&&I.readiness.native_run===null&&I.readiness.native_objects===null);
 ck("scope.counts",S.new_module_count===4&&S.new_endpoint_count===10&&S.native_stage_count===12&&S.old_module_count===4&&S.targets.length===4&&eq(S.targets.map(t=>t.endpoints.length),[1,2,1,6]));
 ck("scope.zero_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false&&eq(S.pending119_dependencies,[]));
 ck("scope.original_inputs_no_pending",eq(S.selected_old_modules,I.graph.old.map(x=>x.module))&&eq(S.direct_new_imports,["P196.Foundations.LychrelDigitSums"])&&I.graph.old.every(x=>x.status==="ORIGINAL_ACCEPTED"));
 ck("scope.fixed_arrays",C.includes("EXPECTED_MODULES="+JSON.stringify(S.targets.map(x=>x.module)))&&C.includes("EXPECTED_ENDPOINTS="+JSON.stringify(S.targets.flatMap(x=>x.endpoints)))&&C.includes("EXPECTED_SOURCE_COMMITS="+JSON.stringify(S.source_commits))&&C.includes("EXPECTED_IMPORTS="+JSON.stringify(Object.fromEntries(S.targets.map(x=>[x.module,x.imports])))));
 ck("manifest.fixed_counts",I.manifest.new_modules===4&&I.manifest.new_endpoints===10&&I.manifest.source_changes===0&&I.manifest.audit_changes===0);
 const originals=I.original_bindings.inputs;
 ck("old_inputs.fourteen_original_records",originals.length===14);
 for(const r of originals){
  const local=r.prepared_path.slice(I.location.prefix.length+1),actual=I.packet_tree.tree.find(x=>x.path===local),b=I.baseline_copies.find(x=>x.path===r.original_path);
  const ok=actual?.sha===r.git_blob&&actual.size===r.bytes&&b?.git_blob===r.git_blob&&b.bytes===r.bytes&&r.original_commit===D.baseline.commit;
  ck("old_input."+local,ok);details.original_inputs.push({...r,actual_tree_blob:actual?.sha,baseline_verified_blob:b?.git_blob,pass:ok});
 }
 for(const [filename,rec]of [["baseline-controller.py.txt",I.baseline_controller],["baseline-workflow.yml.txt",I.baseline_workflow]]){
  const actual=I.packet_tree.tree.find(x=>x.path===filename);ck("baseline_copy."+filename,actual?.sha===(rec.git_blob||rec.git_blob_sha1)&&actual?.size===size(rec.content));
 }
 const br=JSON.parse(I.baseline_review.content);
 ck("baseline.root_review_pass",br.status==="PASS"&&br.prepared_commit===D.baseline.commit&&br.blockers.length===0&&br.controller.sha256===hash(B)&&br.workflow.sha256===hash(BW));
 bind("baseline.root_review_exact",I.baseline_review,{bytes:12936,sha256:D.baseline.root_control_review_sha256,git_blob:D.baseline.root_control_review_git_blob});
 const parents=I.commit.parents.map(x=>x.sha);
 ck("ancestry.exact_prepared_parents",eq(parents,[I.readiness.prepared_parentage.primary,...I.readiness.prepared_parentage.additional]));
 const q9=I.q9_review_commit;
 ck("ancestry.q9_source_through_authentic_review",q9.sha===S.targets[3].original_source_review.commit&&q9.parents.some(x=>x.sha===S.targets[3].source_commit)&&parents.includes(q9.sha));
 ck("ancestry.other_sources_and_reviews",S.targets.slice(0,3).every(t=>parents.includes(t.source_commit)&&parents.includes(t.original_source_review.commit))&&parents.includes(D.baseline.root_control_review_commit));
 const sourceRows=I.sources_tree.tree,reviewRows=I.reviews_tree.tree;
 function declarations(s){return [...s.matchAll(/^theorem ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>({name:m[1],index:m.index,typeStart:m.index+m[0].length}));}
 function examples(s){return [...s.matchAll(/^example\b/gm)].map(m=>({index:m.index,typeStart:m.index+m[0].length}));}
 function argNames(type){let pos=0,out=[];while(/\s/.test(type[pos]||""))pos++;while(type[pos]==="("){const start=++pos;let d=1;while(d&&pos<type.length){if(type[pos]==="(")d++;if(type[pos]===")")d--;pos++;}if(d)throw Error("unbalanced binder");const b=type.slice(start,pos-1);const colon=b.indexOf(":");if(colon<0)throw Error("no binder colon");out.push(...b.slice(0,colon).trim().split(/\s+/));while(/\s/.test(type[pos]||""))pos++;}return out;}
 S.targets.forEach((t,i)=>{
  const R=I.targets[i],m=I.manifest.targets[i],review=JSON.parse(R.review.content),tag=t.module.split(".").at(-1);
  for(const role of ["source","audit"]){
   bind(tag+"."+role,R[role],{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]});
   const row=sourceRows.find(x=>x.path===t[role+"_path"].split("/").at(-1));ck(tag+"."+role+".actual_tree",row?.sha===t[role+"_git_blob"]&&row?.size===t[role+"_bytes"]);
   ck(tag+"."+role+".manifest",m[role].bytes===t[role+"_bytes"]&&m[role].sha256===t[role+"_sha256"]&&m[role].git_blob===t[role+"_git_blob"]&&m[role].origin_path===t[role+"_origin_path"]);
   ck(tag+"."+role+".review_binding",review[role].bytes===t[role+"_bytes"]&&review[role].sha256===t[role+"_sha256"]&&review[role].git_blob_sha1===t[role+"_git_blob"]&&review[role].path===t[role+"_origin_path"]&&(i===2?!Object.hasOwn(review[role],"commit"):review[role].commit===t.source_commit));
  }
  bind(tag+".authentic_review",R.review,{...t.original_source_review});
  const rr=reviewRows.find(x=>x.path===t.original_source_review.local_file.split("/").at(-1));
  ck(tag+".review.actual_tree",rr?.sha===t.original_source_review.git_blob&&rr?.size===t.original_source_review.bytes);
  ck(tag+".review.runtime_schema",review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_commit&&review.module===t.module&&eq(review.blockers,[])&&review.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(i===3?review.public_endpoints:review.endpoints,t.endpoints)&&(i!==3||!Object.hasOwn(review,"endpoints")));
  ck(tag+".manifest_origin",m.module===t.module&&m.source_commit===t.source_commit&&eq(m.original_source_review,t.original_source_review));
  const source=R.source.content,audit=R.audit.content;
  ck(tag+".imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&eq(t.imports,["P196.Foundations.LychrelDigitSums"])&&eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
  ck(tag+".namespace",source.includes("namespace "+t.module+"\n"));
  const ds=declarations(source),es=examples(audit);ck(tag+".public_endpoint_and_example_count",eq(ds.map(d=>t.module+"."+d.name),t.endpoints)&&es.length===t.endpoints.length);
  ck(tag+".fully_qualified_queries",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
  ck(tag+".no_unverified_declarations",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms.*$/gm,"")));
  ds.forEach((d,j)=>{
   const se=source.indexOf(":=",d.typeStart),ae=audit.indexOf(":=",es[j].typeStart),st=source.slice(d.typeStart,se),at=audit.slice(es[j].typeStart,ae),mt=m.full_expanded_types[j];
   ck(tag+".type."+d.name,st===at&&st===mt.type&&size(st)===mt.bytes&&hash(st)===mt.sha256&&mt.endpoint===t.endpoints[j]);
   const end=es[j+1]?.index??audit.length,tail=audit.slice(ae+2,end).split(/^\s*#(?:print|check)\b/m)[0].trim().replace(/^by\s+exact\s+/,"");
   const tokens=tail.split(/\s+/),names=argNames(st),args=tokens.slice(1);
   ck(tag+".audit_arguments."+d.name,tokens[0]===t.endpoints[j]&&eq(args,names),{binder_count:names.length,applied_count:args.length});
   details.types.push({module:t.module,endpoint:t.endpoints[j],type:st,bytes:size(st),sha256:hash(st),source_audit_byte_equal:st===at,arguments:names,application_arguments:args,full_positional_application:tokens[0]===t.endpoints[j]&&eq(args,names)});
  });
 });
 ck("adapter.q6_only_and_absent_alias",after["def preflight"].includes('if target["module"]=="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic":\n                assert "commit" not in reviewed[role]\n                assert reviewed["reviewed_commit"]==target["source_commit"]'));
 ck("adapter.q9_only_and_absent_alias",after["def preflight"].includes('if target["module"]=="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic":\n            assert "endpoints" not in reviewed\n            assert reviewed["public_endpoints"]==target["endpoints"]'));
 ck("adapter.unchanged_all_role_path_blob_hash_status_contracts",C.includes('assert reviewed[role]["git_blob_sha1"]==target[role+"_git_blob"]')&&C.includes('assert reviewed[role]["path"]==target[role+"_origin_path"]')&&C.includes('assert reviewed["status"]=="SOURCE_API_PASS_NATIVE_PENDING"'));
 return {schema:"p196-raw4-independent-executed-static-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,details,native_calls:0,provider_calls:0,artifact_payload_downloads:0,original_byte_validator_calls:0,ref_mutations:0};
}
