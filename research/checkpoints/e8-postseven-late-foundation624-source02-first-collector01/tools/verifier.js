function verifyPostLateSource02Collector(X,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),short=x=>{const s=JSON.stringify(x);return s&&s.length>600?{sha256:H.sha256(s),bytes:H.utf8(s).length}:x;};
 const eq=(id,a,b)=>checks.push({id,pass:canon(a)===canon(b),actual:short(a),expected:short(b)}),ok=(id,b,e=null)=>checks.push({id,pass:!!b,evidence:e});
 const C=X.config.json,A=X.API.json,I=X.inverse.json,K=X.contract.json,T=X.producer_terminal.json,B=X.baseline_terminal.json,D=X.source_dependencies.json,R=X.required102.json,S=X.source_API.json,src=X.publisher.text,wf=X.workflow.text;
 for(const [r,a]of Object.entries(X))if(a?.pin&&typeof a.text==="string")eq("complete ordinary identity "+r,G.textPin(a.text),a.pin);
 eq("fixed parent",C.parent,"56dfd482dec20793023f53be5616e91c595fec6a");eq("fixed root",C.parent_tree,"1c0a784894b72a51c2ce7b62cd8c7def5497a12e");
 const E=X.executed_bindings.json;
 eq("fresh baseline commit",E.complete_baseline_commit.sha,C.baseline.head);eq("fresh baseline tree",E.complete_baseline_commit.tree.sha,C.baseline.tree);
 eq("actual successful baseline run",[B.run.id,B.run.head_sha,B.run.status,B.run.conclusion,B.run.run_attempt],[C.baseline.run,C.baseline.head,"completed","success",1]);
 eq("exact baseline job",B.jobs.jobs.map(j=>[j.id,j.status,j.conclusion]),[[C.baseline.job,"completed","success"]]);
 eq("baseline approval exact publisher",X.baseline_approval.json.publisher,X.baseline_publisher.pin);eq("baseline approval exact workflow",X.baseline_approval.json.workflow_pin,X.baseline_workflow.pin);
 eq("successful baseline source admission collector",X.baseline_actual_admission.json.collector.head,C.baseline.head);eq("successful baseline source admission run",X.baseline_actual_admission.json.collector.run,C.baseline.run);
 for(const a of [X.baseline_publisher,X.baseline_workflow])ok("fresh executed leaf "+a.pin.git_blob,Object.values(E.complete_runtime_bindings.leaves).some(l=>l.sha===a.pin.git_blob&&l.size===a.pin.bytes&&l.type==="blob"));
 eq("fresh parent root",E.complete_fixed_parent_commit.tree.sha,C.parent_tree);eq("fresh parent commit",E.complete_fixed_parent_commit.sha,C.parent);
 eq("fresh producer commit",E.complete_producer_commit.sha,C.producer.head);eq("fresh producer tree",E.complete_producer_commit.tree.sha,C.producer.tree);
 eq("terminal exact producer",[T.candidate,T.tree,T.run,T.job,T.attempt,T.status],[C.producer.head,C.producer.tree,C.producer.run,C.producer.job,1,"SUCCESS"]);
 eq("producer terminal single succeeded job",T.jobs.jobs.map(j=>[j.id,j.conclusion,j.status]),[[C.producer.job,"success","completed"]]);
 eq("receipt first tuple",C.artifacts.map(a=>a.id),[18017503967,18017054548]);eq("contract receipt first",K.download_order,C.artifacts.map(a=>a.id));eq("API receipt first",A.explicit_acquisition_order,K.download_order);
 for(const a of C.artifacts){const t=T.own_artifacts.artifacts.find(x=>x.id===a.id);eq("original metadata tuple "+a.id,[t.id,t.name,t.size_in_bytes,t.digest,t.expired],[a.id,a.name,a.bytes,"sha256:"+a.sha256,false]);eq("original exact producer "+a.id,[t.workflow_run.id,t.workflow_run.head_sha,t.workflow_run.head_branch],[C.producer.run,C.producer.head,C.producer.branch]);ok("literal EXPECTED "+a.id,src.includes(a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),"));eq("contract untouched original "+a.id,K.originals.find(x=>x.id===a.id).state,"UNREQUESTED_ROOT_EXCLUSIVE");}
 const occurrences=(s,t)=>{const out=[];for(let i=0;(i=s.indexOf(t,i))>=0;i+=t.length)out.push(i);return out;};
 function inverse(label,oldText,newText,groups){let t=oldText;for(const [i,g]of groups.entries()){eq(label+" stage before "+i,G.textPin(t),g.before);eq(label+" exact old offsets "+i,occurrences(t,g.old_text),g.old_offsets_utf16);eq(label+" exact old count "+i,occurrences(t,g.old_text).length,g.count);t=t.split(g.old_text).join(g.new_text);eq(label+" stage after "+i,G.textPin(t),g.after);eq(label+" exact new offsets "+i,occurrences(t,g.new_text),g.new_offsets_utf16);}eq(label+" full forward",t,newText);for(const[i,g]of [...groups].reverse().entries()){eq(label+" reverse before "+i,G.textPin(t),g.after);t=t.split(g.new_text).join(g.old_text);eq(label+" reverse after "+i,G.textPin(t),g.before);}eq(label+" full reverse",t,oldText);}
 inverse("publisher",X.baseline_publisher.text,src,I.publisher_groups);inverse("workflow",X.baseline_workflow.text,wf,I.workflow_groups);
 eq("source literal groups",I.publisher_groups.length,9);eq("source literal regions",I.publisher_groups.reduce((s,g)=>s+g.count,0),12);eq("workflow literal groups",I.workflow_groups.length,5);eq("workflow literal regions",I.workflow_groups.reduce((s,g)=>s+g.count,0),14);
 for(const [which,text]of [["baseline",X.baseline_publisher.text],["current",src]]){const Z=A["complete_"+which+"_spans"];for(const f of [...Z.top_level,Z.redirect_class,Z.redirect_method,...Z.nested,Z.archive_loop_header]){ok(which+" ordered offsets "+f.name,0<=f.start_utf16&&f.start_utf16<=f.header_start_utf16&&f.header_start_utf16<f.header_end_utf16&&f.header_end_utf16<=f.end_utf16&&f.end_utf16<=text.length);eq(which+" complete definition "+f.name,text.slice(f.start_utf16,f.end_utf16),f.definition);eq(which+" full header "+f.name,text.slice(f.header_start_utf16,f.header_end_utf16),f.header);eq(which+" header pin "+f.name,G.textPin(f.header),f.header_pin);eq(which+" body pin "+f.name,G.textPin(f.definition),f.definition_pin);}const a=Z.archive_body;eq(which+" archive complete slice",text.slice(a.start_utf16,a.end_utf16),a.definition);eq(which+" archive pin",G.textPin(a.definition),a.definition_pin);}
 eq("all top-level signatures unchanged",A.complete_current_spans.top_level.map(f=>[f.name,f.header]),A.complete_baseline_spans.top_level.map(f=>[f.name,f.header]));
 eq("eight generic spans",A.complete_generic_declarations.length,8);for(const f of A.complete_generic_declarations)eq("byte-exact generic "+f.name,f.after.definition,f.before.definition);
 for(const f of A.complete_nested_publishers)eq("byte-exact nested "+f.name,f.after.definition,f.before.definition);
 eq("exact complete archive loop body",A.complete_current_spans.archive_body.definition,A.complete_baseline_spans.archive_body.definition);
 let main=A.complete_baseline_spans.top_level.find(f=>f.name==="main").definition;
 for(const g of I.publisher_groups.filter(g=>A.main_binding_groups.includes(g.label)))main=main.split(g.old_text).join(g.new_text);
 eq("main only fixed literal bindings",main,A.complete_current_spans.top_level.find(f=>f.name==="main").definition);
 const literalGuards=[
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
 'assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert original["status"] == "completed" and original["conclusion"] == "success"',
 'assert jobs["jobs"][0]["conclusion"] == "success"',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
 'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
 'signal.setitimer(signal.ITIMER_REAL, 1200)',
 'MAX_EXPANDED = 512 * 1024**2',
 'MAX_MEMBER = 64 * 1024**2',
 'assert 0 < len(infos) <= 10000',
 'assert path in ("/git/blobs", "/git/trees")',
 '"commit_writes": 0, "ref_writes": 0',
 'FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'
 ];
 for(const x of literalGuards)ok("unchanged executable guard "+x,src.includes(x)&&X.baseline_publisher.text.includes(x));
 eq("all resource metadata exact",A.limits,X.baseline_packet.json.resources);eq("contract resource metadata exact",K.archive_guards,A.limits);
 ok("raw archive before central directory",src.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<src.indexOf('with zipfile.ZipFile(io.BytesIO(data)) as z:'));
 ok("archive directory preserved before size assertions",src.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<src.indexOf('assert 0 < len(infos) <= 10000'));
 ok("exact explicit order header",src.includes("for aid in (18017503967, 18017054548):"));ok("no sorting algorithm substitution",!src.includes("for aid in sorted(EXPECTED)"));
 ok("original own log not requested",!src.includes('"/logs"')&&!src.includes('"/logs/"'));eq("current own log consumed",K.current_original_log.state,"CONSUMED_FOREVER");eq("historical ownlog field qualified",K.current_original_log.terminal_ownlog_field_is_historical,true);
 ok("workflow fresh checkout exact",wf.includes("/"+C.publisher_path));ok("workflow byte guard",wf.includes("assert p.stat().st_size == "+X.publisher.pin.bytes));ok("workflow digest guard",wf.includes("== '"+X.publisher.pin.sha256+"'"));ok("unchanged external timeout",wf.includes("timeout --signal=TERM --kill-after=30s 1260s python3 "));
 ok("exact workflow trigger",wf.includes("branches: ["+C.branch+"]"));ok("current publisher path filter",wf.includes("- "+C.CI+"/**"));ok("publisher new branch assertion",src.includes("BRANCH = "+JSON.stringify(C.branch)));ok("publisher new workflow assertion",src.includes("WORKFLOW = "+JSON.stringify(C.workflow)));ok("publisher output prefix",src.includes("PREFIX = "+JSON.stringify(C.output_prefix)));

 const V=X.descriptor.json,IC=X.input_contract.json,AR=X.input_admission.json,SR=X.source_review.json,SC=X.prepared_scope.json;
 eq("pair API equals closed review",X.source_API.pin,SR.complete_API);eq("pair dependencies equal closed review",X.source_dependencies.pin,SR.dependencies);
 eq("producer source genuine",X.producer_packet.json.source_pair_genuine,X.source_review.pin);
 eq("producer exact source scope",[X.producer_packet.json.source_scope.targets,X.producer_packet.json.source_scope.endpoints,X.producer_packet.json.source_scope.accepted_dependencies],[2,4,102]);
 eq("prepared ordered pair",S.ordered_modules,["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"]);
 eq("two pending targets",[S.target_count,D.pending_targets],[2,2]);eq("four endpoints",[S.public_endpoint_count,S.endpoint_counts],[4,[2,2]]);
 eq("source scope complete target order",SC.target_order,S.ordered_modules);eq("source contract order",K.source_scope.target_order,S.ordered_modules);
 eq("descriptor selected API",V.source_api,X.source_API.pin);eq("descriptor selected dependencies",V.source_dependencies,X.source_dependencies.pin);
 eq("descriptor exact same cohort edge",V.scope.same_cohort_imports,[{module:S.ordered_modules[1],imports:[S.ordered_modules[0]]}]);
 eq("no external pending suppliers",V.scope.pending_external_source_dependencies,[]);
 eq("accepted Foundation excluded from targets",V.scope.accepted_foundation_is_not_target,true);
 const sourceBodies=[X.source_postseven,X.source_late];
 for(let i=0;i<2;i++){const T=S.targets[i],F=D.future_targets[i],Q=V.targets[i],B=sourceBodies[i];
  eq("exact unchanged source "+i,B.pin,T.source);eq("review exact unchanged source "+i,T.source,SR.sources[i].source);eq("dependencies unchanged source "+i,F.source,T.source);
  eq("descriptor source identity "+i,[Q.git_blob,Q.sha256,Q.bytes],[B.pin.git_blob,B.pin.sha256,B.pin.bytes]);eq("imports preserved "+i,T.imports,SR.sources[i].imports);
  eq("same cohort pending ancestors "+i,F.pending_ancestors,i===0?[]:[S.ordered_modules[0]]);
  eq("source endpoint count "+i,T.public_types.length,2);eq("descriptor endpoint order "+i,Q.print_order,T.public_types.map(t=>t.name));
  eq("all required target dependencies "+i,[...Q.required_project_dependency_names].sort(),Object.keys(R.records).sort());
  eq("complete dependency public declarations "+i,F.complete_public_types,T.public_types);
  for(const t of T.public_types){ok("complete public header contained "+t.name,0<=t.start_utf16&&t.start_utf16<t.type_end_utf16&&t.type_end_utf16<=t.end_utf16&&t.end_utf16<=B.text.length);eq("full public type source slice "+t.name,B.text.slice(t.start_utf16,t.type_end_utf16),t.header);eq("full public proof slice "+t.name,B.text.slice(t.start_utf16,t.end_utf16),t.definition);eq("public type pin "+t.name,G.textPin(t.header),t.header_pin);eq("public declaration pin "+t.name,G.textPin(t.definition),t.definition_pin);const reviewed=SR.exact_public_types.find(r=>r.module===T.module&&r.name===t.name);eq("existing genuine public type "+t.name,{module:T.module,name:t.name,header:t.header,header_pin:t.header_pin},reviewed);}
 }
 eq("exact accepted required count",[R.record_count,Object.keys(R.records).length,D.current_accepted_logical_suppliers],[102,102,102]);
 eq("original required count",[D.original_required_count,Object.keys(D.original_required_records).length],[101,101]);
 for(const [module,record]of Object.entries(D.original_required_records))eq("complete inherited accepted record "+module,record,R.records[module]);
 const foundation=D.accepted_foundation.module;
 eq("exact appended accepted module",R.added_accepted_module,foundation);eq("full accepted Foundation record",R.records[foundation],AR.actual.added_record);
 eq("required complete module set",Object.keys(R.records).sort(),[...Object.keys(D.original_required_records),foundation].sort());
 eq("same current required authority",IC.required102,X.required102.pin);eq("source scope current required",SC.required102,X.required102.pin);
 eq("root current required authority",AR.actual.required102,X.required102.pin);eq("exact current Foundation624 map",IC.actual_map,AR.actual.map);
 eq("required records actual map",R.actual_map,IC.actual_map);eq("current receipt",IC.actual_receipt,AR.actual.receipt);eq("current plan",IC.actual_plan,AR.actual.plan);eq("current input admission",IC.actual_admission,X.input_admission.pin);
 eq("input exact624 and required102",[IC.input.pairs,IC.required_accepted_count,AR.actual.count],[624,102,624]);eq("no inferred union",IC.no_input_union,true);eq("no accepted proof repetition",IC.no_accepted_proof_repetition,true);
 eq("foundation input only",SC.accepted_foundation.role,"ACCEPTED_INPUT_ONLY_NEVER_REBUILT");ok("Foundation is not a target",!S.ordered_modules.includes(foundation));
 eq("source scope current Foundation624",SC.input.name,"Foundation624");eq("source scope endpoint count",SC.endpoint_count,4);eq("prepared scope actual source still null",SC.actual_source_freeze,null);
 eq("numeric order is deliberately false",K.order_is_numeric_sort,false);eq("API numeric order qualification",A.order_is_numeric_sort,false);
 eq("exact producer successful run",[T.full_run.id,T.full_run.head_sha,T.full_run.run_attempt,T.full_run.status,T.full_run.conclusion],[C.producer.run,C.producer.head,1,"completed","success"]);
 eq("producer genuine candidate",X.producer_peer.json.candidate,C.producer.head);eq("producer genuine selected packet",X.producer_peer.json.packet,X.producer_packet.pin);
 eq("producer activation target",X.producer_activation.json.candidate.commit,C.producer.head);
 for(const role of ["driver","workflow","proof"]){const pin=X.producer_packet.json.controls[role];ok("fresh producer control leaf "+role,Object.values(E.complete_producer_runtime_bindings.leaves).some(l=>l.sha===pin.git_blob&&l.size===pin.bytes&&l.type==="blob"));}
 const rebuilt=eval("("+X.deriver.text+")")(X.baseline_publisher.text,X.baseline_workflow.text,C,G);
 eq("pure derivation exact publisher",rebuilt.publisher,src);eq("pure derivation exact workflow",rebuilt.workflow,wf);
 eq("pure derivation exact publisher groups",rebuilt.source_groups,I.publisher_groups);eq("pure derivation exact workflow groups",rebuilt.workflow_groups,I.workflow_groups);
 for(const k of ["actual_source_commit","actual_source_tree","actual_source_plan","actual_source_bundle","actual_freeze","collector_publication","native_result"])eq("unknown until collection "+k,K[k],null);
 for(const k of ["proof_calls_allowed","intake_calls_allowed","source_helper_calls_allowed","commit_writes_allowed","ref_writes_allowed","new_accepted_endpoints"])eq("zero allowed "+k,K[k],0);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196.e8.postlate02-first-source-collector-author-checks.v1",status:failed.length?"BLOCKED":"PASS_EXACT_CONTROL_API_SCOPE_UNINVOKED",check_count:checks.length,failed_count:failed.length,checks,original_requests:0,opaque_reads:0,ref_writes:0,runtime_actions:0,compiler_calls:0,mathematical_review_repeated:false,actual_source_freeze:null,native_result:null};
}
