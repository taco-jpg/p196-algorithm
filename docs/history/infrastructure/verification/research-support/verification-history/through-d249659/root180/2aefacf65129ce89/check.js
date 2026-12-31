function run(I,H){
 const rows=[];
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>stable(a)===stable(b);
 const check=(label,condition)=>rows.push({label,pass:condition===true});
 const once=(s,a)=>s.split(a).length-1===1;
 check("Original adapter identity",same(H.pin(I.original_adapter),I.delta.original));
 check("Selected adapter identity",same(H.pin(I.selected_adapter),I.delta.selected));
 check("Exactly twelve scoped adapter edits",I.delta.edits.length===12);
 let f=I.original_adapter;
 for(let i=0;i<I.delta.edits.length;i++){const e=I.delta.edits[i];check("Forward site "+i,once(f,e.before));f=f.replace(e.before,e.after);}
 check("Whole forward adapter equality",f===I.selected_adapter);
 let r=I.selected_adapter;
 for(let i=I.delta.edits.length-1;i>=0;i--){const e=I.delta.edits[i];check("Inverse site "+i,once(r,e.after));r=r.replace(e.after,e.before);}
 check("Whole inverse adapter equality",r===I.original_adapter);
 const method=(s,name)=>{const a=s.indexOf("    def "+name+"(");if(a<0)return null;const m=s.slice(a+1).search(/\n    def /);return m<0?s.slice(a):s.slice(a,a+1+m);};
 check("Literal native execute block",method(I.original_adapter,"execute")!==null&&method(I.original_adapter,"execute")===method(I.selected_adapter,"execute"));
 check("Config adapter binding",same(I.config.adapter_pin,H.pin(I.selected_adapter)));
 check("Config helper binding",same(I.config.early_helper.pin,H.pin(I.helper)));
 check("Config finalizer binding",same(I.config.finalizer.pin,H.pin(I.selected_finalizer)));
 check("Finalizer whole exact two replacements",I.original_finalizer.replace('len(self.report["restored_accepted_objects"]) == 26','len(self.report["restored_accepted_objects"]) == 27').replace("PASS_LATE333_CORE26_ALL_FOUR_GATES","PASS_EARLY333_LOCAL27_ALL_FOUR_GATES")+"\n"===I.selected_finalizer);
 check("Singleton early target",same(I.config.selection_order,["early333"])&&I.config.automatic_target_iteration===false&&Object.keys(I.config.targets).join()==="early333");
 check("Original resource policy",same(I.config.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&I.config.runner_budget_seconds===750&&I.config.finalization_reserve_seconds===30);
 check("CI remains disabled",I.config.ci_route==="HELD_DISABLED_UNCHANGED"&&I.spec.enabled===false);
 check("Root invocation owner",I.config.invocation_owner==="/root");
 check("Historical reservation identified",I.config.current.reservation.pin.git_blob==="611c153cdf50926f0248b87e5bc776976093bd40");
 check("Current public hold is distinct",H.pin(I.current_hold).git_blob==="e01b6e741e8d35fc7e4127bebacaa3bb66a11fb8"&&I.current_hold.includes("Root will not invoke these targets while handoff is pending"));
 const S=I.selected_plan,P=I.historical_plan,J=I.join,R=I.row,T=I.intake.target;
 check("Exact27 and original26 provider counts",Object.keys(S.providers).length===27&&Object.keys(P.providers).length===26);
 for(const [m,row]of Object.entries(P.providers))check("Literal inherited provider "+m,same(S.providers[m],row));
 check("One added local late333 provider",same(Object.keys(S.providers).filter(m=>!(m in P.providers)),["P196.Direct196Overflow.BThreeThreeThreeLateExclusion"]));
 check("Whole selected provider join",same(S.providers[R.module],R)&&same(J.selected_row,R));
 check("Original pending row retained",same(P.pending_providers,[J.original_row])&&same(R.original_frozen_record,J.original_row));
 check("Original28/43 graph literal",same(S.graph,P.graph)&&same(S.topological_order,P.topological_order)&&S.node_count===28&&S.project_import_edges===43&&S.pending_provider_count===0);
 check("Original target metadata literal",same(S.targets,P.targets)&&same(S.targets,[T]));
 const file=path=>{const f=I.parent_files.find(x=>x.path===path);if(!f)throw Error("Missing original text "+path);return f;};
 const outcome=JSON.parse(file("LEAN_VERIFICATION.json").content),completion=JSON.parse(file("COMPLETION.json").content),A=R.authority.original_acceptance_record;
 check("Actual parent outcome identity",same(H.pin(file("LEAN_VERIFICATION.json").content),A.outcome)&&A.outcome.git_blob==="d08b00467270cac3839ec27c2827e242fed7d431");
 check("Actual parent completion identity",same(H.pin(file("COMPLETION.json").content),A.completion)&&same(completion.result,A.outcome));
 check("Actual parent source entry identity",same(H.pin(file("SOURCE_CONSUMED.json").content),A.source_entry)&&same(completion.source_consumption,A.source_entry));
 check("Whole parent local acceptance",A.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES"&&A.canonical_pool_admission===false&&A.current1053_registry_modified===false&&same(A.source,R.source)&&same(A.object,R.object));
 check("Exact local late333 object",R.object.git_blob==="b98954b32abf5382dc8492987c7bc254ad6e3fa5"&&R.object.bytes===30704&&R.object.sha256==="786f411a588a67b0e6319a32bd3a33f520e501ba821cd4bdb122282708ff518e");
 check("Four actual parent gates",outcome.status==="PASS_LOCAL_ALL_FOUR_GATES"&&outcome.stages.length===4&&same(outcome.stages.map(x=>x.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 check("Parent query inventory",same(outcome.stages.map(x=>x.query_outputs??0),[1,0,1,1]));
 for(let i=0;i<outcome.stages.length;i++){const s=outcome.stages[i],b=R.authority.ordered_original_stages[i];
  check("Parent stage complete "+i,s.status==="PASS"&&s.returncode===0&&s.protected_unchanged===true&&!s.timed_out&&!s.measured_wall_overrun&&!s.measured_cpu_overrun&&!s.output_limit_exceeded);
  check("Parent resource identity "+i,same(H.pin(file("resources/"+s.label+".json").content),b.original_resource));
  check("Parent original log identity "+i,same(H.pin(file(s.log.path).content),b.original_log));
  if(i!==1)check("Parent original query identity "+i,same(H.pin(file("queries/"+s.label+".json").content),b.original_query));
 }
 check("Parent completion all4",completion.accepted===true&&completion.actual_stages===4&&completion.started_stages===4&&same(completion.not_run_stages,[]));
 check("Parent final integrity",outcome.runtime_inputs_unchanged===true&&same(outcome.final_input_integrity_errors,[])&&same(outcome.local_final_integrity_errors,[])&&outcome.canonical_pool_admission===false);
 check("Target full2 predicate0",I.spec.public_theorem_declarations===2&&I.spec.literal_declarations===2&&I.spec.predicate_declarations===0);
 for(const kind of ["source","audit","imported_axiom"]){const raw=I.sources[kind],p=H.pin(raw);const key=kind==="imported_axiom"?"imported_audit":kind;
  check("Exact target "+kind,same(p,T[key])&&p.git_blob===I.spec[kind+"_git_sha1"]&&same([p.bytes,p.sha256],I.spec[kind+"_pin"]));
  check("Ordered queries "+kind,same(raw.split("\n").filter(l=>l.trimStart().startsWith("#")),I.spec[kind+"_commands"])&&same(I.spec[kind+"_queries"],T.theorem_endpoints.map(x=>["axioms",x])));
  check("Actual imports "+kind,same([...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),I.spec[kind+"_imports"]));
 }
 check("Eight pure parent tests",(I.test.match(/    def test_/g)||[]).length===8&&I.test.includes('(ROOT / "CONFIG.local.json").read_bytes()'));
 check("Pure fixtures bind all actual identities",["d08b00467270cac3839ec27c2827e242fed7d431","9f149b5ea0a4de9e2165e614d63732824f4712a8","3a2fc5c46ae69a1d02705c37155754912fb10923"].every(x=>I.test.includes(x)));
 check("Actual27 copy command completed",I.restoration_call.exit_code===0&&JSON.parse(I.restoration_call.output).copied_pairs===27&&JSON.parse(I.restoration_call.output).native_actions===0);
 const failures=rows.filter(x=>!x.pass);
 return {schema:"p196.early333.author-metadata-check.v1",status:failures.length?"FAIL_PRESERVED":"PASS_METADATA_ONLY_EXECUTION_HELD",checks:rows.length,passed:rows.length-failures.length,failed:failures.length,rows,python_executed:false,native_actions:0,restoration_receipt_body_available_remotely:false,current_entry_authority:"HELD_PENDING_EXPLICIT_COORDINATED_OWNER_ACKNOWLEDGMENT_AND_FRESH_BINDING",scope:"Complete exact controller/source/metadata comparisons; no Python runtime, Lean proof, provider object or native gate execution."};
}
return run;
