function reviewC55C70Closure(p, descriptor, conservation, builderText, ready, consumer, priorProposal, c55, c70, canonical, runner, peer, u) {
  const checks=[], detail={};
  const check=(name,test,evidence)=>{checks.push({name,passed:!!test,evidence});if(!test)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=(text,pin)=>typeof text==="string"&&u.bytes(text)===pin.bytes&&u.sha256(text)===pin.sha256&&u.git(text)===(pin.blob||pin.git_blob);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const build=Function(builderText+"; return buildC55C70OriginalClosure;")();
  const out=build(ready,consumer,priorProposal,c55,c70);
  check("exact_constructor_descriptor",eq(out.after,descriptor.original_descriptor_collections));
  check("exact_constructor_operations",eq(out.operations,conservation.complete_forward_operations),out.operations.length);
  const apply=(value,ops,inverse)=>{
    const x=clone(value), ordered=inverse?[...ops].reverse():ops;
    for(const op of ordered){
      if(op.op==="append"){
        if(inverse){if(x[op.field].length!==op.index+1||!eq(x[op.field][op.index],op.value))throw Error("inverse append");x[op.field].pop();}
        else{if(x[op.field].length!==op.index)throw Error("forward append");x[op.field].push(clone(op.value));}
      }else if(op.op==="replace"){
        const from=inverse?op.after:op.before,to=inverse?op.before:op.after;
        if(!eq(x[op.field],from))throw Error("replace context");x[op.field]=clone(to);
      }else throw Error("unexpected operation");
    }return x;
  };
  check("fourteen_operations_forward",out.operations.length===14&&eq(apply(out.before,out.operations,false),out.after));
  check("fourteen_operations_inverse",eq(apply(out.after,out.operations,true),out.before));
  for(const field of ["modules","archives","raw_intakes","reports"]){
    check("literal_current_prefix_"+field,eq(out.after[field].slice(0,out.before[field].length),out.before[field]),out.before[field].length);
    const id=field==="modules"?"module":"id";
    check("unique_"+field,new Set(out.after[field].map(r=>r[id])).size===out.after[field].length);
  }
  check("counts_203_25_14_1",eq(["modules","archives","raw_intakes","reports"].map(k=>out.after[k].length),[203,25,14,1]));
  const kinds=out.after.modules.reduce((a,r)=>(a[r.acceptance_kind]=(a[r.acceptance_kind]||0)+1,a),{});
  check("unchanged_legacy166_raw36_canonical1",kinds.LEGACY_ORIGINAL_ACCEPTED===166&&kinds.RAW_OFFICIAL_CHECKER_RECEIPTS===36&&kinds.ORIGINAL_CANONICAL_REPORT===1&&Object.keys(kinds).length===3,kinds);
  check("literal_retained_roots",eq(out.after.retained_original_restore_roots,out.before.retained_original_restore_roots));
  const bodies=p.complete_graph_source_bodies;
  check("eight_literal_source_identities",bodies.length===8&&bodies.every(r=>identity(r.complete_text,r.pin)));
  const parse=t=>Array.from(t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
  check("eight_exact_import_headers",bodies.every(r=>eq(parse(r.complete_text),r.direct_imports)));
  check("eight_eleven_graph_plus_Std",out.consumer_graph.nodes.length===8&&out.consumer_graph.project_edges.length===11&&out.consumer_graph.external_edges.length===1&&out.consumer_graph.external_edges[0].imports==="Std");
  const oldNames=new Set(out.before.modules.map(r=>r.module));
  const missing=bodies.filter(r=>r.status==="HISTORICAL_ORIGINAL_IMPORT"&&!oldNames.has(r.module)).map(r=>r.module);
  check("exact_five_missing_historical_rows",missing.length===5&&eq(missing,out.additions.modules.map(r=>r.module)),missing);
  check("two_fresh_modules_excluded",consumer.modules.length===2&&consumer.modules.every(r=>!out.after.modules.some(x=>x.module===r.module)));
  const foundation=out.before.modules.find(r=>r.module==="P196.Foundations.LychrelDigitSums");
  check("foundation_single_literal_legacy",foundation.acceptance_kind==="LEGACY_ORIGINAL_ACCEPTED"&&eq(out.after.modules.filter(r=>r.module===foundation.module),[foundation]));
  check("source_peer_exact_consumer",peer.all_checks_pass===true&&peer.check_count===36&&eq(peer.subject,p.subject));
  const cohorts=[["c55",c55,p.c55_complete_cohort,5,61],["c70",c70,p.c70_complete_cohort,7,82]];
  const recordFacts=[];
  for(const [name,original,cohort,moduleCount,recordCount] of cohorts){
    check(name+"_whole_original_rows",eq(cohort.whole_original_rows,original.rows)&&original.rows.length===moduleCount);
    check(name+"_whole_archives_and_intakes",eq(cohort.whole_original_archives,original.archives)&&eq(cohort.whole_original_raw_intakes,original.raw_intakes));
    const records=cohort.complete_original_records, originals=new Map(original.original_records.map(r=>[r.name,r]));
    check(name+"_whole_ordinary_record_set",records.length===recordCount&&originals.size===recordCount&&records.every(r=>originals.has(r.name)));
    check(name+"_ordinary_record_bytes_and_saved_origin",records.every(r=>identity(r.complete_raw,r.pin)&&eq(r.pin,originals.get(r.name).pin)&&r.complete_raw===originals.get(r.name).raw));
    check(name+"_whole_original_global",identity(cohort.original_complete_global.complete_raw,cohort.original_complete_global.pin)&&eq(JSON.parse(cohort.original_complete_global.complete_raw),cohort.original_complete_global.body));
    const allAcceptances=name==="c55" ? original.module_acceptances : Object.values(original.module_acceptances).map(r=>r.body);
    check(name+"_original_whole_cohort_pass_preserved",allAcceptances.length===moduleCount&&allAcceptances.every(a=>a.status==="passed"&&a.same_object_preserved===true&&a.accepted_dependency_rebuilds===0&&a.accepted_dependency_replays===0));
    check(name+"_standard_axioms_only",allAcceptances.every(a=>Object.values(a.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))));
    for(const row of out.additions.modules.filter(r=>r.raw_provenance?.intake_id===original.raw_intakes[0].id)){
      const acceptance=allAcceptances.find(a=>a.module===row.module);
      check(name+"_selected_member_"+row.module,!!acceptance&&eq(original.rows.find(r=>r.module===row.module),row)&&acceptance.object.bytes===row.object.bytes&&acceptance.object.sha256===row.object.sha256&&acceptance.source.bytes===row.source.bytes&&acceptance.source.sha256===row.source.sha256&&eq(acceptance.endpoints,row.raw_provenance.endpoints));
    }
    recordFacts.push({cohort:name,modules:moduleCount,ordinary_records:recordCount,source:cohort.original_run.source_commit,run:cohort.original_run.run_id,job:cohort.original_run.job_id});
  }
  check("c70_null_review_not_fabricated",c70.root_independent_intake_review===null&&p.c70_complete_cohort.historical_root_independent_review_field===null);
  for(const b of p.newly_checked_pair94_member_bindings){
    const cohort=b.cohort==="c55"?p.c55_complete_cohort:p.c70_complete_cohort;
    const byBlob=new Map(cohort.complete_original_records.map(r=>[r.pin.blob,r]));
    const summaryRecord=byBlob.get(b.summary.blob);
    check("selected_summary_"+b.module,!!summaryRecord&&eq(JSON.parse(summaryRecord.complete_raw),b.complete_summary));
    check("selected_sources_audits_"+b.module,identity(b.source.raw,b.source.pin)&&identity(b.audit.raw,b.audit.pin));
    check("selected_original_three_stages_"+b.module,Object.values(b.stages).length===3&&Object.values(b.stages).every(s=>{
      const record=byBlob.get(s.receipt.blob),log=byBlob.get(s.log.blob);
      return record&&log&&eq(JSON.parse(record.complete_raw),s.record)&&s.record.returncode===0&&s.record.status==="passed"&&s.record.address_space_bytes===8589934592&&s.record.wall_seconds_limit===1200&&s.record.log_bytes===s.log.bytes&&s.record.log_sha256===s.log.sha256;
    }));
    check("selected_same_runtime_"+b.module,b.complete_summary.official_checker.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&b.complete_summary.official_checker.toolchain==="leanprover/lean4:v4.19.0");
  }
  const prefix=out.additions.modules.find(r=>r.acceptance_kind==="ORIGINAL_CANONICAL_REPORT");
  check("canonical_original_report_pass",canonical.status==="passed"&&canonical.errors.length===0&&canonical.source_commit==="92af573a93dc23479019fd189ca711318fb086a1"&&canonical.toolchain==="leanprover/lean4:v4.19.0");
  check("canonical_exact_source_and_key",canonical.source_modules_sha256[prefix.module]===prefix.source.sha256&&canonical.phases.kernel_replay.accepted_module_keys[prefix.module]===prefix.replay_key);
  check("canonical_full_report_descriptor_identity",out.after.reports.length===1&&["id","path","bytes","sha256","source_commit"].every(k=>out.after.reports[0][k]===p.canonical_prefix_custody.pin[k])&&out.after.reports[0].blob_sha===p.canonical_prefix_custody.pin.blob);
  check("nine_original_validator_bodies_literal",p.current_validator_context.reused_functions.length===9&&p.current_validator_context.reused_functions.every(f=>u.bytes(f.complete_source)===f.bytes&&u.sha256(f.complete_source)===f.sha256&&runner.includes(f.complete_source)));
  check("current_gate_still_rejects_new_report",runner.includes('assert DEPS["reports"]==[] and len(DEPS["raw_intakes"])==11')&&runner.includes('assert DEPS["reports"]==legacy["reports"]==[] and legacy["raw_intakes"]==[]'));
  check("new_native_and_acceptance_not_claimed",p.result.new_acceptance_credit===0&&p.result.current_selection_compatible===false&&p.acceptance_and_availability.current_accepted_pool_before===308&&p.acceptance_and_availability.current_accepted_pool_after===308);
  return {status:"PASS_UNSELECTED_ORIGINAL_CUSTODY_NOT_NATIVE_SELECTION",checks,check_count:checks.length,all_checks_pass:true,counts:descriptor.counts,whole_original_record_facts:recordFacts,complete_constructor_output:out,findings:[],mandatory_successor_obligations:p.remaining_adapter_and_selection_obligations,p196:"UNDECIDED"};
}
