"use strict";
function checkRecovery382NativeRecordProjection(I,U){
  const checks=[];function c(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(r){return {bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob};}
  function auth(w,name){const r=U.rawIdentity(U.utf8Encode(w.body,33554432));c(name+" whole bytes",same(pin(r),pin(w.record)));return w.body;}
  const before=auth(I.before,"before"),after=auth(I.after,"after"),transport=auth(I.transport,"literal transport");
  const scope=JSON.parse(auth(I.spec,"literal spec")),binding=JSON.parse(auth(I.original_binding,"genuine378 binding")),copy=JSON.parse(auth(I.original_copy,"genuine378 copy"));
  const log=auth(I.log,"genuine382 log"),jobs=JSON.parse(auth(I.jobs,"genuine382 jobs")),arts=JSON.parse(auth(I.artifacts,"genuine382 artifacts"));
  const pairs=[
    ['expected_record(value["current_carrier_record"],producer["whole_companion_record"],','expected_record(projected(value["current_carrier_record"]),producer["whole_companion_record"],'],
    ['expected_record(original_binding["foundation_copy_receipt_record"],','expected_record(projected(original_binding["foundation_copy_receipt_record"]),']
  ];
  let reconstructed=before;
  for(const [old,next]of pairs){c("one exact old span "+old,reconstructed.split(old).length===2);reconstructed=reconstructed.replace(old,next);}
  c("two insertions and every other source byte literal",reconstructed===after);
  let reverse=after;for(const [old,next]of pairs.slice().reverse())reverse=reverse.replace(next,old);
  c("full inverse reconstructs original",reverse===before);
  c("exact total22-byte repair",U.utf8Encode(after,33554432).length-U.utf8Encode(before,33554432).length===22);
  c("transport expected_record remains strict computed key",transport.includes('and actual["computed_git_blob"] == expected["computed_git_blob"]'));
  c("existing projected accepts native Git alias",transport.includes('rec.get("computed_git_blob", rec.get("git_blob"))'));
  for(const [label,value]of [["binding",binding],["copy",copy]]){
    const r=value.current_carrier_record;
    c(label+" original has git_blob only",Object.keys(r).sort().join()===["bytes","git_blob","sha256"].sort().join());
    c(label+" projected carrier preserves all three identities",same(pin(r),pin(scope.current_parent_producer.whole_companion_record)));
    c(label+" original execution remains378",value.source_commit===scope.parent.source_commit&&value.run_id===scope.parent.run_id&&value.job_id===scope.parent.job_id&&value.attempt===1);
    c(label+" old prior remains0",value.current_native_prior_attempts===0);
  }
  c("original copy pin uses native alias",Object.keys(binding.foundation_copy_receipt_record).sort().join()===["bytes","git_blob","sha256"].sort().join());
  c("projected copy pin authenticates genuine whole original",same(pin(binding.foundation_copy_receipt_record),pin(I.original_copy.record)));
  c("selected current native prior remains1/154/141",same(scope.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141}));
  const run=before.slice(before.indexOf("    def run(self):"),before.indexOf("    def close(self, failure):"));
  c("reader precedes runtime and native execution",run.indexOf("self.authenticate_current378(path)")<run.indexOf("self.materialize_runtime()")&&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
  const reader=before.slice(before.indexOf("    def authenticate_current378("),before.indexOf("    def authenticate_retained_companion("));
  c("first defective native pin precedes virtual companion",reader.indexOf(pairs[0][0])<reader.indexOf("self.authenticate_retained_companion(view)"));
  c("second defective native pin precedes virtual companion",reader.indexOf(pairs[1][0])<reader.indexOf("self.authenticate_retained_companion(view)"));
  c("runtime archive materialization only in later local compact path",before.indexOf('destination = self.out/self.spec["paths"]["runtime_zip"]')>before.indexOf("    def extract_runtime_and_foundation_only("));
  c("no native stage call in failed reader",!reader.includes("gate.run(")&&!reader.includes("self.component.Actual196Ancestry3("));
  const marker=prefix=>{const lines=log.split(/\r?\n/).filter(l=>l.includes(prefix+" "));c("exact one observed "+prefix,lines.length===1);return JSON.parse(lines[0].slice(lines[0].indexOf(prefix+" ")+prefix.length+1));};
  const source=marker("ANCESTRY3_RECOVERY378_SOURCE"),failure=marker("ANCESTRY3_RECOVERY378_HOST_FAILURE"),custody=marker("ANCESTRY3_RECOVERY378_CUSTODY");
  c("observed KeyError only",same(failure,{message:"'computed_git_blob'",type:"KeyError"}));
  c("zero observed native BEGIN frames",!log.includes("ORIGINAL18_NATIVE_RAW_BEGIN "));
  c("observed current source preflight26",source.selected_files===26&&source.status==="EXACT_SOURCE_GATE_PASSED");
  c("observed complete84 and no runtime ZIP",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===84&&custody.whole_current378_verified===true&&custody.exact_runtime_archive_verified===false&&custody.custody_errors===0&&custody.unverified_files===0);
  c("observed original requests1/1/1",same(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
  c("terminal job/source match",jobs.jobs.length===1&&jobs.jobs[0].head_sha===source.source_commit&&jobs.jobs[0].conclusion==="failure");
  c("one new unrequested recovery primary",arts.artifacts.length===1&&arts.artifacts[0].id===17985147567&&arts.artifacts[0].workflow_run.head_sha===source.source_commit);
  c("observation limitations explicit",I.observation_limits.traceback_line_observed===false&&I.observation_limits.host_result_body_held===false&&I.observation_limits.zero_native_is_source_order_deduction===true);
  c("no prohibited execution in this packet",Object.values(I.operations).every(v=>v===0));
  return {schema:"p196-recovery382-record-projection-source-checks-v1",status:"PASS_SOURCE_ONLY_TWO_BOUNDARY_PROJECTIONS",count:checks.length,checks,selected:I.after.record,observed_failure:failure,source_inference:{earliest_deterministic_native_pin_mismatch_before_runtime_and_native:true,traceback_line_observed:false,new_native_attempts_measured:false},operations:I.operations};
}
