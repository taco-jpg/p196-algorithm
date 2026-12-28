async function testRetryOwnerGuard(load){
 const H=(0,eval)("("+load("J:Hfactory")+")")(),clone=x=>JSON.parse(JSON.stringify(x)),c=load("JCountRetry:config"),guard=(0,eval)("("+load("JCountRetry:final_guard_source")+")");
 const results=[];
 const cases=[
  {id:"unchanged_actual_source_and_expected_metadata",want:true},
  {id:"unrelated_new_comment_is_not_a_blocker",want:true,edit:(v,m)=>{v.comments_5.push({id:9999999001,body:"Independent algebraic identity in a separate research namespace; no assignment changes.",user:{id:128518157}});v.issue.comments++;}},
  {id:"new_selected_lane_hold_blocks",want:false,edit:(v,m)=>{v.comments_5.push({id:9999999002,body:"Hold "+c.branch+" until ownership is reconciled.",user:{id:128518157}});v.issue.comments++;}},
  {id:"new_global_native_hold_blocks",want:false,edit:(v,m)=>{v.comments_5.push({id:9999999003,body:"Pause all native execution while ownership is reconciled.",user:{id:128518157}});v.issue.comments++;}},
  {id:"new_global_native_hold_reverse_order_blocks",want:false,edit:(v,m)=>{v.comments_5.push({id:9999999004,body:"All native activations must stop pending coordination.",user:{id:128518157}});v.issue.comments++;}},
  {id:"unreviewed_active_source_blocks",want:false,edit:(v,m)=>{v.status_in_progress={total_count:1,workflow_runs:[{id:999001,status:"in_progress",head_sha:"0".repeat(40),path:".github/workflows/unknown.yml"}]};}},
  {id:"actual_group_collision_blocks",want:false,edit:(v,m)=>{const d=clone(m.get("JCountRetry:foreign_dispositions")??load("JCountRetry:foreign_dispositions"));d.push({head:"1".repeat(40),path:".github/workflows/collision.yml",git:"2".repeat(40),sha256:"3".repeat(64),group:{kind:"LITERAL",expression:c.owned_groups[0]},generic_flags_preserved:true});m.set("JCountRetry:foreign_dispositions",d);v.status_in_progress={total_count:1,workflow_runs:[{id:999002,status:"in_progress",head_sha:"1".repeat(40),path:".github/workflows/collision.yml"}]};}},
  {id:"incomplete_active_listing_blocks",want:false,edit:(v,m)=>{v.status_queued={total_count:1,workflow_runs:[]};}},
  {id:"existing_reserved_ref_blocks",want:false,edit:(v,m)=>{v.reserved_ref={ref:"refs/heads/"+c.branch,object:{sha:c.candidate}};}},
  {id:"existing_candidate_run_blocks",want:false,edit:(v,m)=>{v.candidate_runs={total_count:1,workflow_runs:[{id:999003}]};}},
  {id:"changed_owned_reservation_blocks",want:false,edit:(v,m)=>{v.primary.body+="\nChanged reservation";}},
  {id:"previous_native_not_completed_blocks",want:false,edit:(v,m)=>{v.last_native.status="in_progress";v.last_native.conclusion=null;}},
  {id:"closed_original_custody_required",want:false,edit:(v,m)=>{m.set("JCount:original_capture_state",{state:"NOT_CLOSED"});}},
  {id:"selected_source_bytes_tamper_blocks",want:false,edit:(v,m)=>{m.set("JCountRetry:selected_source",load("JCountRetry:selected_source")+"\n");}},
  {id:"second_current_peer_required",want:false,edit:(v,m)=>{m.set("JCountRetry:controls_peers",load("JCountRetry:controls_peers").slice(0,1));}},
  {id:"expired_original_input_blocks",want:false,edit:(v,m)=>{v.input_transport_artifacts.artifacts[0].expired=true;}}
 ];
 for(const tc of cases){
  const m=new Map(),v={repo:clone(load("JCountRetry:preparation:repo")),issue:clone(load("JCountRetry:preparation:issue")),main:clone(load("JCountRetry:preparation:main")),rulesets:clone(load("JCountRetry:preparation:rulesets")),primary:clone(load("JCountRetry:primary_reservation_readback")),comments_5:clone(load("JCountRetry:preparation:comments_5")),comments_6:[],last_native:clone(load("JCountRetry:preparation:last_native")),input_transport_run:clone(load("JCountRetry:preparation:input_transport_run")),input_transport_jobs:clone(load("JCountRetry:preparation:input_transport_jobs")),input_transport_artifacts:clone(load("JCountRetry:preparation:input_transport_artifacts")),reserved_runs:{total_count:0,workflow_runs:[]},candidate_runs:{total_count:0,workflow_runs:[]}};
  for(const status of ["queued","in_progress","waiting","pending","requested"])v["status_"+status]={total_count:0,workflow_runs:[]};
  m.set("JCountRetry:operations",{ref_requests:0,native_execution:0,original_log_requests:0,original_archive_requests:0,original_object_requests:0});
  m.set("JCountRetry:activation_state",undefined);m.set("JCountRetry:guard_attempts",[]);
  m.set("JCountRetry:admission_actual_verified",{complete:true,candidate:c.candidate,guard_source_sha256:H.sha256(load("JCountRetry:final_guard_source")),peer_commits:load("JCountRetry:controls_peers").map(x=>x.commit)});
  if(tc.edit)tc.edit(v,m);
  const get=k=>m.has(k)?m.get(k):load(k),put=(k,x)=>m.set(k,x),requests=[];let branches=0;
  const api={
   clock__curr_time:async()=>({current_time:"UNIT_TEST_TIME"}),
   mcp__codex_apps__github_fetch:async({url})=>{
    requests.push(url);let value;
    if(url.endsWith("/issues/505"))value=v.issue;
    else if(url.includes("/issues/505/comments?"))value=v["comments_"+/[?&]page=([0-9]+)/.exec(url)[1]]??[];
    else if(url.endsWith("/git/ref/heads/main"))value=v.main;
    else if(url.includes("/rulesets?"))value=v.rulesets;
    else if(url.endsWith("/issues/comments/"+c.primary_comment))value=v.primary;
    else if(url.endsWith("/git/ref/heads/"+c.branch)){if(!v.reserved_ref)return {isError:true,structuredContent:{error_code:"NOT_FOUND",error_data:{status:404}}};value=v.reserved_ref;}
    else if(url.includes("/actions/runs?branch="))value=v.reserved_runs;
    else if(url.includes("/actions/runs?head_sha="))value=v.candidate_runs;
    else if(url.endsWith("/actions/runs/52201943191"))value=v.last_native;
    else if(url.includes("/actions/runs?status="))value=v["status_"+/[?&]status=([^&]+)/.exec(url)[1]];
    else if(url.includes("/jobs?"))value=v.input_transport_jobs;
    else if(url.includes("/artifacts?"))value=v.input_transport_artifacts;
    else if(url.endsWith("/actions/runs/"+load("JCountRetry:policy").reuse_three.transport_run_id))value=v.input_transport_run;
    else if(url==="https://api.github.com/repos/"+c.repository)value=v.repo;
    else throw Error("Unexpected mock URL "+url);
    return {structuredContent:{content:JSON.stringify(value)}};
   },
   mcp__codex_apps__github_create_branch:async a=>{branches++;if(a.sha!==c.candidate||a.branch_name!==c.branch)throw Error("Wrong mocked branch");return {structuredContent:{branch:a.branch_name}};}
  };
  let outcome,error=null;try{outcome=await guard(api,get,put);}catch(e){error=String(e);}
  const passed=!error&&(tc.want?branches===1&&outcome.status==="RESPONSE_RETURNED_ACTUAL_REF_READBACK_PENDING":branches===0&&outcome.status==="GUARD_NOT_SATISFIED_NO_MUTATION")&&requests.every(u=>!u.includes("/logs")&&!u.includes("/zip")&&!u.includes("/git/blobs"));
  results.push({id:tc.id,pass:passed,expected_activation:tc.want,mock_branch_calls:branches,outcome,error,network_requests:0,fixture_or_native_execution:false});
 }
 return {schema:"p196.nine-count.retry1.owner-guard-pure-unit.v1",cases:results,summary:{passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length},scope:"The real guard function and exact saved source/control state are used with in-memory metadata replies and a non-network create_branch stub. No Git, fixture, native, original, or ref action is made by these tests."};
}