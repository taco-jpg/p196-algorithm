
function testOneTargetParser(verify,make,refresh,staticText,U){
 const fixed=JSON.parse(staticText),rows=[];const check=(name,ok)=>rows.push({name,pass:!!ok});
 const cases=[["complete",{},true,1,3],["compile failure",{failStage:0},true,0,1],["replay failure",{failStage:1},true,0,2],["audit failure",{failStage:2},true,0,3],["sorry in failed compile",{failStage:0,failedSorry:true},true,0,1],["preflight failure",{noStages:true},true,0,0],["interrupted after compile",{stopAfterStages:1},true,0,1],["interrupted after replay",{stopAfterStages:2},true,0,2],["missing acceptance marker",{omitAcceptanceFor:0},true,0,3],["post-native failure",{postNativeFailure:true},true,1,3],["missing bundle", {noBundle:true},false,0,3],["no timestamps",{timestamps:false},true,1,3]];
 for(const [name,opts,valid,accepted,stages] of cases){const f=make(fixed,U,opts),r=verify(f.input,staticText,U);check(name+" validity",r.transcript_valid===valid);check(name+" authority",r.accepted_module_count===accepted&&r.accepted_endpoint_count===4*accepted);check(name+" stages",r.native_stage_count===stages);check(name+" no external actions",r.original_endpoint_requests===0&&r.native_processes===0&&r.accepted_proof_replays===0);}
 const bads=[
 ["wrong run",x=>x.identity.run_id++],
 ["wrong head",x=>x.identity.head="f".repeat(40)],
 ["wrong old count",x=>x.scope.old_module_count=123],
 ["old cohort append",x=>x.scope.targets.push(JSON.parse(JSON.stringify(x.scope.targets[0])))],
 ["wrong source core",x=>x.scope.source_commit="f".repeat(40)],
 ["wrong source bytes",x=>x.scope.targets[0].source_bytes++],
 ["wrong audit bytes",x=>x.scope.targets[0].audit_bytes++],
 ["nonfrozen",x=>x.scope.status="PREPARED"],
 ["terminal byte mismatch",x=>x.terminalPin.bytes++],
 ["terminal Git mismatch",x=>x.terminalOrigin.git_blob="f".repeat(40)],
 ["missing original origin",x=>x.terminalOrigin=null],
 ["wrong terminal commit",x=>x.terminalCommit.sha="f".repeat(40)],
 ["duplicate compile marker",x=>{const line=x.log.split("\n").find(v=>v.includes("R95_HEAD117_STAGE "));x.log+=line+"\n";refresh(x,U);}],
 ["accepted object corruption",x=>{x.log=x.log.replace(/("object":\{"bytes":)\d+/,"$1999999");refresh(x,U);}]
 ];
 for(const [name,mutate]of bads){const f=make(fixed,U,{});mutate(f.input);const r=verify(f.input,staticText,U);check(name+" fails closed",!r.transcript_valid&&r.accepted_module_count===0&&r.accepted_endpoint_count===0);check(name+" blocker",r.checks_failed>0);}
 const f=make(fixed,U,{}),badStatic=staticText.replace('"retained_providers": 124','"retained_providers": 123');const r=verify(f.input,badStatic,U);check("pinned static mutation rejected",!r.transcript_valid&&r.accepted_module_count===0);
 return {schema:"p196-one-target-synthetic-parser-checks-v1",synthetic_only:true,actual_original_calls:0,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}

module.exports={testOneTargetParser};
