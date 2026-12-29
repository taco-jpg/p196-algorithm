function runCheck(d){
const checks=[];function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
let raw=d.original;
for(const x of d.ops){ok("unique forward "+x.id,raw.split(x.from).length-1===1);raw=raw.replace(x.from,x.to);}
ok("exact selected controller",raw===d.selected);
for(const x of [...d.ops].reverse()){ok("unique inverse "+x.id,raw.split(x.to).length-1===1);raw=raw.replace(x.to,x.from);}
ok("whole previous controller restored",raw===d.original);
let p=JSON.parse(JSON.stringify(d.plan));p.controller=d.old_plan.controller;delete p.cleanup_policy.termination_scope;p.required_final_readback=p.required_final_readback.slice(0,-2);
ok("plan changes limited to controller and exact gate documentation",JSON.stringify(p)===JSON.stringify(d.old_plan));
ok("claim status gate exists once",d.selected.split('require(claim.get("status")=="active"').length-1===1);
ok("both fresh-window checks retained",d.selected.split('int(time.time()*1000)+int((cap+5.0)*1000)<claim["expiresAt"]').length-1===2);
ok("final window is immediately before Popen",d.selected.includes('"Live claim window became insufficient during durable setup; no child launch")\n            child=subprocess.Popen'));
ok("group KILL is in finally",d.selected.includes('finally:\n        # Always target the retained PGID, including when its leader already exited.\n        request(signal.SIGKILL)'));
ok("group exhaustion is not inferred",d.selected.includes('"group_exhaustion_verified":False'));
ok("allocation remains disabled",d.plan.allocation===null&&d.plan.activation===null&&d.plan.independent_control_review===null);
ok("native source and audit literal",JSON.stringify(d.plan.selected)===JSON.stringify(d.old_plan.selected));
return{schema:"p196-MHigh-v3-exact-delta-check",status:"PASS_EXACT_SOURCE_AND_PLAN_DELTA",checks,findings:["Three reviewer findings are addressed by exact recorded source changes.","The entire previous controller and plan are recoverable from the inverse.","No native source/audit/object or previous charge changed.","This exact-splice check is not an independent behavioral control decision."],native_calls:0,old_comparison_replays:0,behavioral_simulation_calls:0,allocation:null,activation:null,independent_review:null};
}