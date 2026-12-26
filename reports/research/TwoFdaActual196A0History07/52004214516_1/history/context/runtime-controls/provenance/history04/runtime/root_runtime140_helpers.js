function(input,pin){
const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),peq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
const occurrences=(s,x)=>{const a=[];for(let i=s.indexOf(x);i>=0;i=s.indexOf(x,i+x.length))a.push(i);return a;};
const fns=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].index:s.length;const j=s.indexOf("\nif __name__",ms[i].index);if(j>=0&&j<end)end=j+1;out[ms[i][1]]=s.slice(ms[i].index,end);}return out;};
let groups=0,edits=0,unchanged=0;
for(const [role,delta]of Object.entries(input.delta.files)){
const before=input.baseline[role],after=input.current[role];ck(role+" baseline pin",peq(pin(before),delta.baseline));ck(role+" current pin",peq(pin(after),delta.current));
let w=before;
for(const g of delta.groups){
ck(role+"/"+g.id+" exact all before occurrences",eq(occurrences(w,g.before),g.working_before_offsets)&&g.occurrences===g.working_before_offsets.length);
let shifted=0,expectedAfter=[];for(const pos of g.working_before_offsets){expectedAfter.push(pos+shifted);shifted+=g.after.length-g.before.length;}
ck(role+"/"+g.id+" complete after offsets",eq(expectedAfter,g.working_after_offsets));
for(const pos of [...g.working_before_offsets].reverse())w=w.slice(0,pos)+g.after+w.slice(pos+g.before.length);
ck(role+"/"+g.id+" every written literal",g.working_after_offsets.every(pos=>w.slice(pos,pos+g.after.length)===g.after));
groups++;edits+=g.occurrences;
}
ck(role+" whole forward source",w===after);w=after;
for(const g of [...delta.groups].reverse()){ck(role+"/"+g.id+" reverse contexts",g.working_after_offsets.every(pos=>w.slice(pos,pos+g.after.length)===g.after));for(const pos of [...g.working_after_offsets].reverse())w=w.slice(0,pos)+g.before+w.slice(pos+g.after.length);}
ck(role+" whole reverse source",w===before);
const a=fns(before),b=fns(after);
ck(role+" function names unchanged",eq(Object.keys(a),Object.keys(b)));
for(const name of delta.unchanged_functions){ck(role+" complete function unchanged "+name,a[name]===b[name]);unchanged++;}
ck(role+" complete changed function set",eq(Object.keys(a).filter(n=>a[n]!==b[n]),delta.changed_functions));
const groupLiteral=/^GROUPS\s*=\s*\{([^}]+)\}/m.exec(after)?.[1]||"",parsed={};for(const m of groupLiteral.matchAll(/['"](\w+)['"]\s*:\s*\((\d+),\s*(\d+)\)/g))parsed[m[1]]=[+m[2],+m[3]];
ck(role+" exact four groups",eq(parsed,{history:[6,11],earlier_clock:[2,4],finite_rows:[3,7],selectors:[2,6]}));
ck(role+" fresh gate identity",after.includes("actual196-a0-history04")||after.includes("actual196_a0_history04"));
}
ck("literal change totals",groups===17&&edits===53&&unchanged===24);
const b=input.current.bootstrap,c=input.current.collector,r=input.current.controller;
const bindings=[
["controller140 input count",r.includes("assert len(plan['modules'])==140")],
["controller140 registry",r.includes("registry['count']==140 and len(expected)==140 and expected==actual")],
["controller280 readonly flags",r.includes("all140_inputs_bound_to_root_registry=True,all280_readonly_inputs_verified=True")],
["collector280 path classifier",c.includes('assert len(accepted_payload_paths) == 280')],
["collector140 registry",c.includes('registry["count"] == 140 and len(expected) == 140 and expected == current')],
["collector280 master flag",c.includes('master["all280_readonly_inputs_verified"] is True')],
["bootstrap13/28 aggregate",b.includes('pins["new_targets"]==13 and pins["endpoint_symbols"]==28')],
["bootstrap13 disjoint target union",b.includes("assert len(names)==13")&&b.includes('assert not names.intersection(p["targets"]);names.update(p["targets"])')],
["single current hydrate call",occurrences(b,"result=hydrator.hydrate(").length===1&&b.includes('result=hydrator.hydrate(controls/"actual196_a0_history140_manifest.json",\n                                controls/"ACCEPTED_PAIR_REGISTRY.json",\n                                host/"accepted_inputs",host/"hydration-receipt.json")')],
["return140",b.includes('assert result["dependency_pairs"]==140')],
["return list280",b.includes('assert len(result["members"])==result["member_count"]==280')],
["return raw bytes73743076",b.includes('assert result["raw_member_bytes"]==73743076')],
["return no proof",b.includes('assert result["proof_invocations"]==result["accepted_proof_rebuilds"]==0')],
["current controller digest",b.includes('CONTROLLER="'+input.intake.controller.sha256+'"')],
["current registry digest",b.includes('REGISTRY="'+input.registry.sha256+'"')],
["unchanged transport class",b.includes('"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY"')],
["raw bytes capacity check",b.includes("shutil.disk_usage(host).free>=4*73743076+64*1024**2")]
];for(const[x,y]of bindings)ck(x,y);
const budgetLines=b.split("\n").filter(x=>/transport.*(?:300|3|4)|retry.*(?:300|3|4)/.test(x));
ck("shared transport budget assertions retained",budgetLines.length>=3&&budgetLines.every(x=>input.baseline.bootstrap.includes(x)));
return{schema:"p196-history04-root-runtime-data-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,pass:checks.every(x=>x.pass),literal_groups:groups,literal_occurrences:edits,unchanged_functions:unchanged,transport_budget_lines:budgetLines};
}
