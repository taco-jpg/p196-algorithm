function verifyStructuralDelta238(F,B,H){
const c=[],ok=(name,pass)=>c.push({name,pass:!!pass}),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),copy=x=>JSON.parse(JSON.stringify(x));
const d=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),m=JSON.parse(F["EXACT_METADATA_DELTA.json"]);
for(const [name,old,now,gs]of [["runner",B.runner,F["HOSTED_RUNNER.py"],d.runner_groups],["workflow",B.workflow,F["HOSTED_WORKFLOW.yml.txt"],d.workflow_groups]]){
let s=old;for(const g of gs){ok(name+" forward occurrence:"+g.label,s.split(g.before).length-1===(g.count||1));s=s.split(g.before).join(g.after);}ok(name+" whole forward",s===now);s=now;
for(const g of [...gs].reverse()){ok(name+" inverse occurrence:"+g.label,s.split(g.after).length-1===(g.count||1));s=s.split(g.after).join(g.before);}ok(name+" whole inverse",s===old);}
ok("Six runner/eight workflow groups",d.runner_groups.length===6&&d.workflow_groups.length===8);
const at=(v,p)=>p.reduce((a,k)=>a[k],v);
function apply(v,ops,orders,inverse){v=copy(v);for(const o of inverse?[...ops].reverse():ops){const k=inverse?({add:"remove",remove:"add",replace:"replace"}[o.op]):o.op,p=o.path,x=inverse?o.before:o.after;if(!p.length){v=copy(x);continue;}const a=at(v,p.slice(0,-1)),key=p[p.length-1];if(k==="remove"){if(Array.isArray(a))a.splice(key,1);else delete a[key];}else if(k==="add"&&Array.isArray(a))a.splice(key,0,copy(x));else a[key]=copy(x);}
for(const o of orders){const x=at(v,o.path),y={};for(const k of inverse?o.before:o.after)y[k]=x[k];if(o.path.length)at(v,o.path.slice(0,-1))[o.path[o.path.length-1]]=y;else v=y;}return JSON.stringify(v,null,2)+"\n";}
const old={"CURRENT_SOURCE_AUTHORITY.json":B.old_source_authority,"BASELINE_ACTUAL_CONTROL_BINDINGS.json":B.old_baseline,"CURRENT_PREPARATION_ACCOUNTING.json":B.old_accounting,"SOURCE_IMPORT_CLOSURE.json":B.graph,"QUERY_INVENTORY.json":B.query,"PREPARATION_SCOPE.json":B.old_scope,"CURRENT_CONTROL_REVIEW.REQUIRED.json":B.old_review_req,"ACTIVATION.TEMPLATE.json":B.template,"INPUT_BINDINGS.json":B.inputs};
for(const g of m.groups){ok("Metadata old pin:"+g.path,same(H.fingerprint(old[g.path]),g.before));ok("Metadata new pin:"+g.path,same(H.fingerprint(F[g.path]),g.after));ok("Metadata whole forward:"+g.path,apply(JSON.parse(old[g.path]),g.operations,g.object_key_orders,false)===F[g.path]);ok("Metadata whole inverse:"+g.path,apply(JSON.parse(F[g.path]),g.operations,g.object_key_orders,true)===old[g.path]);}
ok("Nine metadata groups437 operations",m.groups.length===9&&m.operation_count===437);
function functions(s){const a=[...s.matchAll(/^( {0,4})def ([A-Za-z_]\w*)\(/gm)];return a.map((v,n)=>({name:v[1]+v[2],body:s.slice(v.index,a[n+1]?.index??s.length)}));}
const a=functions(B.runner),b=functions(F["HOSTED_RUNNER.py"]),norm=s=>s.replaceAll("p196-twelve-middle-successor-native238repair01-result-v1","p196-twelve-middle-successor-native238-result-v1").replaceAll("PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE","PASS_TWELVE_MIDDLE_SUCCESSOR_CORE").replaceAll("ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY");
ok("All45 executable function chunks retained",a.length===45&&b.length===45);for(let n=0;n<a.length;n++)ok("Whole function apart from exact declared scope literals:"+a[n].name,a[n].name===b[n]?.name&&norm(b[n].body)===a[n].body);
return c;
}
