function check(I,H){
const out=[],ck=(n,x)=>out.push({name:n,pass:!!x}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),q=I.correction;
let f=I.old_source,b=I.source;
for(const [i,x]of q.substitutions.entries()){ck("one old "+i,f.split(x.before).length===2);ck("one new "+i,b.split(x.after).length===2);f=f.replace(x.before,x.after);b=b.replace(x.after,x.before);}
ck("whole source forward",f===I.source);ck("whole source inverse",b===I.old_source);
const old=JSON.parse(I.old_plan),p=JSON.parse(I.plan),inverse=JSON.parse(I.plan);inverse.targets[0].source=old.targets[0].source;
ck("whole plan target inverse",JSON.stringify(inverse,null,2)+"\n"===I.old_plan);
ck("whole public contracts",same(old.targets[0].contracts,p.targets[0].contracts));
ck("whole full audit",same(old.targets[0].audit,p.targets[0].audit));
ck("whole imported audit",same(old.targets[0].imported_audit,p.targets[0].imported_audit));
ck("whole qualified providers",same(old.providers,p.providers));
ck("whole pending providers",same(old.pending_providers,p.pending_providers));
ck("whole graph",same(old.graph,p.graph)&&same(old.topological_order,p.topological_order));
ck("retained count corrections",p.targets[0].predicate_bodies===1&&p.accepted_followon_provider_count===5);
ck("original native counts",same(p.ordered_native_events,[2,0,4,2]));
ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(I.source)));
for(const [name,body,pin]of [["old_source",I.old_source,q.old.source],["source",I.source,q.selected.source],["old_plan",I.old_plan,q.old.plan],["plan",I.plan,q.selected.plan]])ck("pin "+name,same(H.pin(body),pin));
return{schema:"P196_G17_LIST_TAIL_REPAIR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,provider_replays:0};
}