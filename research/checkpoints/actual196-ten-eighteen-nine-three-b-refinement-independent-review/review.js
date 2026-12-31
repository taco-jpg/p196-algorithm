function review(I,H){
const checks=[];function ck(label,ok){checks.push({label,ok:!!ok});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck("whole source identity",eq(H(I.source),I.api.source));
ck("whole audit identity",eq(H(I.audit),I.api.audit));
ck("source forbidden admitted mechanisms absent",!/(?<![A-Za-z0-9_])(sorry|admit|axiom|native_decide)(?![A-Za-z0-9_])/.test(I.source.replace(/\/\-[\s\S]*?\-\//g,"")));
const srcEP=[...I.source.matchAll(/^theorem\s+(\w+)([\s\S]*?) := by/gm)];
ck("all five public declarations",srcEP.length===5&&I.api.endpoints.length===5);
for(const e of I.api.endpoints){const short=e.name.split(".").pop(),r=srcEP.find(x=>x[1]===short);ck(short+" raw full type",r&&r[2]===e.raw_type);ck(short+" complete declaration",I.source.includes(e.complete_declaration+" := by"));ck(short+" full imported type",I.audit.includes("example"+e.raw_type+" := by"));ck(short+" complete explicit caller",I.audit.includes("exact "+e.name+" "+e.arguments.join(" ")));ck(short+" axiom query",I.audit.includes("#print axioms "+e.name));}
ck("27 full explicit callers",I.api.endpoints.reduce((n,e)=>n+e.arguments.length,0)===27);
for(const d of I.api.definitions){ck(d.name+" full definition source",I.source.includes(d.complete_definition));ck(d.name+" definition pin",eq(H(d.complete_definition),d.pin));const body=d.complete_definition.split(" :=\n")[1];ck(d.name+" full rfl audit",body&&I.audit.includes(body+" := by\n  rfl"));}
for(const c of I.api.complete_original_contracts){ck("R whole source "+c.name,eq(H(I.r_source),c.source));ck("R complete original "+c.name,I.r_source.includes(c.complete_definition));}
for(const c of I.api.complete_growing_contracts){ck("B whole source "+c.name,eq(H(I.b_source),c.source));ck("B complete original "+c.name,I.b_source.includes(c.complete_definition));}
ck("used growing theorem whole type",I.b_source.includes(I.api.used_public_growing_type+" := by"));
ck("PreviousColumnRow whole source",eq(H(I.previous_source),I.api.previous_column_row.source));ck("PreviousColumnRow complete definition",I.previous_source.includes(I.api.previous_column_row.full));
const originalB=I.api.complete_original_contracts.find(x=>x.name==="BHistory").complete_definition;
const refinedB=I.api.definitions.find(x=>x.name.endsWith(".RefinedBHistory")).complete_definition;
ck("every old B field literal prefix",refinedB.startsWith(originalB.replace("def BHistory","def RefinedBHistory")+" ∧"));
const originalS=I.api.complete_original_contracts.find(x=>x.name==="SelectedHistory").complete_definition;
const refinedS=I.api.definitions.find(x=>x.name.endsWith(".RefinedSelectedHistory")).complete_definition;
ck("SelectedHistory only B refinement",refinedS===originalS.replace("def SelectedHistory","def RefinedSelectedHistory").replace("∨ BHistory ","∨ RefinedBHistory "));
ck("SAME h used at exact three subtractions",I.source.includes("(t-1-1-1) K u v h (by omega) hu ports.1 rowH.1"));
ck("unchanged A branch both directions",(I.source.match(/exact Or.inl aBranch/g)||[]).length===2);
ck("source dependency count",I.closure.accepted_count===145&&I.closure.pending_count===2);
const basis=new Map(I.accepted_basis.map(x=>[x.module,x]));
for(const x of I.closure.accepted_providers)ck("original accepted source/object "+x.module,basis.has(x.module)&&eq(x.source,basis.get(x.module).source)&&eq(x.object,basis.get(x.module).object)&&eq(x.imports,basis.get(x.module).imports));
for(const x of I.closure.pending_dependencies)ck("pending exact source "+x.module,eq(x.source,H(x.module.endsWith(".TenEighteenNineThreeSelectedHistory")?I.r_source:I.b_source)));
ck("no pending dependency missing",I.closure.pending_dependencies.length===2);
ck("source graph holes absent",I.closure.graph.holes.length===0);
ck("source graph cycles absent",I.closure.graph.cycles.length===0);
ck("source graph conflicts absent",I.closure.graph.conflicts.length===0);
ck("no provider rebuild",I.closure.provider_rebuilds===0&&I.closure.provider_replays===0);
return{checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok)};
}
