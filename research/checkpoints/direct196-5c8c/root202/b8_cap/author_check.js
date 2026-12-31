const checks=[];
function need(label,pass,detail=null){checks.push({label,pass:!!pass,detail});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pin(item,label){const p=H.pin(item.body);need(label,same(p,item.pin),{expected:item.pin,actual:p});}
const P=JSON.parse(I.selected.plan.body),B=JSON.parse(I.base.plan.body),C=JSON.parse(I.selected.contracts.body),S=I.selected.source.body;
for(const [n,x]of Object.entries(I.selected))pin(x,"selected "+n);
pin(I.base.plan,"inherited frozen plan");
pin(I.base.source_history,"frozen B8 ancestor");
for(const a of I.suppliers){
 pin(a.source,"complete source "+a.module);
 for(const d of a.declarations)need("exact API "+a.module+"."+d.name,D(a.source.body,d.name)===d.body);
 const row=P.providers[a.module];need("consulted source row "+a.module,!!row&&(row.source.blob||row.source.git_blob)===a.source.pin.git_blob);
}
for(const [n,x]of Object.entries(I.authority))if(x&&typeof x.body==="string")pin(x,"original authority "+n);
const R=JSON.parse(I.authority.receipt.body),OP=JSON.parse(I.authority.plan.body),OC=JSON.parse(I.authority.configuration.body),IX=JSON.parse(I.authority.index.body);
const MOD="P196.Actual196SixteenTenSevenObstruction",T="P196.Direct196Overflow.BSixteenTenFiveExclusion",Q="Direct196Overflow.BSixteenTenFiveExclusion.actual_sixteen_ten_five_impossible";
const leaf=P.providers[MOD],originalTarget=OC.targets.find(x=>x.module===MOD),indexRow=IX.find(x=>x.module===MOD);
need("original PASSED",R.status==="PASSED");
need("original target literal",same(R.target,originalTarget));
need("source target/plan/selected",same(R.target.source,OP.source)&&same(R.target.source,leaf.source));
need("source/import original",same(R.target.imports,OP.imports)&&same(leaf.imports,R.target.imports));
need("object and transport identity",same(R.object,leaf.object)&&same(R.object,indexRow.object)&&same(leaf.original_transport_row,indexRow));
need("whole original stage logs",R.stages.length===3&&same(R.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"]));
for(let i=0;i<3;i++){
 const stage=R.stages[i],body=I.authority[["strict","replay","imported"][i]];
 need("stage exit "+i,stage.exit_code===0&&!stage.wall_timeout&&stage.status==="passed");
 need("stage log "+i,(stage.log_pin.blob||stage.log_pin.git_blob)===body.pin.git_blob&&stage.log_pin.bytes===body.pin.bytes&&stage.log_pin.sha256===body.pin.sha256);
}
for(const key of ["build_axioms","imported_axioms"]){
 const sets=R[key];need("original exact endpoint set "+key,same(Object.keys(sets),R.target.endpoints));
 for(const [name,axs]of Object.entries(sets))need("allowed original axioms "+key+" "+name,axs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
}
need("original terminal integrity",R.same_object_unchanged===true&&R.input_files_unchanged===true&&R.terminal_identity_errors.length===0);
need("original plan binding",(R.plan.blob||R.plan.git_blob)===I.authority.plan.pin.git_blob&&R.plan.bytes===I.authority.plan.pin.bytes&&R.plan.sha256===I.authority.plan.pin.sha256);
need("original configuration binding",(R.configuration.blob||R.configuration.git_blob)===I.authority.configuration.pin.git_blob&&R.configuration.bytes===I.authority.configuration.pin.bytes&&R.configuration.sha256===I.authority.configuration.pin.sha256);
let joins=0;
for(const [path,p]of Object.entries(OP.input_files)){
 const m=path.match(/\/(?:sources|lib)\/(P196\/.*)\.(lean|olean)$/);if(!m)continue;
 const n=m[1].replaceAll("/","."),k=m[2]==="lean"?"source":"object",q=B.providers[n]?.[k];
 need("original accepted pair "+n+" "+k,!!q&&(q.blob||q.git_blob)===(p.blob||p.git_blob)&&q.sha256===p.sha256&&q.bytes===p.bytes);joins++;
}
need("134 original pairs",joins===268&&OP.native_parent_count===134);
need("retained import closure",same(leaf.imports,["P196.Actual196TwoFourteenPZeroAOneFiveFiveThree"]));
for(const [n,r]of Object.entries(P.providers))if(n!==MOD)need("whole literal prior row "+n,same(r,B.providers[n]));
need("one qualified new leaf",Object.keys(P.providers).length===138&&Object.keys(P.providers).filter(n=>!B.providers[n]).join()===MOD);
const graph={};for(const [n,r]of Object.entries(P.providers))graph[n]=r.imports.filter(x=>!P.standard_roots.includes(x));
for(const t of P.targets)graph[t.module]=t.imports.filter(x=>!P.standard_roots.includes(x));
need("exact project import graph",same(graph,P.graph));
need("complete counts",P.provider_count===138&&P.pending_provider_count===0&&P.target_count===1&&P.node_count===139&&P.project_import_edges===210);
const seen=new Set(),active=new Set(),ordered=[];
function visit(n){need("graph node "+n,!!graph[n]);if(!graph[n])return;if(seen.has(n))return;need("acyclic "+n,!active.has(n));if(active.has(n))return;active.add(n);graph[n].forEach(visit);active.delete(n);seen.add(n);ordered.push(n);}
visit(T);need("minimal complete graph",seen.size===139&&same(ordered,P.topological_order));
const target=P.targets[0];need("target exact identities",target.module===T&&same(target.source,I.selected.source.pin)&&same(target.audit,I.selected.full.pin)&&same(target.imported_audit,I.selected.imported.pin));
need("source only null object",target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED"&&P.pending_providers.length===0);
need("query contract",same(target.stage_query_counts,[1,0,1,1])&&same(C.stage_query_counts,[1,0,1,1]));
const decl=D(S,"actual_sixteen_ten_five_impossible"),header=decl.slice("theorem actual_sixteen_ten_five_impossible".length,decl.indexOf(":= by")).trim();
need("literal complete public contract",C.theorems.length===1&&C.definitions.length===0&&C.theorems[0].header===header&&C.theorems[0].arguments==="t n d room can head");
need("full audit literal header",I.selected.full.body.includes("example "+header+" :="));
need("full audit exact endpoint",I.selected.full.body.includes("_root_."+Q+" t n d room can head"));
need("full/imported exact query",I.selected.full.body.includes("#print axioms "+Q)&&I.selected.imported.body==="import "+T+"\n#print axioms "+Q+"\n");
need("source query count and namespace",(S.match(/^#print axioms /gm)||[]).length===1&&S.includes("namespace Direct196Overflow.BSixteenTenFiveExclusion"));
need("public original caller only",header==="(t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[16,10,5]) : False");
need("no proof holes or external evaluator",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/.test(S));
need("no bare reserved prefix binder",!/\b(?:let|have|obtain|rcases)\s+prefix\b/.test(S));
need("no unsupported by_contra",!/\bby_contra\b/.test(S));
need("exact private supplier namespace",S.includes("let supplier := \x60P196.Actual196SixteenTenSevenObstruction")&&S.includes("let space := \x60Actual196SixteenTenSevenObstruction"));
const spine=[
 ["actual_one_zero_twelve_fourth_upper","actual_head_one_growing_predecessor","growing_output_bounds"],
 ["actual_two_one_five_large_fourth_impossible","reuse16105Mode[two_one_five_growing_impossible]","actual_one_zero_twelve_fourth_upper"],
 ["actual_four_two_eleven_impossible","reuse16105Mode[below_base_growing_impossible]","actual_two_one_five_large_fourth_impossible"],
 ["actual_eight_five_two_impossible","reuse16105Mode[below_base_growing_impossible]","actual_four_two_eleven_impossible"],
 ["actual_sixteen_ten_five_impossible","forward_head_gt_ten_nongrowing","actual_eight_five_two_impossible"]
];
for(const [n,mode,next]of spine){const d=D(S,n);need("actual clock "+n,d.includes("actual_width_five_three t n d room can"));need("actual mode reuse "+n,d.includes(mode));need("same predecessor caller "+n,d.includes(next)&&d.includes("canE"));need("complete width join "+n,d.includes("nextWidth q K=n at next"));}
const cells=[
 ["actual_two_one_five_large_fourth_impossible",[2,1,5],[1,0,12],[0,0,1],[0,1,1]],
 ["actual_four_two_eleven_impossible",[4,2,11],[2,1,5],[0,0,0],[0,0,1]],
 ["actual_eight_five_two_impossible",[8,5,2],[4,2,11],[0,0,1],[0,1,0]],
 ["actual_sixteen_ten_five_impossible",[16,10,5],[8,5,2],[0,0,0],[0,0,1]]
];
for(const [n,out,src,low,far]of cells){const d=D(S,n);for(let i=0;i<3;i++){
 need("original inverse output "+n+" "+i,d.includes("q n "+i+" "+(i?low[i-1]:0)+" "+(i?far[i-1]:0)+" "+out[i]+" ad"));
 need("inverse source "+n+" "+i,d.includes("change q "+i+"="+src[i]+" at q"+i));
 need("physical low "+n+" "+i,d.includes("change carry q "+(i+1)+"="+low[i]+" at low"+(i+1)));
 need("physical far "+n+" "+i,d.includes("change carry q (n-"+(i+1)+")="+far[i]+" at far"+(i+1)));
}}
need("large-fourth direct cell",D(S,"actual_two_one_five_large_fourth_impossible").includes("ng_cell] q n 3 1 1 v")&&!D(S,"actual_two_one_five_large_fourth_impossible").includes("(q 3) 1 1 v"));
need("reflected fourth lower9",D(S,"actual_four_two_eleven_impossible").includes("have large : 9≤q 3 := by omega"));
need("first mode inherited, no reproved mode bodies",(S.match(/reuse16105Mode\[two_one_five_growing_impossible\]/g)||[]).length===1&&(S.match(/reuse16105Mode\[below_base_growing_impossible\]/g)||[]).length===2);
for(const [n,x]of Object.entries(I.local))pin(x,"local evidence "+n);
const local=new Function(I.local.code.body)();need("saved new coefficient calculation",same(local,JSON.parse(I.local.result.body))&&local.passed===3&&local.failed===0);
need("no actual execution",Object.values(I.operations).every(x=>x===0));
return {schema:"p196-b8-sixteen-ten-five-author-check-result-v1",status:checks.every(x=>x.pass)?"PASS_STATIC_AND_LOCAL_SOURCE_ONLY":"AUTHOR_CHECK_FAILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native:0,provider_replays:0,object_acquisitions:0};