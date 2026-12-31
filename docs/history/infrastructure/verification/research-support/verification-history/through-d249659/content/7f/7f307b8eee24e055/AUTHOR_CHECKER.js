"use strict";
const H=new Function(I.hash_helper.body)();
const checks=[];
function c(name,pass){checks.push({name,pass:!!pass});}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pin(name,x){c(name+" whole UTF8 identity",equal(H.pin(x.body),x.pin));}
const top=["cut","cut_full","cut_imported","history","history_full","history_imported","contracts","original_neutral_plan","original_history","original_cut","cut_normalization","root_reduction","prior_art","argument","hash_helper"];
top.forEach(k=>pin(k,I[k]));
for(const[k,x]of Object.entries(I.plans))pin("plan "+k,x);
for(const[k,x]of Object.entries(I.references))pin("API "+k,x);
for(const[k,v]of Object.entries(I.diagnostics)){pin(k+" code",v.code);pin(k+" result",v.result);}
pin("lookup code",I.lookup.code);pin("lookup result",I.lookup.result);
const base=JSON.parse(I.original_neutral_plan.body);
const cp=JSON.parse(I.plans.cut.body),hp=JSON.parse(I.plans.history.body),p=JSON.parse(I.plans.combined.body);
const providers=Object.keys(base.providers);
c("124 original providers",providers.length===124);
for(const m of providers){
 c("literal authority/source/object row "+m,equal(p.providers[m],base.providers[m])&&equal(cp.providers[m],base.providers[m])&&equal(hp.providers[m],base.providers[m]));
 c("literal graph row "+m,equal(p.graph[m],base.graph[m])&&equal(cp.graph[m],base.graph[m])&&equal(hp.graph[m],base.graph[m]));
}
const modC="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth";
const modH="P196.Direct196Overflow.BElevenNineOneElevenNineEarlier";
const modN="P196.Direct196Overflow.BNeutralNineOneZero";
function imports(s){return [...s.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]);}
for(const [label,P,counts]of [["cut",cp,[124,0,1,125,193]],["history",hp,[124,2,1,127,196]],["combined",p,[124,1,2,127,196]]]){
 c(label+" exact counts",equal([P.accepted_provider_count,P.pending_provider_count,P.target_count,P.node_count,P.project_import_edges],counts));
 c(label+" graph vertices",Object.keys(P.graph).length===P.node_count);
 c(label+" project edge count",Object.values(P.graph).reduce((a,x)=>a+x.filter(m=>Object.hasOwn(P.graph,m)).length,0)===P.project_import_edges);
 const seen=new Set();
 for(const m of P.topological_order){c(label+" topological "+m,!seen.has(m)&&P.graph[m].every(x=>!Object.hasOwn(P.graph,x)||seen.has(x)));seen.add(m);}
 c(label+" order covers exact graph",seen.size===P.node_count&&[...seen].every(m=>Object.hasOwn(P.graph,m)));
 c(label+" no native/objects",P.native_actions===0&&P.object_acquisitions===0&&P.accepted_provider_replays===0);
}
c("neutral pending whole row",equal(p.pending_providers[modN],base.targets[0])&&equal(hp.pending_providers[modN],base.targets[0]));
c("cut pending row identical target",equal(hp.pending_providers[modC],cp.targets[0]));
c("combined target rows identical standalone",equal(p.targets,[cp.targets[0],hp.targets[0]]));
for(const [label,s,P]of [["cut",I.cut.body,cp],["history",I.history.body,hp]]){
 const T=P.targets[0];
 c(label+" source",equal(T.source,H.pin(s)));
 c(label+" imports literal",equal(T.imports,imports(s))&&equal(P.graph[T.module],imports(s)));
 c(label+" target uncompiled/null object",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 const clean=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 c(label+" no unchecked declarations",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b)/.test(clean));
 c(label+" no bare by_contra",!/^\s*by_contra\b/m.test(clean));
 c(label+" no source-side queries",(clean.match(/^#print axioms /gm)||[]).length===0);
}
const C=JSON.parse(I.contracts.body);
function header(s,name){const m=s.indexOf("theorem "+name+"\n");if(m<0)throw Error("missing theorem "+name);return s.slice(m,s.indexOf(" := by",m));}
for(const k of ["cut","history"]){
 const list=k==="cut"?C.cut.public_types:[{name:modH.replace("P196.","")+".actual_eleven_nine_one_eleven_nine_earlier",header:C.history.public_type}];
 const source=I[k].body,full=I[k+"_full"].body,imported=I[k+"_imported"].body;
 c(k+" exact public theorem count",[...source.matchAll(/^theorem (\w+)/gm)].length===list.length);
 c(k+" full queries",(full.match(/^#print axioms /gm)||[]).length===list.length);
 c(k+" imported queries",(imported.match(/^#print axioms /gm)||[]).length===list.length);
 for(const z of list){const n=z.name.split(".").at(-1);const h=header(source,n);c(n+" full literal header",h===z.header&&full.includes(h.replace("theorem "+n,"example")+" :="));c(n+" imported exact endpoint",imported.includes("#print axioms "+z.name+"\n"));}
}
const ds=I.history.body.indexOf("def ElevenNineOneElevenNineEarlierAt\n"),de=I.history.body.indexOf("\ntheorem ",ds);
const definition=I.history.body.slice(ds,de).trim();
c("complete predicate contract literal",definition===C.history.whole_predicate);
const rhs=definition.slice(definition.indexOf(" :=\n")+4).trim();
c("full expanded predicate equality",I.history_full.body.includes("("+rhs+") := rfl"));
const od=I.original_history.body.slice(I.original_history.body.indexOf("def ElevenNineOneElevenNineEarlierAt\n"),I.original_history.body.indexOf("\ntheorem actual_eleven_nine_one_eleven_nine_earlier")).trim();
c("earlier complete predicate retained",definition.replace("a+b=1 ∧ columnSum d n 5≤9","columnSum d n 5≤9")===od);
c("public can/head/room6 interface",header(I.history.body,"actual_eleven_nine_one_eleven_nine_earlier").includes("(room : 6≤n)")&&!header(I.history.body,"actual_eleven_nine_one_eleven_nine_earlier").includes("far"));
c("same actual predecessor in cut join",I.history.body.includes("(t-1) n (q 5) e (by omega) small canE six"));
c("condition remains under original current far5",definition.includes("(carry (columnSum d n) (n-5)=0 →\n      a+b=1"));
c("both surviving branch domains retained",definition.includes("b=1 ∧ columnSum e n 5=9")&&definition.includes("a=1 ∧ 9≤columnSum e n 5 ∧ columnSum e n 5≤14"));
const delta=JSON.parse(I.cut_normalization.body);
c("normalization forward exact",I.original_cut.body.replace(delta.old,delta.new)===I.cut.body);
c("normalization inverse exact",I.cut.body.replace(delta.new,delta.old)===I.original_cut.body);
c("explicit carry normalization",I.cut.body.includes("change carry q 6≤1 at lobit"));
const aliasSets=[
 ["cut Ten","reuse591015Ten",I.cut.body,I.references.Ten.body,"P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
 ["history Ten","reuse119119Ten",I.history.body,I.references.Ten.body,"P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
 ["cut Last","reuse591015Last",I.cut.body,I.references.Last.body,"P196.Actual196TwoFourteenOuterLastRows"]
];
for(const[label,alias,s,api,module]of aliasSets){
 c(label+" exact defining module",s.includes("let supplier := `"+module));
 const calls=[...new Set([...s.matchAll(new RegExp(alias+"\\[([A-Za-z_][A-Za-z0-9_]*)\\]","g"))].map(x=>x[1]))];
 for(const n of calls)c(label+" defined private API "+n,new RegExp("^private (?:theorem|def) "+n+"(?:\\s|\\()","m").test(api));
}
for(const n of ["growing_actual_interior_balance","growing_four_frame","actual_width_four_positive","actual_head_one_growing_predecessor","growing_output_bounds"]){
 const exists=Object.values(I.references).some(x=>new RegExp("^(?:private )?theorem "+n+"(?:\\s|\\()","m").test(x.body));
 c("whole public API "+n,exists);
}
for(const[k,v]of Object.entries(I.diagnostics)){
 const actual=new Function(v.code.body)(),saved=JSON.parse(v.result.body);
 c("reproduce own new diagnostic "+k,equal(actual,saved));
 c("diagnostic "+k+" explicit qualification",/no |not |No |None|only/i.test(saved.qualification||""));
}
const lookup=new Function("B",I.lookup.code.body)(I.lookup.source_inputs);
c("existing-tree static lookup reproduction",equal(lookup,JSON.parse(I.lookup.result.body)));
c("all three present no false cut",lookup.rows.length===3&&lookup.rows.every(x=>x.present&&x.value===0));
c("no host/native/source acceptance claim",Object.values(I.scope).every(v=>v===0));
c("full1 plus predicate history counts",hp.targets[0].full_theorem_count===1&&hp.targets[0].predicate_bodies===1);
c("full2 cut counts",cp.targets[0].full_theorem_count===2&&cp.targets[0].predicate_bodies===0);
const lookupModules={tree:"P196.Agent124ForwardInvariant.A124W3Tree",data0:"P196.Agent124ForwardInvariant.A124W3Data000",data1:"P196.Agent124ForwardInvariant.A124W3Data001"};
for(const[k,m]of Object.entries(lookupModules)){
 const x=I.lookup.source_records[k],p0=base.providers[m].source;
 pin("static lookup source "+k,x);
 c("static lookup source bound to original124 "+k,x.body===I.lookup.source_inputs[k]&&x.pin.bytes===p0.bytes&&x.pin.sha256===p0.sha256&&x.pin.git_blob===p0.git_blob);
}
pin("history delta",I.history_delta);
const hd=JSON.parse(I.history_delta.body);
let fw=I.original_history.body;for(const x of hd.changes)fw=fw.replace(x.old,x.new);
let iv=I.history.body;for(const x of [...hd.changes].reverse())iv=iv.replace(x.new,x.old);
c("history forward inverse exact",fw===I.history.body&&iv===I.original_history.body);
pin("prior bound archive",I.prior_bound_archive);
return {schema:"p196.terminal119119.author-check-result.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_AND_METADATA_ONLY":"FAIL_SOURCE_OR_CHECKER",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,lean_parser_runs:0,qualification:"Executed JavaScript source/identity/graph and fresh local-equation checks only. Not a Lean proof or independent peer."};
