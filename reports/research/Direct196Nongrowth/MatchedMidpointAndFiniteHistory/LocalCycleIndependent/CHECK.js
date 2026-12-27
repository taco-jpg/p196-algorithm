function review(I){
"use strict";
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,spine,project};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[],ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);},same=(n,a,b)=>ck(n,JSON.stringify(a)===JSON.stringify(b));
const R=JSON.parse(I.original_reproduction.body),B=I.bodies;
ck("all15 original members",Object.keys(B).length===15);
for(const e of R.files){const p=pin(B[e.name]);same(e.name+" bytes",p.bytes,e.bytes);same(e.name+" SHA256",p.sha256,e.sha256);same(e.name+" Git",p.git_blob,e.git_blob);}
same("original reproduction identity",pin(I.original_reproduction.body).git_blob,I.original_reproduction.git_blob);
same("accepted Foundation identity",pin(I.foundation).git_blob,I.expected_foundation);
ck("exact accepted Foundation uses Std",I.foundation.startsWith("import Std\n"));
const upper=B["GroupThreeUpperNineLocalCycle.lean.txt"],full=B["GroupThreeFullNineLocalCycle.lean.txt"],ua=B["GroupThreeUpperNineLocalCycle.audit.lean.txt"],fa=B["GroupThreeFullNineLocalCycle.audit.lean.txt"];
const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
const compact=P.compact,types=[];
for(const [s,a,mod]of [[upper,ua,"GroupThreeUpperNineLocalCycle"],[full,fa,"GroupThreeFullNineLocalCycle"]]){
 const es=I.endpoints.filter(e=>e.module===mod),examples=[];let at=0;
 while(true){const pos=a.indexOf("example",at);if(pos<0)break;examples.push(P.decl(a,"example",pos));at=pos+7;}
 same("audit count "+mod,examples.length,es.length);
 for(let i=0;i<es.length;i++){const e=es[i],d=P.decl(s,e.name),ad=examples[i];
 same(e.name+" arity",d.names.length,e.arity);same(e.name+" full domain",compact(d.domain),compact(ad.domain));same(e.name+" full result",compact(d.result),compact(ad.result));
 ck(e.name+" source axiom query",s.includes("#print axioms "+e.name));ck(e.name+" audit axiom query",a.includes("#print axioms "+e.name));
 types.push({module:mod,name:e.name,arity:e.arity,domain:d.domain,result:d.result});}
 ck("autoImplicit disabled "+mod,s.includes("set_option autoImplicit false"));
 ck("async disabled "+mod,s.includes("set_option Elab.async false"));
 ck("unchanged heartbeat cap "+mod,s.includes("set_option maxHeartbeats 4000000"));
 ck("unchanged recursion cap "+mod,s.includes("set_option maxRecDepth 100000"));
 for(const token of ["sorry","admit","axiom","unsafe","native_decide","implemented_by","extern"])ck(mod+" excludes "+token,!(new RegExp("\\b"+token+"\\b")).test(clean(s)));
}
same("leaf imports only Std",upper.split("\n").filter(x=>x.startsWith("import ")),["import Std"]);
same("extension imports only exact leaf",full.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle"]);
for(const x of [
"current.lowNext = (current.q + previous.lowNext) / 10",
"previous.reflectedNext = (current.q + current.reflectedNext) / 10",
"(current.q + previous.lowNext) % 10 + (previous.q + previous.reflectedNext) % 10",
"(current.q + previous.lowNext) % 10 + (current.q + current.reflectedNext) % 10"
])ck("port/emission convention "+x,compact(upper).includes(compact(x)));
for(const r of ["x","w","v","s","m"])ck("upper PortStep "+r,upper.includes("PortStep previous."+r+" current."+r));
for(const [r,next,grow]of [["x","w",true],["w","v",false],["v","s",false],["s","m",false]])
 ck("upper emission "+r,compact(upper).includes(compact((grow?"growing":"nongrowing")+"Emission previous."+r+" current."+r+" = current."+next+".q")));
ck("growing M output9",upper.includes("growingEmission previous.m current.m = 9"));
const lower=["k","j","c","b","f","a","e","d"];
for(const r of lower)ck("lower PortStep "+r,full.includes("PortStep previous."+r+" current."+r));
for(let i=0;i<7;i++)ck("lower emission "+lower[i],full.includes((i<4?"nongrowing":"growing")+"Emission previous."+lower[i]+" current."+lower[i]+" = current."+lower[i+1]+".q"));
ck("upper/lower K coupling",compact(full).includes(compact("Step previous.upper current.upper ∧ current.k.q = 9 ∧ DownstreamStep previous current")));
function definition(s,n){const start=s.indexOf("def "+n);if(start<0)throw Error(n);const t=s.slice(start),m=/\n(?:private )?(?:def|theorem|instance|structure) |\n#print |\nend /.exec(t.slice(1));return m?t.slice(0,m.index+1):t;}
function ports(s){return [...s.matchAll(/⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩/g)].map(m=>m.slice(1).map(Number));}
const c=JSON.parse(B["CYCLE_CERTIFICATE.json"]),path=c.path_states.map(v=>Array.from({length:5},(_,i)=>v.slice(3*i,3*i+3))),cycles=Array.from({length:6},(_,i)=>ports(definition(upper,"cycle"+i)));
same("all six cycle definitions",cycles.map(x=>x.flat()),c.cycle_states);
const seed=ports(definition(upper,"seed"));same("literal seed",seed.flat(),c.seed_state);
const middle=ports(definition(upper,"prefixMiddle"));same("all24 middle definitions",middle.flat(),c.path_states.slice(1,-1).flat());
same("25 prefix edges",path.length-1,25);same("six cycle edges",cycles.length,6);
same("six distinct periodic states",new Set(cycles.map(x=>JSON.stringify(x))).size,6);
same("prefix starts seed",path[0],seed);same("prefix ends cycle0",path.at(-1),cycles[0]);
const seven=ports(definition(full,"atSeven")),eight=ports(definition(full,"atEight")),steady=ports(definition(full,"steady")),six=ports(definition(full,"initialSix"));
same("eight downstream7 rows",seven.length,8);same("eight downstream8 rows",eight.length,8);same("eight steady rows",steady.length,8);same("all13 initial rows",six.length,13);
const gi=JSON.parse(B["GRAPH_INPUTS.json"]),gr=JSON.parse(B["GRAPH_REPORT.json"]);
for(const[k,p]of Object.entries(gi.pins))same("retained old dataset "+k,pin(gi.bodies[k]),p);
const old=JSON.parse(gi.bodies.upstream),coupling=JSON.parse(gi.bodies.coupling),oldRow=old.column7.rows[c.seed_trace.old_row];
same("retained seed row443",c.seed_trace.old_row,443);
same("author seed complete row",JSON.parse(B["CHECK_INPUTS.json"]).upstreamSeed,oldRow);
const matches=coupling.canonical_rows.filter(r=>(r.upstream_rows||[]).includes(443)&&r.M6===12&&r.M7===15&&r.Mback8===0);
same("exact matching coupling row count",matches.length,1);const match=matches[0];
const oldSix=["X","W","V","S"].map(r=>[oldRow.six[r+"6"],oldRow.six.low7[r],oldRow.six.back7[r]]).concat([[match.M6,match.Mlow7,match.Mback7]]);
const oldSeven=["X","W","V","S"].map(r=>[oldRow[r+"7"],oldRow.low8[r],oldRow.back8[r]]).concat([[match.M7,match.Mlow8,match.Mback8]]);
same("exact upper col6 from retained row/coupling",six.slice(0,5),oldSix);
same("exact upper col7 from retained row/coupling",seed,oldSeven);
same("downstream K/J/C/B/F7 retained",seven.slice(0,5).map(x=>x[0]),match.KJCBF7);
same("retained K/J/C/B lower8",seven.slice(0,4).map(x=>x[1]),match.KJCBlow8);
same("retained K/J/C/B reflected8",seven.slice(0,4).map(x=>x[2]),match.KJCBback8);
same("partial graph honestly marked",gr.complete,false);same("saved graph state count",gr.states.length,2048);
same("no finite graph upper-bound claim",gr.conditional_first_exit_upper_bound,null);
same("saved prefix edge IDs",c.prefix_edges,gr.positive_cycle.prefix_edges);same("saved cycle edge IDs",c.cycle_edges,gr.positive_cycle.cycle_edges);
for(let i=0;i<c.prefix_edges.length;i++){const e=gr.edges[c.prefix_edges[i]];same("selected graph prefix edge "+i,[gr.states[e[0]],gr.states[e[1]]],[c.path_states[i],c.path_states[i+1]]);}
for(let i=0;i<c.cycle_edges.length;i++){const e=gr.edges[c.cycle_edges[i]];same("selected graph cycle edge "+i,[gr.states[e[0]],gr.states[e[1]]],[c.cycle_states[i],c.cycle_states[(i+1)%6]]);}
const rowNames=["X","W","V","S","M","K","J","C","B","F","A","E","D"],grows=new Set([0,4,9,10,11]);
const bounded=a=>a.every(Number.isInteger)&&a[0]>=0&&a[0]<=18&&[0,1].includes(a[1])&&[0,1].includes(a[2]);
const rem10=n=>n>=10?n-10:n;
const transitions=[],transitionKeys=new Set();
function edge(label,previous,current){
 transitionKeys.add(JSON.stringify([previous,current]));
 const data=[];
 for(let r=0;r<13;r++){
  const a=previous[r],b=current[r],left=b[0]+a[1],right=b[0]+b[2];
  const portOk=bounded(a)&&bounded(b)&&10*b[1]<=left&&left<=10*b[1]+9&&10*a[2]<=right&&right<=10*a[2]+9;
  const emitted=left-10*b[1]+(grows.has(r)?rem10(a[0]+a[2]):right-10*a[2]);
  const emitOk=r===12||emitted===current[r+1][0];
  ck(label+" actual row "+rowNames[r],portOk&&emitOk);
  data.push({row:rowNames[r],low_sum:left,reflected_sum:right,outgoing_low:b[1],incoming_reflected:a[2],emitted:r===12?null:emitted});
 }
 ck(label+" K stays9",current[5][0]===9);
 transitions.push({label,rows:data});
}
const fullPath=path.map((v,i)=>v.concat(i===0?seven:i===1?eight:steady));
edge("initial6-to7",six,fullPath[0]);
for(let i=0;i<path.length-1;i++)edge("prefix"+i,fullPath[i],fullPath[i+1]);
for(let i=0;i<6;i++)edge("cycle"+i,cycles[i].concat(steady),cycles[(i+1)%6].concat(steady));
same("exact32 finite transition occurrences",transitions.length,32);
same("27 unique full-state transitions",transitionKeys.size,27);
same("complete416 row obligations",transitions.reduce((a,x)=>a+x.rows.length,0),416);
same("current coefficients 6/7/8/steady",[six[12][0],seven[7][0],eight[7][0],steady[7][0]],[1,8,15,18]);
same("steady K/J/C/B/F",[...steady.slice(0,5)].map(x=>x[0]),[9,9,9,9,9]);same("steady A/E/D",steady.slice(5).map(x=>x[0]),[18,18,18]);
const proofChecks=[
["finite prepend zero and successor",upper.includes("| zero => simpa only [hZero] using hStep")&&upper.includes("| succ n => exact hRun n")],
["chain induction generalizes only start",upper.includes("induction middle generalizing start with")],
["chain cons consumes both Bool clauses",upper.includes("Bool.and_eq_true.mp hChain")&&upper.includes("(ih next hs.2)")],
["periodic residue bound",upper.includes("n % 6 < 6")&&upper.includes("Nat.mod_lt n (by decide)")],
["periodic successor formula",upper.includes("(n+1) % 6 = (n % 6+1) % 6")],
["all six cycle projections",["hCycle.1","hCycle.2.1","hCycle.2.2.1","hCycle.2.2.2.1","hCycle.2.2.2.2.1","hCycle.2.2.2.2.2"].every(x=>upper.includes("using "+x))],
["constructive periodic witness",upper.includes("⟨periodic, rfl, periodic_step⟩")],
["whole prefix prepended",upper.includes("chain_to_run seed cycle0 prefixMiddle seed_path_valid hCycle")],
["arbitrary length restricts same run",upper.includes("⟨run,hZero,fun i _ => hRun i⟩")],
["uniform lift three temporal cases",full.includes("| zero =>")&&full.includes("| succ n =>")&&definition(full,"liftAt").includes("| _+2, upper => steady upper")],
["uniform lower clauses independent of upper",!definition(full,"DownstreamStep").includes(".upper")],
["steady D bound in infinite lift",full.includes("(∀ n, 2 ≤ n → (run n).d.q = 18)")],
["full seed6 prepends exact checked edge",full.includes("simpa only [hZero] using full_seed6_to_seed7")],
["no finite or actual domain asserted",!/\b(Canonical|Admissible|orbit)\b/.test(clean(upper)+clean(full))]
];
for(const[n,p]of proofChecks)ck(n,p);
for(let r=0;r<6;r++)same("period successor residue "+r,(r+1)%6,r===5?0:r+1);
const built=new Function("input",B["SOURCE_BUILDER.js"])(JSON.parse(B["SOURCE_INPUTS.json"]));
same("deterministic upper source assembly",built.source,upper);same("deterministic upper audit assembly",built.audit,ua);
const oldAuthor=JSON.parse(B["AUTHOR_REPORT.json"]);same("bound author144",oldAuthor.passed,144);same("bound author8 findings",oldAuthor.findings.length,8);
const sourcePins={upper:pin(upper),upper_audit:pin(ua),full:pin(full),full_audit:pin(fa)};
return{schema:"p196-independent-local-cycle-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",checks_passed:checks.length,findings_count:I.findings.length,checks,findings:I.findings,source_pins:sourcePins,full_types:types,finite_certificate:{seed_trace:c.seed_trace,prefix_edges:25,cycle_edges:6,initial_edge:1,checked_transition_occurrences:32,unique_full_state_transitions:transitionKeys.size,row_obligations:416,cycle_period:6,upper_seed:seed,full_initial:six,lower7:seven,lower8:eight,steady_lower:steady},linear_edge_checks:transitions,scope:{local_infinite_run:true,all_thirteen_local_rows:true,finite_symmetric_realization:false,actual196_occurrence:false,p196_return_cycle:false,graph_complete:false},reused_history:{author_checks:144,author_findings:8,upstream_rows:old.column7.rows.length,coupling_rows:coupling.canonical_rows.length},execution:{partial_graph_reruns:0,old_census_reruns:0,selected_certificate_only:true,source_builder_replays:1,native_runs:0,host_executions:0,provider_original_acquisitions:0,ref_mutations:0},original_members:R.files,reviewer_history:I.reviewer_history};
}
