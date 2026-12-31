return function review(B) {
"use strict";
const H = new Function(B.hash_helper)(), checks=[], details={};
const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinOK=(text,pin)=>{const a=H.pin(text);return ["bytes","sha256","git_blob"].every(k=>a[k]===pin[k]);};
function clean(s){let out="",i=0,depth=0,quoted=false;while(i<s.length){
 if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
 if(!quoted&&s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;continue;}
 if(!quoted&&s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
 if(s[i]==='"'&&(i===0||s[i-1]!=="\\"))quoted=!quoted;out+=s[i++];}
 if(depth)throw Error("Unclosed comment");return out;}
const norm=s=>clean(s).replace(/\s+/g,"");
const imports=s=>[...clean(s).matchAll(/^import[ \t]+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const pubs=s=>[...clean(s).matchAll(/^(theorem|def)[ \t]+([A-Za-z0-9_']+)\b/gm)].map(m=>({kind:m[1],name:m[2],start:m.index}));
const decl=(s,name)=>{const t=clean(s),a=pubs(s).find(x=>x.name===name);if(!a)throw Error("Missing declaration "+name);const end=t.indexOf(":=",a.start);return{header:t.slice(a.start,end),bodyStart:end+2};};
const prints=s=>[...clean(s).matchAll(/^#print axioms[ \t]+([A-Za-z0-9_.']+)/gm)].map(m=>m[1]);
const examples=s=>{const t=clean(s),starts=[...t.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((start,i)=>{let e=i+1<starts.length?starts[i+1]:t.length;const h=t.indexOf("\n#print",start);if(h>=0&&h<e)e=h;const v=t.slice(start,e),sep=v.indexOf(":=");if(sep<0)throw Error("Missing example body");return{header:v.slice(7,sep),body:v.slice(sep+2).trim(),whole:v};});};
const map=JSON.parse(B.map),A=JSON.parse(B.author_inputs),D=JSON.parse(B.companion),P=JSON.parse(B.plan),PP=JSON.parse(B.pending_plan),GP=JSON.parse(D.parent_plan_text);
const sourceByModule={...D.provider_sources,...Object.fromEntries(P.targets.map((r,i)=>[r.module,i===0?B.ng_source:B.g_source])),[Object.keys(P.pending_providers)[0]]:B.pending_source};
for(const [k,want]of Object.entries({map:"968f21e95dc1f7b1490226f07f2da804acab58bd",ng_source:"97315b90e398fc5283ee252d0aa9b887a943dcbf",g_source:"897a510c5b517658cfaffda22cda427511ed63de",ng_audit:"4adf28f76903dee9150548745290d439c00c2fd2",g_audit:"eb217751328a48291c9b51fa9e7c3dac698e66b1",plan:"15e60bf0521523be5664b306d35651ff89e3656c",pending_source:"d6b4c5ff41b3e82bd723c8e3fa3111b0ed6d31ea",pending_plan:"7534cda13dcf763ffff0080199602c4fc7741f2b",companion:"80effdab3f974b48a25b2ebcb4b73bf6922b77de",author_inputs:"fe9e5d2107c0dd0bde266db5729d042e359f087d",hash_helper:"7d7b238906d71611d127b26f82e32e94647fed9b"}))add("fixed."+k,H.pin(B[k]).git_blob===want,H.pin(B[k]));
for(const key of ["ng_source","g_source","ng_audit","g_audit","plan"]){const p=H.pin(B[key]);add("packet.member."+key,map.files.some(r=>["bytes","sha256","git_blob"].every(k=>r[k]===p[k])));}
add("input.selected_sources",A.sources.nongrowing===B.ng_source&&A.sources.growing===B.g_source);
add("input.selected_audits",A.audits.nongrowing===B.ng_audit&&A.audits.growing===B.g_audit);
add("input.selected_plan",A.plan_text===B.plan&&pinOK(B.plan,A.plan_pin));
add("input.pending_source",A.pending_parent_source===B.pending_source&&D.source===B.pending_source);
add("input.pending_plan",A.pending_parent_plan_text===B.pending_plan&&D.selected_plan_text===B.pending_plan);
add("input.literal_parent",pinOK(B.pending_plan,P.literal_parent_plan)&&pinOK(D.parent_plan_text,D.parent_plan_pin));
add("scope.counts",P.accepted_provider_count===136&&P.pending_provider_count===1&&P.target_count===2&&P.node_count===139&&P.project_import_edges===210);
add("scope.original_qualification",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
const providers=Object.keys(P.providers),parentProviders=Object.keys(PP.providers),sourceProviders=Object.keys(D.provider_sources);
add("providers.exact_set",same(providers.slice().sort(),parentProviders.slice().sort())&&same(providers.slice().sort(),sourceProviders.slice().sort()));
for(const m of providers){const r=P.providers[m],src=D.provider_sources[m];
 add("provider.literal_parent."+m,same(r,PP.providers[m]));
 add("provider.literal_grandparent."+m,same(r,GP.providers[m]));
 add("provider.source_bytes."+m,pinOK(src,r.source));
 add("provider.actual_imports."+m,same(imports(src),r.imports));
 add("provider.graph."+m,same(imports(src),P.graph[m]));
 add("provider.authority_preserved."+m,r.source&&r.object&&typeof r.object.sha256==="string"&&same(r,PP.providers[m]));}
const pendingModule=Object.keys(P.pending_providers)[0],pending=P.pending_providers[pendingModule];
add("pending.single_named_supplier",pendingModule==="P196.Direct196Overflow.BFourNineFifteenFiveSixteenImpossible");
add("pending.frozen_row_source",pinOK(B.pending_source,pending.source)&&pinOK(A.pending_parent_audit,pending.audit));
add("pending.frozen_row_plan",pinOK(B.pending_plan,pending.dependency_plan));
add("pending.original_status",pending.status==="SOURCE_ONLY_UNCOMPILED"&&!pending.object&&!pending.accepted);
add("pending.imports",same(imports(B.pending_source),pending.imports)&&same(imports(B.pending_source),P.graph[pendingModule]));
add("pending.original_target_contract",["module","imports","source","audit","theorem_endpoints","definition_endpoints","full_theorem_count","definition_count","status"].every(k=>same(pending[k],PP.targets[0][k])));
const all=Object.keys(P.graph),known=new Set(all),standard=new Set(),incomingEdges=[];
for(const m of all){add("graph.source_available."+m,typeof sourceByModule[m]==="string");
 if(typeof sourceByModule[m]==="string")add("graph.actual_import_list."+m,same(imports(sourceByModule[m]),P.graph[m]));
 for(const q of P.graph[m])if(q.startsWith("P196.")){incomingEdges.push([m,q]);add("graph.closed_edge."+m+"->"+q,known.has(q));}else standard.add(q);}
add("graph.total_and_external_roots",all.length===139&&incomingEdges.length===210&&same([...standard].sort(),["Lean","Std"])&&same(P.standard_roots.slice().sort(),["Lean","Std"]));
const position=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
add("graph.unique_topological_inventory",new Set(P.topological_order).size===139&&same(P.topological_order.slice().sort(),all.slice().sort()));
add("graph.topological_order",incomingEdges.every(([m,d])=>position[d]<position[m]));
function closure(m){const seen=new Set();function walk(x){if(seen.has(x))return;seen.add(x);for(const q of P.graph[x])if(known.has(q))walk(q);}walk(m);return [...seen].sort();}
P.targets.forEach((r,i)=>{const src=i===0?B.ng_source:B.g_source,audit=i===0?B.ng_audit:B.g_audit,actual=pubs(src),ex=examples(audit);
 add("target.pins."+r.module,pinOK(src,r.source)&&pinOK(audit,r.audit));
 add("target.imports."+r.module,same(imports(src),r.imports)&&same(imports(src),P.graph[r.module]));
 add("target.audit_import."+r.module,same(imports(audit),[r.module]));
 add("target.frozen_uncompiled."+r.module,r.status==="SOURCE_ONLY_UNCOMPILED"&&!r.object);
 const ns=r.module.replace(/^P196\./,"");
 add("target.public_theorems."+r.module,same(actual.filter(x=>x.kind==="theorem").map(x=>ns+"."+x.name),r.theorem_endpoints));
 add("target.public_definitions."+r.module,same(actual.filter(x=>x.kind==="def").map(x=>ns+"."+x.name),r.definition_endpoints));
 add("target.public_counts."+r.module,r.full_theorem_count===(i===0?3:1)&&r.definition_count===(i===0?0:1)&&ex.length===(i===0?3:2));
 add("target.source_queries."+r.module,same(prints(src),[...r.theorem_endpoints,...r.definition_endpoints]));
 add("target.audit_queries."+r.module,same(prints(audit),[...r.theorem_endpoints,...r.definition_endpoints]));
 add("target.minimal_reachability."+r.module,closure(r.module).length===P.closure_per_target[r.module]&&closure(r.module).length===(i===0?138:139));
 for(const [j,end]of r.theorem_endpoints.entries()){const name=end.split(".").pop(),header=decl(src,name).header.replace(new RegExp("^theorem\\s+"+name+"\\b"),"");
 const auditHeader=ex[j].header.replace(new RegExp("_root_\\."+ns.replace(/\./g,"\\.")+"\\.","g"),"");
 add("audit.complete_type."+end,norm(header)===norm(auditHeader),{source_type:header.trim(),audit_type:ex[j].header.trim()});
 const args=i===0?(j===2?" t L d room can zero head":" t L d room can head"):" t n d room can head";
 add("audit.exact_application."+end,norm(ex[j].body)===norm("_root_."+end+args));}
 for(const [label,text]of [["source",src],["audit",audit]]){add("safety.explicit_options."+i+"."+label,text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false"));
 add("safety.no_unchecked_proof_escape."+i+"."+label,!/\b(sorry|admit|native_decide|unsafe|axiom|by_contra|implemented_by|extern)\b/.test(clean(text).replace(/^#print axioms.*$/gm,"")));}});
const GS=clean(B.g_source),GD=decl(B.g_source,"FourNineFifteenFiveElevenEarlierAt"),ge=examples(B.g_audit)[1];
const sourceBody=GS.slice(GD.bodyStart,GS.indexOf("\ntheorem previous_four_nine_fifteen_five_eleven",GD.bodyStart)).trim(),auditBody=ge.header.slice(ge.header.indexOf("=")+1).trim();
add("audit.complete_predicate_body",auditBody.startsWith("(")&&auditBody.endsWith(")")&&norm(sourceBody)===norm(auditBody.slice(1,-1)));
add("audit.predicate_rfl",ge.body==="rfl");
add("audit.predicate_signature",norm(GD.header.replace(/^def\s+FourNineFifteenFiveElevenEarlierAt/,""))===norm("(t n : Nat) (d : Nat → Nat) : Prop"));
add("audit.predicate_header_application",norm(ge.header.slice(0,ge.header.indexOf("=")))===norm("(t n : Nat) (d : Nat → Nat) : _root_.Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt t n d"));
details.public_predicate={conjuncts:sourceBody.split("∧").length,whole_body_pin:H.pin(sourceBody),theorem_count:4,predicate_count:1};
add("history.exact_original_row",sourceBody.includes("Canonical (orbit 196 t) d n")&&sourceBody.includes("wordPrefix (columnSum d n) 5=[4,9,15,5,11]"));
add("history.same_witness_quantifiers",sourceBody.includes("∃ (r : Nat → Nat) (R u f : Nat),")&&sourceBody.includes("Canonical (orbit 196 (t-1)) r R")&&sourceBody.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
add("history.own_width_and_clock",["10≤n ∧ 4≤t","9≤R ∧ R+1=n ∧ 3≤t-1"].every(t=>sourceBody.includes(t)));
add("history.true_terminal_and_sixth",sourceBody.includes("carry (columnSum r R) (R-5)=f")&&sourceBody.includes("SevenColumn.carry (5+9*u) f=u")&&sourceBody.includes("(columnSum r R 5+u)%10+(5+9*u+f)%10"));
add("history.free_bits_with_only_corner_restrictions",sourceBody.includes("u<2 ∧ f<2")&&sourceBody.includes("(R=9 → u=1 ∧ f=1) ∧ (R=10 → f=u)"));
add("history.raw_relation_retained",norm(sourceBody).includes(norm("SevenColumn.OverflowTail [9,15,5,11] (segment (columnSum r R) 1 4) 13 1 1")));
const hardMacro={"reuse49151Previous":["P196.Direct196Overflow.BFourNineFifteenFiveSixteenImpossible","Direct196Overflow.BFourNineFifteenFiveSixteenImpossible"],"reuse49151Ten":["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],"reuse49151Nine":["P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"],"reuse49151ReturnTen":["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],"reuse49151ReturnNine":["P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"]};
const combined=B.ng_source+"\n"+B.g_source;
for(const [macro,[m,ns]]of Object.entries(hardMacro)){const start=combined.indexOf('macro "'+macro+'["'),end=combined.indexOf("\n\n",start),block=combined.slice(start,end);
 add("macro.official_private_name."+macro,start>=0&&block.includes("let supplier := "+String.fromCharCode(96)+m)&&block.includes("let space := "+String.fromCharCode(96)+ns)&&block.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 const uses=[...clean(combined).matchAll(new RegExp("\\b"+macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);
 for(const name of new Set(uses))add("macro.exact_defining_declaration."+macro+"."+name,new RegExp("^private (?:theorem|def) "+name+"\\b","m").test(sourceByModule[m])&&A.api_declarations.some(x=>x.module===m&&x.namespace===ns&&x.name===name&&x.private));}
for(const row of A.api_declarations){const body=sourceByModule[row.module];
 add("api.whole_source_pin."+row.module+"."+row.name,typeof body==="string"&&pinOK(body,row.source));
 add("api.exact_declaration_slice."+row.module+"."+row.name,typeof body==="string"&&body.slice(row.start,row.end)===row.text&&pinOK(row.text,row.declaration_pin));
 add("api.namespace_exists."+row.module+"."+row.name,typeof body==="string"&&clean(body).includes("namespace "+row.namespace));}
const scalarRevision=JSON.parse(B.scalar_revision),initial=B.g_source.replace(scalarRevision.new_block,scalarRevision.old_block);
add("author_revision.selected_identity",pinOK(B.g_source,scalarRevision.selected_source));
add("author_revision.exact_inverse",B.g_source.split(scalarRevision.new_block).length===2&&pinOK(initial,scalarRevision.original_source)&&initial.replace(scalarRevision.old_block,scalarRevision.new_block)===B.g_source);
add("author_revision.complete_public_suffix",initial.slice(initial.indexOf("\ndef FourNineFifteenFiveElevenEarlierAt"))===B.g_source.slice(B.g_source.indexOf("\ndef FourNineFifteenFiveElevenEarlierAt"))&&pinOK(B.g_audit,scalarRevision.audit_unchanged));

const div=(x,y)=>Math.floor(x/y),carry=(x,b)=>div(x+b,10),low=(x,b)=>(x+b)%10;
function ngRows(out){let rows=[{q:[],l:[],h:[],lo:0,hi:0}];for(const y of out){const next=[];
 for(const row of rows)for(let x=0;x<=18;x++)for(let b=0;b<2;b++){const a=carry(x,row.lo);
 if(a<2&&row.hi===carry(x,b)&&y===low(x,row.lo)+low(x,b))next.push({q:[...row.q,x],l:[...row.l,a],h:[...row.h,b],lo:a,hi:b});}rows=next;}
 return rows.map(({q,l,h})=>({q,l,h}));}
function gRows(out){const rows=[];function walk(i,q,l,h,prev,lo,hi){
 if(i===out.length){for(let f=0;f<2;f++)if(carry(prev,f)===hi)rows.push({q,l,h:[...h,f]});return;}
 for(let x=0;x<=18;x++)for(let z=0;z<2;z++)if(carry(prev,z)===hi&&out[i]===low(x,lo)+low(prev,z))
 walk(i+1,[...q,x],[...l,carry(x,lo)],[...h,z],x,carry(x,lo),z);}
 for(let q0=1;q0<=18;q0++)if(1+low(q0,0)===out[0])walk(1,[q0],[carry(q0,0)],[],q0,carry(q0,0),1);return rows;}
const n1=ngRows([4,9,15,5,11]),n2=ngRows([2,4,17,12,5]),g=gRows([4,9,15,5,11]),terminal=gRows([1,2,8,16,2]);
details.original_equations={ng_4915511:n1,ng_2417125:n2,g_4915511:g,g_128162:terminal};
add("arithmetic.first_ng_unique",same(n1,[{q:[2,4,17,12,5],l:[0,0,1,1,0],h:[0,1,1,0,0]}]));
add("arithmetic.second_ng_unique",same(n2,[{q:[1,2,8,16,2],l:[0,0,0,1,0],h:[0,0,1,0,0]}]));
add("arithmetic.terminal_g_contradiction",terminal.length===0);
const expectedG=[];for(let u=0;u<2;u++)for(let f=0;f<2;f++)expectedG.push({q:[13,5,9,15,5+9*u],l:[1,0,0,1,u],h:[0,1,1,u,f]});
const sorted=x=>x.map(v=>JSON.stringify(v)).sort();
add("arithmetic.all_four_g_profiles",same(sorted(g),sorted(expectedG)),{count:g.length});
const finalCells=[];let finalTested=0;for(let D=0;D<=18;D++)for(let u=0;u<2;u++)for(let f=0;f<2;f++){finalTested++;
 if(u===carry(D,f)&&11===low(D,1)+low(15,u))finalCells.push({D,u,f,low:carry(D,1)});}
add("arithmetic.new_final_scalar",finalTested===76&&finalCells.length===4&&finalCells.every(x=>x.D===5+9*x.u&&x.low===x.u&&carry(5+9*x.u,x.f)===x.u));
details.original_equations.final_scalar={tested:finalTested,satisfying:finalCells};
let pendingTested=0,pendingCounter=[];for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let a=0;a<=18;a++){pendingTested++;
 if(carry(a,r)===z&&16===low(a,p)+low(7+9*p,z)&&low(a,r)<=3)pendingCounter.push({p,z,r,a});}
add("arithmetic.pending_scalar_application",pendingTested===152&&pendingCounter.length===0);
const physical=[];
for(let R=5;R<=11;R++)for(let u=0;u<2;u++){const q=Array(R).fill(null),head=[13,5,9,15,5+9*u];let ok=true;
 for(let i=0;i<5;i++)for(const j of [i,R-1-i]){if(q[j]!==null&&q[j]!==head[i])ok=false;q[j]=head[i];}if(!ok)continue;
 const free=q.map((v,i)=>v===null?i:-1).filter(i=>i>=0);
 function fill(k){if(k<free.length){for(let v=0;v<=18;v+=2){q[free[k]]=v;fill(k+1);}return;}
 if(R%2===1&&q[(R-1)/2]%2!==0)return;
 const c=[0];for(let i=0;i<R;i++)c.push(carry(q[i],c[i]));if(c[R]!==1)return;
 const ds=q.map((v,i)=>low(v,c[i]));ds.push(1);
 const y=ds.map((v,i)=>v+ds[R-i]),f=c[R-5];if(!same(y.slice(0,5),[4,9,15,5,11]))return;
 physical.push({R,u,f,q:q.slice(),c,y});}fill(0);}
details.width_examples=physical;
for(let R=5;R<=8;R++)add("width.no_physical_profile."+R,!physical.some(x=>x.R===R));
const w9=physical.filter(x=>x.R===9),w10=physical.filter(x=>x.R===10),w11=physical.filter(x=>x.R===11);
add("width.nine_corner",w9.length===1&&w9.every(x=>x.u===1&&x.f===1));
add("width.ten_corner",w10.length===2&&w10.every(x=>x.f===x.u));
add("width.eleven_retains_all_bits",w11.length===20&&new Set(w11.map(x=>x.u+","+x.f)).size===4);
for(const [i,x]of physical.entries()){const{R,u,f,q,c,y}=x,lo=[1,0,0,1,u],far=[0,1,1,u,f],delays=[3,6,0,5+u,low(5+9*u,f)];
 add("physical.ten_ports."+i,lo.every((v,j)=>c[j+1]===v)&&far.every((v,j)=>c[R-j-1]===v));
 add("physical.five_cuts."+i,delays.every((v,j)=>low(q[R-j-1],c[R-j-1])===v));
 add("physical.terminal_and_sixth."+i,carry(5+9*u,f)===u&&y[5]===low(q[5],u)+low(5+9*u,f));}
details.counts={accepted_providers:136,pending_suppliers:1,new_targets:2,nodes:139,project_edges:210,full_theorems:4,predicate_bodies:1,api_declarations:A.api_declarations.length,physical_examples:physical.length};
const failures=checks.filter(x=>!x.pass);
return{schema:"p196.residual100.independent_source_api_review.v1",status:failures.length?"REVIEW_FINDINGS":"PASS_SOURCE_API_REVIEW_NATIVE_PENDING",
reviewer:"lean_environment",candidate_author:"issue_frontier",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,unresolved_findings:failures,results:checks,details,
qualification:"Whole selected source/API/static arithmetic review only. Original source-only parent and inherited acceptance records retained. No elaboration, native action, proof replay, object acquisition, provider restoration or runtime action.",
native_actions:0,accepted_proof_replays:0,object_reads:0,provider_restorations:0,source_edits:0};
};