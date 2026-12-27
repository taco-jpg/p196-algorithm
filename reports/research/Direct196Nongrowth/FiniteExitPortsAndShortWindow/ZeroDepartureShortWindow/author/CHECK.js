"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.parser+";return{decl,compact,prop,spine,project};")();
const checks=[];function ck(n,p,d=null){checks.push({name:n,pass:!!p,detail:d});if(!p)throw Error(n);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,s]of Object.entries(input.bodies))ck("complete body "+k,same(pin(s),input.pins[k]));
const source=input.construction.parts.join("\n")+"\n"+input.construction.header+" := "+input.construction.body+"\n#print axioms "+input.endpoint+"\nend "+input.namespace+"\n";
ck("whole source assembly",source===input.bodies.source);
ck("whole source pin",same(pin(source),input.expected_source));
const d=P.decl(source,input.endpoint);
ck("full public arity",d.names.length===71,d.names);
ck("public arguments literal",same(d.names,input.arguments));
const audit="import "+input.module+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen "+input.namespace+"\n\nexample\n    "+d.domain+" :\n    "+d.result+" := by\n  exact "+input.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+input.endpoint+"\n";
ck("whole expanded audit assembly",audit===input.bodies.audit);
ck("whole audit pin",same(pin(audit),input.expected_audit));
const ad=P.decl(audit.replace("\nexample\n","\ntheorem imported_audit\n"),"imported_audit");
ck("audit entire domain",P.compact(ad.domain)===P.compact(d.domain));
ck("audit entire conclusion",P.compact(ad.result)===P.compact(d.result));
function balanced(s){
 s=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)){if(stack.pop()!==pairs[c])return false;}}
 return stack.length===0;
}
ck("balanced complete source",balanced(source));ck("balanced complete audit",balanced(audit));
ck("one public theorem",source.match(/^theorem /gm).length===1);
ck("no holes or custom axioms",!/(^|\s)(sorry|admit|axiom|unsafe)\b|native_decide/.test(source));
ck("no broad simp or resource change",!source.includes("simp_all")&&!source.includes("maxHeartbeats 0")&&!source.includes("maxRecDepth 0"));
const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);ck("literal minimal imports",same(imports,input.imports));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("fixed option "+option,source.includes("set_option "+option));
function span(s,n){
 const i=s.indexOf("private theorem "+n);if(i<0)throw Error("helper "+n);
 const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));
 return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";
}
for(const n of ["incoming_a_base","growth_identity"])ck("accepted Fourteen helper literal "+n,span(source,n)===span(input.bodies.fourteen,n));
ck("reviewed complete-offset helper literal",span(source,"incoming_a_complete")===span(input.bodies.bounded_incoming,"incoming_a_complete"));
const defA=input.bodies.bounded_incoming.indexOf("def IncomingBaseCases"),defB=input.bodies.bounded_incoming.indexOf("\nprivate theorem ",defA);
const defBody=input.bodies.bounded_incoming.slice(defA,defB).trimEnd()+"\n";
ck("all opposite-nine boundaries retained",source.includes(defBody));
for(const n of ["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit"])ck("reviewed zero-block helper literal "+n,span(source,n)===span(input.bodies.future,n));
const old=P.decl(input.bodies.future,"physical_zero_zero_future_frame");
ck("old48 domain retained with explicit stronger retained room",d.domain.startsWith(old.domain.replace("(hRoom : 8 < N)","(hRoom : 13 ≤ N)")));
ck("whole old future result retained first",P.compact(P.spine(P.prop(d.result))[0].raw)===P.compact(old.result));
ck("exact48 argument call",source.includes("OlderThirdZeroDepartureNineBlock.physical_zero_zero_future_frame "+old.names.map(x=>x==="hRoom"?"(by omega)":x).join(" ")));
const base=P.decl(input.bodies.future,"physical_zero_zero_nine_block"),fields=P.spine(P.prop(base.result));
ck("old32 complete result field count",fields.length===32);
for(const[n,[i,t]]of Object.entries(input.construction.projections)){
 ck("typed original field "+n,P.compact(fields[i].raw)===P.compact(t),{index:i,type:t});
 const projection="hBase"+".2".repeat(i)+(i===31?"":".1");
 ck("exact original field projection "+n,source.includes("have "+n+" : "+t+" := "+projection));
}
const priorExit=P.decl(input.bodies.first_exit,"physical_first_nonzero_after_zero_pair");
const expectExit=priorExit.result.replace(/^∃ j, /,"∃ q, q≤10 ∧ ").replace(/\bj\b/g,"q").replace(/\bP\b/g,"(N+1)");
const goalParts=P.spine(P.prop(d.result));ck("complete conclusion structure",goalParts.length===5);
ck("whole first-exit result retained plus bound",P.compact(goalParts[4].raw)===P.compact(expectExit));
ck("room supplier exact9 call",source.includes("m N g hm hRoom hM5 hM6 hM7 hM8"));
ck("first-exit supplier exact12 call",source.includes("b f (N+1) hb hf hBZero hBF (by omega) hB7 hF6 hF7 hF8"));
ck("no future-zero or nine domain assumption",!/(?:f 9|f 10|f 11|b 9|b 10)/.test(d.domain));
ck("free reflected M-six not fixed",!d.domain.includes("backCarry m N 6"));
ck("source no finite graph certificate",!source.includes("1040")&&!source.includes("1200")&&!source.includes("graph")||source.includes("graph is diagnostic"));
ck("terminal does not constrain next B",/private theorem terminal_no_successor[\s\S]*?\(hp : Terminal p\) \(h : WindowStep p q\) : False/.test(source));
ck("actual room explicitly derived before windows",source.indexOf("have hWidth :=")<source.indexOf("let R :=")&&source.includes("let p11 := R 11"));
ck("actual index growth uses exact previous column",source.includes("q (i+1)+carry q (i+1)+q i+backCarry q L (i+1)"));
for(const f of ["column_equation","back_column_equation","folded_carry_transition","next_column_overflow_interior","carry_bounded"])ck("Foundation declaration "+f,new RegExp("(?:theorem|def) "+f+"\\b").test(input.bodies.foundation));
const cells=[];for(let q=0;q<=18;q++)for(let l=0;l<=1;l++)for(let v=0;v<=1;v++){const u=Math.floor((q+l)/10),b=Math.floor((q+v)/10);cells.push({q,l,b,u,v});}
const ng=a=>2*a.q+a.l+a.v-10*(a.u+a.b),matched=(a,n)=>a.q===n+9*a.b&&a.u===a.b;
let primitive=0;
for(const a of cells){
 const n=ng(a);ck("cell primitive "+primitive++,n>=0&&n<=18&&a.u<=1&&a.b<=1);
 if(a.l===0&&a.b===0)ck("NG00 identity "+primitive,a.q<=9&&a.u===0&&n===2*a.q+a.v);
 if(a.l===1&&a.b===1)ck("NG11 identity "+primitive,a.q>=9&&a.u===1&&n+19===2*a.q+a.v);
 if(a.l===0&&a.b===1)ck("NG01 alternatives "+primitive,(a.q===9&&a.u===0&&a.v===1&&n===9)||(a.q>=10&&a.u===1&&n+20===2*a.q+a.v));
 if(a.l===1&&a.b===0)ck("NG10 alternatives "+primitive,(a.q===9&&a.u===1&&a.v===0&&n===9)||(a.q<=8&&a.u===0&&n===2*a.q+1+a.v));
 for(let c=1;c<=8;c++)if(a.q+a.b===c+10*a.u)ck("regular copied offset "+primitive+":"+c,matched(a,c));
 if(a.q+a.b===9+10*a.u)ck("offset9 retains both families "+primitive,matched(a,9));
 if(a.q+a.b===10+10*a.u)ck("offset10 opposite-nine "+primitive,a.q===9&&a.b===1&&a.u===0);
}
const corners=[
 {name:"000111",cuts:[[0,1],[0,1],[0,1]],ok:(k,j,c)=>[[9,9,9],[14,9,9],[17,14,9],[18,17,14]].some(z=>z[0]===k.q&&z[1]===j.q&&z[2]===c.q)},
 {name:"111101",cuts:[[1,1],[1,0],[1,1]],ok:(k,j,c)=>k.q===12&&j.q===6&&c.q===14&&k.u===1&&k.v===1&&j.u===0&&j.v===1&&c.u===1&&c.v===0},
 {name:"100111",cuts:[[1,1],[0,1],[0,1]],ok:(k,j,c)=>[[14,9,9],[16,14,9],[18,17,14]].some(z=>z[0]===k.q&&z[1]===j.q&&z[2]===c.q)},
 {name:"110011",cuts:[[1,0],[1,1],[0,1]],ok:(k,j,c)=>k.q<=7}
];
const cornerCounts={};
for(const z of corners){let count=0;const lists=z.cuts.map(([l,b])=>cells.filter(a=>a.l===l&&a.b===b));
 for(const k of lists[0])for(const j of lists[1])if(ng(k)===j.q)for(const c of lists[2])if(ng(j)===c.q&&ng(c)===9){count++;ck("corner "+z.name+" "+count,z.ok(k,j,c));}cornerCounts[z.name]=count;
}
const D=JSON.parse(input.bodies.core_points);
ck("saved projected counts only",D.seeds.length===12&&D.first_edges.length===35&&D.second_edges.length===40&&D.terminals.length===30);
function row(s,r,previous){const q=s[3*r],u=s[3*r+1],v=s[3*r+2];const l=previous?previous[3*r+1]:[0,1].find(l=>Math.floor((q+l)/10)===u);return{q,l,b:Math.floor((q+v)/10),u,v};}
function window(s,p){const a=Array.from({length:8},(_,r)=>row(s,r,p));return{x:a[0],w:a[1],v:a[2],s:a[3],m:a[4],k:a[5],j:a[6],c:a[7],b:s[24]};}
const good=a=>cells.some(c=>same(c,a));
function firstCore(z){return(z.k.q===18&&z.j.q===17&&z.c.q===14&&matched(z.m,9))||
 (z.w.q===12&&z.v.q===6&&z.s.q===12&&z.m.q===5&&z.k.q===14&&z.j.q===9&&z.c.q===9&&matched(z.x,9))||
 (z.w.q===12&&z.v.q===5&&z.s.q===10&&z.m.q===0&&z.k.q===9&&z.j.q===9&&z.c.q===9&&matched(z.x,9))||
 (z.w.q===13&&z.v.q===7&&z.s.q===14&&z.m.q===8&&z.k.q===17&&z.j.q===14&&z.c.q===9)||
 (z.w.q===14&&z.v.q===10&&z.s.q===0&&z.m.q===0&&z.k.q===9&&z.j.q===9&&z.c.q===9&&z.x.q===9&&z.x.b===1&&z.x.u===0);}
function terminal(z){return(matched(z.m,3)&&z.k.u===1&&z.k.v===1&&z.j.v===1)||
(z.m.q===9&&z.m.b===0&&z.m.u===0&&z.m.v===0&&z.k.v===0&&z.s.u===1&&z.s.v===0)||
(matched(z.x,5)&&z.m.q===18&&z.k.v===0&&z.w.u===1&&z.w.v===0&&z.v.u===0&&z.v.v===0&&z.s.u===1&&z.s.v===1);}
for(let i=0;i<D.first_edges.length;i++){const[a,b]=D.first_edges[i],z=window(b,a);ck("saved first-column point "+i,Object.values(z).filter(x=>typeof x==="object").every(good)&&firstCore(z));}
for(let i=0;i<D.second_edges.length;i++){const[a,b]=D.second_edges[i],z=window(b,a);ck("saved second-column terminal "+i,Object.values(z).filter(x=>typeof x==="object").every(good)&&terminal(z));}
let zeroCases=0,caseC=0;
for(const m of cells)if(m.l===0&&m.b===0){const out=m.q+9-10*m.u;if(out<=9){zeroCases++;ck("terminal B growing forces zero "+zeroCases,m.q===0);}}
ck("NG10 cannot emit zero",cells.filter(a=>a.l===1&&a.b===0).every(a=>ng(a)!==0));
for(const m of cells)if(m.l===1){const out=m.q+9+m.b-10*m.u;if(out<=9){caseC++;ck("terminal C growing alternatives "+caseC,m.q===0||m.q===9);}}
let upC=0,upZ=0;
for(const w of cells.filter(a=>a.l===1&&a.b===0))for(const v of cells.filter(a=>a.l===0&&a.b===0))if(ng(w)===v.q)
 for(const s of cells)if(ng(v)===s.q){
  if(s.l===1&&s.b===1&&(ng(s)===0||ng(s)===9)){upC++;ck("terminal C upstream upper "+upC,w.q<=3);}
  if(s.l===1&&s.b===0&&(ng(s)===9||ng(s)===18)){upZ++;ck("discarded zero12 upper "+upZ,w.q<=1);}
 }
ck("terminal A lower14 algebra",cells.filter(a=>a.l===1&&a.b===1&&ng(a)>=9).every(a=>a.q>=14));
const metadata={schema:"lean-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,namespace:input.namespace,imports,
source:pin(source),audit:pin(audit),endpoints:[{name:input.endpoint,arguments:d.names.length,argument_names:d.names,full_domain:d.domain,full_result:d.result}],
dependencies:input.dependencies,source_only_copies:input.copy_provenance,native_runs:0,provider_original_acquisitions:0,ref_changes:0};
const findings=input.findings;
const report={schema:"group0-short-zero-window-author-review-v1",status:"AUTHOR_SOURCE_DATA_PASS_NATIVE_PENDING",checks,check_count:checks.length,
findings,finding_count:findings.length,source:pin(source),audit:pin(audit),local_scalar_checks:{cells:cells.length,corner_counts:cornerCounts,terminal_B_cases:zeroCases,terminal_C_cases:caseC,upstream_C:upC,upstream_zero12:upZ},
saved_point_validation:{first:35,second:40,terminal:30,classification_rerun:false},qualification:"The report validates DATA and source structure. No Lean invocation, native acceptance, actual196 occurrence or selected-Q replacement is claimed."};
return {source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",proof:input.proof,report:JSON.stringify(report,null,2)+"\n"};
