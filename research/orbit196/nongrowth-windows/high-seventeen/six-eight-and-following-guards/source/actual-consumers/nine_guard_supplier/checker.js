function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,binders,prop,spine};")();
const checks=[];function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail?" "+JSON.stringify(detail):""));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function samePin(raw,p,name){const q=pin(raw);ok(name,["git_blob","bytes","sha256"].every(k=>q[k]===p[k]));}
for(const[k,v]of Object.entries(O))samePin(v.raw,v.pin,"output-pin-"+k);
for(const[k,v]of Object.entries({donor:I.donor,donor_audit:I.donor_audit,donor_reproduction:I.donor_reproduction,foundation:I.foundation}))samePin(v.raw,v.pin,"input-pin-"+k);
const source=O.source.raw,audit=O.audit.raw,D=P.decl(source,"theorem "+I.endpoint),M=JSON.parse(O.metadata.raw);
ok("one-public",source.match(/^theorem /gm).length===1);ok("full38-domain",D.names.length===38&&P.compact(D.domain)===P.compact(I.domain));
ok("full-result",P.compact(D.result)===P.compact(I.result));ok("whole-proof",D.body===I.proof);
ok("metadata-domain",M.arity===38&&M.domain===D.domain&&M.result===D.result&&JSON.stringify(M.argument_names)===JSON.stringify(D.names));
ok("foundation-only-import",JSON.stringify(source.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("full-audit-import",audit.startsWith("import "+I.module+"\n"));
ok("literal-full-audit",audit.includes("example : ∀ "+I.domain+",\n    "+I.result+" := by\n  exact "+I.module+"."+I.endpoint+"\n"));
ok("audit-one-application",(audit.match(/\n  exact /g)||[]).length===1);
ok("axioms-requested",source.includes("#print axioms "+I.endpoint)&&audit.includes("#print axioms "+I.module+"."+I.endpoint));
ok("no-placeholder-or-native",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom )/m.test(source+audit));
ok("strict-lints-unsuppressed",!/(?:set_option linter|set_option warningAsError false|by_contra)/.test(source));
ok("scope-no-actual-orbit",!/(?:orbit196|FullProfiledRun|Palindrome)/.test(D.domain));
ok("no-new-S-guard",!/(?:Guard|s \(i-1\)=)/.test(D.domain));
ok("free-current-F-back",!D.groups.some(g=>/backCarry f/.test(g.type)));
for(const name of I.helper_names){const start=I.donor.raw.indexOf("private theorem "+name+" "),nexts=[I.donor.raw.indexOf("\nprivate theorem ",start+1),I.donor.raw.indexOf("\ntheorem ",start+1)].filter(x=>x>=0),body=I.donor.raw.slice(start,Math.min(...nexts)).trim();ok("literal-helper-"+name,source.includes(body));}
for(const name of["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded","back_column_equation"]){ok("foundation-public-"+name,new RegExp("(?:theorem|def) "+name+"\\b").test(I.foundation.raw));}
const names=["hFA","hAE","hED","hDU","hUR","hDUP","hURP","hRQP","hQSP"];
for(const name of names)ok("literal-map-"+name,D.names.includes(name)&&new RegExp("rw \\[([^\\]]*,)?"+name+"(,|\\])").test(D.body));
ok("no-current-RQ-map",!D.groups.some(g=>g.type.replace(/\s/g,"")==="nextColumnsr(L+3)i=qi"));
for(const text of["have hPredSucc : i-1+1=i","have hPredPred : i-1-1=i-2","have hPredTwoSucc : i-2+1=i-1"])ok("normalized-"+text,D.body.includes(text));
ok("index-room",D.groups.some(g=>g.names[0]==="hi2"&&P.compact(g.type)==="2≤i")&&D.groups.some(g=>g.names[0]==="hi"&&P.compact(g.type)==="i<L"));
const bits=[0,1];function cells(prev,cur,lpFixed){const out=[];if(!Number.isInteger(prev)||!Number.isInteger(cur)||prev<0||prev>18||cur<0||cur>18)return out;for(const lp of lpFixed===undefined?bits:[lpFixed])for(const bn of bits){const l=Math.floor((prev+lp)/10),ln=Math.floor((cur+l)/10),b=Math.floor((cur+bn)/10),bp=Math.floor((prev+b)/10);if([l,ln,b,bp].every(x=>bits.includes(x)))out.push({prev,cur,lp,l,ln,bp,b,bn});}return out;}
function g(c){return c.cur+c.prev+c.l+c.b-10*(c.ln+c.bp);}
function ng(c){return 2*c.cur+c.l+c.bn-10*(c.ln+c.b);}
function ngp(c){return 2*c.prev+c.lp+c.b-10*(c.l+c.bp);}
const states=[],stage={F:0,A:0,E:0,D:0,U:0,R:0,Q:0};
for(const f of cells(15,9)){stage.F++;for(const a of cells(8,g(f))){stage.A++;for(const e of cells(15,g(a))){stage.E++;for(const d of cells(8,g(e),0)){stage.D++;for(const u of cells(ngp(d),ng(d),1)){stage.U++;for(const r of cells(ngp(u),ng(u),1)){stage.R++;for(const q of cells(1,ngp(r))){stage.Q++;states.push({f,a,e,d,u,r,q,s:g(q)});}}}}}}}
ok("nonempty-complete-local-system",states.length>0,stage);
const projection=new Map();
for(let n=0;n<states.length;n++){const z=states[n],b=z.f.b;ok("entire-declared-result-state-"+n,z.s===3&&z.a.cur===5+b&&z.e.cur===13+b&&z.d.cur===10+b&&z.u.cur<=3&&z.r.cur<=8&&z.d.b===1&&z.u.b===0&&z.r.b===0&&z.u.prev===17&&z.r.prev===15&&z.q.cur===11);const row=[b,z.a.cur,z.e.cur,z.d.cur,z.u.cur,z.r.cur,z.s];projection.set(JSON.stringify(row),row);}
ok("both-current-F-back-values-retained",JSON.stringify([...new Set(states.map(z=>z.f.b))].sort())==="[0,1]");
const findings=[
"One new Foundation-only full38 theorem; all seven carry clocks and nine point maps are explicit.",
"The literal expanded audit applies the complete theorem without added assumptions.",
"Four private helper declarations are copied wholly from the pinned source-only donor.",
"Foundation API names and all nine map rewrites were checked against complete stored sources.",
"All predecessor-index arithmetic is explicitly normalized before the final Q balance.",
"The complete two-column local system is enumerated directly from decimal carry recurrences.",
"Only declared previous values, current F9 and previous D/U/R lows filter the state construction.",
"Both values of current reflected F survive; no arbitrary tail or reflected-next carry is fixed.",
"Every retained state satisfies all twelve fields of the public result.",
"No old census, graph, model search or donor proof suite is replayed.",
"No actual orbit, symmetric finite realization or occurrence is inferred from local states.",
"Native compilation and dependent actual24 attachment remain separate."
];
return{schema:"p196-author-source-local-math-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",scope:I.module+"."+I.endpoint,checks:checks.length,findings:findings.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),check_results:checks,findings_detail:findings,local_system:{stage_counts:stage,state_count:states.length,whole_states:pin(JSON.stringify(states)),projection_headers:["backF_i","A_i","E_i","D_i","U_i","R_i","S_previous"],projections:[...projection.values()].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)))},native:0,qualification:"Static API/proof inspection and complete finite local-carry DATA do not certify Lean compilation."};
}