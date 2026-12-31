return function verify(input){
const H=Function(input.utilities.hash)(),ex=Function(input.utilities.extract+";return declaration;")(),parts=Function(input.utilities.signature)();
const checks=[],check=(label,pass,detail=null)=>checks.push({label,pass:!!pass,detail});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
const ni=s=>s.split("\n").filter(l=>!/^import /.test(l)).join("\n").trim();
const imports=s=>s.match(/^import .+$/gm)||[],queries=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
const m=Object.fromEntries(input.author.records.map(r=>[r.path,r.body])),a=JSON.parse(m["FULL_API.json"]),inv=JSON.parse(m["EXACT_ADDITIVE_INVERSE.json"]),p=input.parent,pa=JSON.parse(p.api);
const raw=m["sources/P196/Direct196Nongrowth/TwoEntryTenBoundaryTransportCore.lean"],act=m["sources/P196/Direct196Nongrowth/TwoEntryActualTenBoundaryTransport.lean"];
const ra=m["audits/FULL_RAW_14.lean"],aa=m["audits/FULL_ACTUAL_5.lean"],pub=m["audits/FULL_PUBLIC_19.lean"],full=m["audits/FULL_PUBLIC_IMPORTED_172.lean"];
check("author complete identity",same(H.ident(input.author_text),input.author_identity));
check("author complete exact JSON",same(JSON.parse(input.author_text),input.author));
check("17 author members",input.author.records.length===17);
for(const r of input.author.records)check("whole member: "+r.path,same(H.ident(r.body),r.identity));
for(const [n,b]of Object.entries(input.utilities))check("pinned utility: "+n,H.ident(b).git_blob===input.utility_pins[n]);
check("raw identity",same(H.ident(raw),a.sources.raw));check("actual identity",same(H.ident(act),a.sources.actual));
for(const[k,b]of Object.entries({Raw:ra,Actual:aa,Public:pub,Full:full}))check("audit identity: "+k,same(H.ident(b),a.selected_audits[k]));
for(const k of["raw","actual","full_audit"])check("immutable parent: "+k,same(H.ident(p[k]),inv.immutable_parent[k]));
check("historical inherited API pin retained",same(H.ident(p.historical_api),inv.immutable_parent.api));
check("corrected inherited API selected",H.ident(p.api).git_blob==="712adba879f9728753fbec1e9f967d250922f1fa");
check("closed parent peer reused",input.prior_peer.decision==="7d1c7d89b65840193710ec37c78b44a74f329934");
check("parent complete pin",inv.immutable_parent.complete==="22d2cf611ccb86df9a9e0c685cd92ae1131aba80");
check("raw import",same(imports(raw),["import P196.Direct196Nongrowth.TwoEntryTenShiftedPhaseCore"]));
check("actual imports",same(imports(act),["import P196.Direct196Nongrowth.TwoEntryTenBoundaryTransportCore","import P196.Direct196Nongrowth.TwoEntryActualTenShiftedPhase"]));
for(const[n,s]of[["raw",raw],["actual",act]]){
check(n+" autoImplicit false",s.includes("set_option autoImplicit false"));
check(n+" async false",s.includes("set_option Elab.async false"));
check(n+" no introduced unsafe proof",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
check(n+" no resource override",!/\b(maxHeartbeats|maxRecDepth|maxMemory|trustLevel)\b/.test(s));}
check("wordPrefix owner open",act.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
check("imports before assertions",full.lastIndexOf("\nimport ")<full.indexOf("\nexample"));
check("literal component assembly",ni(pub)===[ni(ra),ni(aa)].join("\n\n"));
check("literal entire inherited153 plus new19",ni(full)===[ni(p.full_audit),ni(pub)].join("\n\n"));
check("exact hoisted import union",same(imports(full),[...new Set([...imports(p.full_audit),...imports(pub)])]));
const rows=a.new_public,rr=rows.filter(x=>x.owner.git_blob===a.sources.raw.git_blob),ar=rows.filter(x=>x.owner.git_blob===a.sources.actual.git_blob);
const inventory=x=>[x.length,x.reduce((n,r)=>n+r.arity,0),x.filter(r=>r.kind==="def").length];
check("raw14/186/5",same(inventory(rr),[14,186,5]));check("actual5/41/3",same(inventory(ar),[5,41,3]));check("public19/227/8",same(inventory(rows),[19,227,8]));
check("raw query order",same(queries(ra),rr.map(x=>x.qualified)));check("actual query order",same(queries(aa),ar.map(x=>x.qualified)));
check("public query order",same(queries(pub),rows.map(x=>x.qualified)));
check("full172 query order",same(queries(full),[...queries(p.full_audit),...queries(pub)]));
check("172 unique queries",new Set(queries(full)).size===172);
check("172 complete examples",(full.match(/^example\b/gm)||[]).length===172);
check("1272 argument join",pa.inventory.whole.arguments+rows.reduce((n,r)=>n+r.arity,0)===1272);
check("95 full-body join",pa.inventory.whole.body_checks+rows.filter(r=>r.kind==="def").length===95);
for(const r of rows){
const s=r.owner.git_blob===a.sources.raw.git_blob?raw:act,d=ex(s,r.kind,r.name),v=parts(d);
check(r.name+" full declaration",d===r.declaration);
for(const k of["header","type","body","binders"])check(r.name+" "+k,v[k]===r[k]);
check(r.name+" ordered arguments",same(v.args,r.args)&&v.args.length===r.arity);
check(r.name+" owner",same(H.ident(s),r.owner));
const app=r.qualified+" "+v.args.join(" ");let expected;
if(r.kind==="theorem")expected="example "+v.binders+" : "+v.type+" := by exact "+app;
else{check(r.name+" exact supported definition type",v.type==="Prop"||v.type==="Nat");expected="example "+v.binders+" : "+app+" "+(v.type==="Prop"?"↔":"=")+" ("+v.body+") := by exact "+(v.type==="Prop"?"Iff.rfl":"rfl");}
check(r.name+" complete public assertion",norm(pub).includes(norm(expected)));
check(r.name+" complete full assertion",norm(full).includes(norm(expected)));
check(r.name+" unique public axiom query",queries(pub).filter(x=>x===r.qualified).length===1);}

for(const r of pa.new_public){const s=r.owner.git_blob===inv.immutable_parent.raw.git_blob?p.raw:p.actual;check("parent source join: "+r.name,ex(s,r.kind,r.name)===r.declaration);}
for(const r of pa.additional_imported){
check("inherited owner: "+r.name,same(H.ident(input.owners.balance),r.owner));
check("inherited declaration: "+r.name,ex(input.owners.balance,r.kind,r.name)===r.declaration);}
for(const n of["actual_growing_eq","actual_back","actual_ng_eq"])check("literal private helper "+n,ex(raw,"theorem",n)===ex(p.raw,"theorem",n));
check("inverse only two added files",inv.operations.length===2&&inv.operations.every(x=>x.operation==="ADD_NEW_FILE"&&x.before===null));
const generated={};for(const o of inv.operations){generated[o.path]=o.after_body;check("inverse whole forward "+o.path,o.after_body===m[o.path]&&same(H.ident(o.after_body),o.after));}
for(const o of[...inv.operations].reverse())delete generated[o.path];check("inverse empty prior added-file set",Object.keys(generated).length===0);
const old9=parts(ex(p.actual,"theorem","retain_same_ten_shifted_phase")),new9=parts(ex(act,"theorem","retain_same_ten_boundary"));
check("original9 binders literal",old9.binders===new9.binders&&new9.binders===inv.unchanged_original_nine);
check("original9 ordered inputs",same(old9.args,new9.args)&&new9.args.length===9);
check("parent supply called once",(new9.body.match(/retain_same_ten_shifted_phase /g)||[]).length===1);
check("whole parent result first",new9.body.includes("exact ⟨parent, oldContinuedResult"));
for(const r of inv.literal_parent_preservation){const d=rows.find(x=>x.name===r.definition);
check(r.definition+" actual parent body",pa.new_public.some(x=>x.body===r.complete_parent_body));
check(r.definition+" literal parent body retained",d.body.includes(r.complete_parent_body));
check(r.definition+" parent predicate first",d.body.startsWith(r.first_conjunct+" ∧"));}
const def=n=>rows.find(x=>x.name===n).body;
check("old interval balance retained",def("AncestralBoundaryInterval").startsWith("AncestralIntervalBalance W P r u v q h p g s n ∧"));
check("old actual interval data retained",def("TenBoundaryData").startsWith("TenShiftedIntervalData L W P a r u v q h p g ∧"));
check("old high phase retained",def("HighPhaseBoundary").startsWith("TenHighPhaseAt L W P a r u v q h p g i ∧"));
for(const n of[1,10,6,15,18])check("third branch retained "+n,def("ActualTenBoundaryHistory").includes("columnSum w W 3 = "+n));
for(const n of[5,6,7,8,9])check("same canonical clock t-"+n,(def("TenBoundaryPhaseAt")+def("ActualTenBoundaryHistory")).includes("orbit 196 (t - "+n+")"));
check("old absolute age retained",def("TenBoundaryPhaseAt").includes("101 ≤ t - 9"));
check("old FwdW3 retained",def("TenBoundaryPhaseAt").includes("Agent124.Forward.Mem Agent124.FwdW3.fset"));
const enrich=ex(act,"theorem","enrich_same_ten_boundary");
check("same returned columnSum witnesses",enrich.includes("boundary_from_shifted L W P (columnSum a L) (columnSum r M)\n      (columnSum u U) (columnSum v V) (columnSum w W)\n      (columnSum d P) p g ctx data room"));
check("8<L internal",enrich.includes("have room : 8 < L := by\n      by_contra bad"));
check("odd/even centers both excluded",enrich.includes("P = 2 * 4 + 1 ∨ P = 2 * 4 + 2")&&enrich.includes("nine_state_not_at_center P g 4 atCenter full4.1.1"));
const center=ex(input.owners.uniform,"theorem","nine_state_not_at_center");
check("center owner identity",H.ident(input.owners.uniform).git_blob==="d3cfb322fc6b8c65551012d1b9de3c2967edb4eb");
check("center owner both widths",center.includes("(hcenter : P = 2 * i + 1 ∨ P = 2 * i + 2)")&&center.includes("(hstate : NineBandAt P g i)"));
check("no caller room/bit/return input",!/\(room :|\(zero :|\(returnIndex :/.test(new9.binders));
const data=def("TenBoundaryData");
check("old exit/before universally supplied",data.includes("∀ k returnIndex, 1 ≤ k →")&&data.includes("GrowingCoupledLowExit W P q h p g (3 + k) →")&&data.includes("(∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →"));
check("same FirstGReturn/full PostReturn",data.includes("FirstGReturn P g (3 + k) returnIndex ∧\n    RetainedPostReturn W P q h p g (3 + k) returnIndex"));
check("interior return interval",data.includes("returnIndex < W ∧\n          AncestralBoundaryInterval W P r u v q h p g 7 (returnIndex - 7)"));
check("physical endpoint interval ends W-1",data.includes("returnIndex = W ∧\n          AncestralBoundaryInterval W P r u v q h p g 7 (W - 8)"));
check("r+1=W post-return alternative retained",p.full_audit.includes("r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0")&&full.includes("r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0"));
check("short same-carry arm",data.includes("(carry r 7 = 0 →\n        k ≤ 5 ∧ (k = 5 → h 8 = 9 ∧ p 8 = 9 ∧ g 8 = 0))"));
check("long exact correlated arm",data.includes("(6 ≤ k →\n        a 6 = 9 ∧ r 6 = 9 ∧ carry r 7 = 1 ∧\n        carry a 7 = 0 ∧ carry a (L - 7) = 1)"));
check("176 tied to actual cr7",data.includes("176 * carry r 7 + 9"));
check("n=k-4 exact last index/count",act.includes("have endIndex : 7 + (k - 4) = 3 + k")&&act.includes("have count : k - 4 + 1 = k - 3")&&data.includes("IntervalSum (AncestralOut W P r u v q h p) 7 (k - 3)"));
check("short proof same supplied exit",act.includes("6 (k - 4) ctx growing high room zero exitAt beforeAt"));

const algebra=[],add=(...terms)=>{const r={};for(const[scale,t]of terms)for(const[k,v]of Object.entries(t))r[k]=(r[k]||0)+scale*v;for(const k of Object.keys(r))if(r[k]===0)delete r[k];return r;};
const canon=x=>JSON.stringify(Object.entries(x).sort(([a],[b])=>a.localeCompare(b)));
const eq=(label,left,right)=>{const pass=canon(left)===canon(right);algebra.push({label,left,right,pass});check("symbolic algebra: "+label,pass);};
const F={K_i:4,K_prev:4,q_i:4,h_i:2,p_i:1},B={K_refNext:4,K_refCurrent:4,q_refCurrent:4,h_refNext:2,p_refNext:1};
eq("I=F+B",add([1,F],[1,B]),{K_i:4,K_prev:4,K_refNext:4,K_refCurrent:4,q_i:4,q_refCurrent:4,h_i:2,h_refNext:2,p_i:1,p_refNext:1});
eq("arbitrary successor telescope",add([1,{sumI:1,F_end:1,B_before:1,sumO:-1,F_start:-1,B_prevEnd:-1}],[1,{I_end:1,F_end:-1,B_end:-1}],[-1,{O_end:1,F_next:-1,B_prevEnd:-1}]),{sumI:1,I_end:1,F_next:1,B_before:1,sumO:-1,O_end:-1,F_start:-1,B_end:-1});
eq("32 balance and boundary cancellation",add([1,{G:1,O:10,Rsum:-32,I:-1}],[1,{I:1,F_next:1,B_before:1,O:-1,F_start:-1,B_end:-1}]),{G:1,O:9,Rsum:-32,F_next:1,B_before:1,F_start:-1,B_end:-1});
eq("high phase coefficient176 and constant9",add([1,{n:9,g:1,O:9,F_next:1,one:15}],[-32,{one:4,c:5,r_end:1,r_sum:2}],[-1,{one:24,c:16}],[-1,{B_end:1}]),{n:9,g:1,O:9,F_next:1,one:-137,c:-176,r_end:-32,r_sum:-64,B_end:-1});
check("axiom output not claimed",a.axiom_status.includes("no actual axiom output"));
for(const r of pa.new_public){const s=r.owner.git_blob===inv.immutable_parent.raw.git_blob?p.raw:p.actual;const literal=ex(s,r.kind,r.name);const body=r.equation_style?literal.slice(r.header.length).trim():parts(literal).body;check("corrected parent full body metadata: "+r.name,body===r.body);if(r.equation_style)check("literal IntervalSum equation syntax",r.name==="IntervalSum"&&literal===r.header+"\n  "+r.body);}
const ha=JSON.parse(p.historical_api),changes=[];
for(let i=0;i<ha.new_public.length;i++)for(const k of Object.keys({...ha.new_public[i],...pa.new_public[i]}))if(!same(ha.new_public[i][k],pa.new_public[i][k]))changes.push({name:ha.new_public[i].name,key:k});
check("only inherited proof-body metadata differs",same(changes,[{name:"interval_sum_constant",key:"body"}]));
check("corrected proof metadata matches actual Nat.mul_succ",pa.new_public.find(x=>x.name==="interval_sum_constant").body.includes("simp only [IntervalSum, old, last, Nat.mul_succ]"));
check("author metadata addendum identity",same(H.ident(input.correction_text),input.correction_identity));
check("author metadata addendum preserves old and corrected pins",input.correction_text.includes("5730c41ab4c3badc75aaf7cd3332dfc7ba5f31fe")&&input.correction_text.includes("712adba879f9728753fbec1e9f967d250922f1fa"));
const failed=checks.filter(x=>!x.pass);
return{schema:"p196.boundary295.independent-data-api-review.v1",status:failed.length?"CHECK_FAILURE":"PASS_DATA_API_ONLY",total:checks.length,passed:checks.length-failed.length,failed,checks,symbolic_algebra:algebra,execution_scope:{javascript_text_identity_symbolic_algebra:true,lean:false,parser:false,host:false,native:false,provider:false,finite_word_enumeration:false,refs:false}};
};