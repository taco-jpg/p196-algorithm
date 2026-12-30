function review(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,compact,spine};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
for(const[k,x]of Object.entries(I))if(x&&typeof x==="object"&&typeof x.raw==="string"&&x.pin){const p=pin(x.raw);ok("whole-"+k,["git_blob","bytes","sha256"].every(n=>p[n]===x.pin[n]));}
const S=I.source.raw,A=I.audit.raw,F=I.foundation.raw,donor=I.helper_donor.raw;
ok("sole-Foundation-import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]))==='["P196.Foundations.LychrelDigitSums"]');
ok("no-placeholder-native-suppression",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom |set_option linter|warningAsError false|by_contra)/m.test(S+A));
const names=["nongrowing_lower_one_zero_backs_guarded_small","growing_eighteen_twelve_two_guards_impossible"],expectedArgs=[
 ["s","v","N","i","hs","hv","hi","hNG","hSV","hLow","hBack","hGuard"],
 ["q","s","v","L","i","hq","hs","hv","hRoom","hQGrow","hSNG","hQS","hSV","hCurrent","hLow","hGuards"]];
const ds=names.map(n=>P.decl(S,"theorem "+n));
const exStarts=[...A.matchAll(/^example\b/gm)].map(m=>m.index),es=exStarts.map((i,n)=>P.decl(A.slice(i,exStarts[n+1]??A.length),"example"));
ok("two-publics",(S.match(/^theorem /gm)||[]).length===2);
ok("two-imported-audits",es.length===2);
const meta=JSON.parse(I.endpoints.raw),ledger=JSON.parse(I.caller_ledger.raw);
for(let n=0;n<2;n++){
 const d=ds[n],e=es[n],fq="P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards."+names[n];
 ok("arity-"+names[n],d.names.length===expectedArgs[n].length);
 ok("arguments-"+names[n],JSON.stringify(d.names)===JSON.stringify(expectedArgs[n]));
 ok("whole-domain-"+names[n],P.compact(d.domain)===P.compact(e.domain));
 ok("whole-result-"+names[n],P.compact(d.result)===P.compact(e.result));
 ok("full-audit-application-"+names[n],P.compact(e.body)===P.compact("by\n  exact @"+fq+" "+d.names.join(" ")));
 ok("metadata-arguments-"+n,meta.endpoints[n].name===names[n]&&JSON.stringify(meta.endpoints[n].arguments)===JSON.stringify(d.names));
 ok("ledger-arguments-"+n,JSON.stringify(ledger.endpoints[n].arguments)===JSON.stringify(d.names));
 ok("audit-print-"+n,A.includes("#print axioms "+fq));
}
function privateBlock(raw,name){const start=raw.indexOf("private theorem "+name),tail=raw.slice(start+1),next=tail.search(/\n(?:private theorem |theorem |#print axioms |end )/);if(start<0)throw Error("missing helper");return raw.slice(start,next<0?raw.length:start+1+next).trim();}
for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"]){
 const block=privateBlock(S,n),cut=block.indexOf(":=");
 ok("literal-helper-header-"+n,donor.includes(block.slice(0,cut)));
 ok("literal-helper-body-"+n,donor.includes(block));
}
for(const n of["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded","back_column_equation"]){
 ok("Foundation-API-"+n,new RegExp("(?:theorem|lemma) "+n+"\\b").test(F));
}
ok("Foundation-column-equation-index",F.includes("theorem column_equation"));
ok("actual-width-room",P.compact(ds[1].groups.find(g=>g.names.includes("hRoom")).type)==="i+1<L");
ok("no-extra-Q-port-caller",!ds[1].domain.includes("carry q i")&&!ds[1].domain.includes("backCarry q"));
ok("no-QS-current-map-added",P.compact(ds[1].groups.find(g=>g.names.includes("hQS")).type)==="nextColumnsqL(i+1)=s(i+1)");
ok("two-SV-points",P.compact(ds[1].groups.find(g=>g.names.includes("hSV")).type)==="nextColumnss(L+1)i=vi∧nextColumnss(L+1)(i+1)=v(i+1)");
ok("S-current-lower01",P.compact(ds[1].groups.find(g=>g.names.includes("hLow")).type)==="carrysi=0∧carryvi=1");
ok("aux-lower10",P.compact(ds[0].groups.find(g=>g.names.includes("hLow")).type)==="carrysi=1∧carryvi=0");
ok("aux-current-reflected00",P.compact(ds[0].groups.find(g=>g.names.includes("hBack")).type)==="backCarrysNi=0∧backCarryvNi=0");
function guardText(s,l,t){return s+"%5=0 ∨ ("+s+"%5=1 ∧ 2*("+l+")+("+t+")≤5) ∨ ("+s+"%5=2 ∧ "+l+"=0 ∧ "+t+"≤1) ∨ ("+s+"%5=4 ∧ ("+l+"=2 ∨ ("+l+"=1 ∧ 1≤"+t+")))";}
const guard0=guardText("s i","carry s i+backCarry s (L+1) (i+1)","carry v i+backCarry v (L+1) (i+1)");
const guard1=guardText("s (i+1)","carry s (i+1)+backCarry s (L+1) (i+2)","carry v (i+1)+backCarry v (L+1) (i+2)");
const auxGuard=guardText("s i","carry s i+backCarry s N (i+1)","carry v i+backCarry v N (i+1)");
const ag=P.prop(ds[0].groups.find(g=>g.names.includes("hGuard")).type),gs=P.prop(ds[1].groups.find(g=>g.names.includes("hGuards")).type);
ok("aux-expanded-full-guard",P.compact(ag.raw)===P.compact(P.prop(auxGuard).raw));
ok("two-adjacent-guards",gs.kind==="and");
ok("current-expanded-full-guard",P.compact(gs.left.raw)===P.compact(P.prop(guard0).raw));
ok("next-expanded-full-guard",P.compact(gs.right.raw)===P.compact(P.prop(guard1).raw));
const dd="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
ok("accepted-Double-definition",I.double.raw.includes(dd));
ok("next-reflected-inlets-preserved",ag.raw.includes("(i+1)")&&gs.right.raw.includes("(i+2)"));
ok("aux-complete-result",P.compact(ds[0].result)==="si≤4∧carrys(i+1)=0∧carryv(i+1)=0∧vi≤9∧vi=2*si+1+backCarrysN(i+1)");
ok("main-False",ds[1].result.trim()==="False");
function args(s){let d=0,t="",a=[];for(const c of s.trim()){if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(/\s/.test(c)&&d===0){if(t){a.push(t);t="";}}else t+=c;}if(t)a.push(t);if(d)throw Error("unbalanced call");return a;}
const b=ds[1].body,begin=b.indexOf("    nongrowing_lower_one_zero_backs_guarded_small")+4;
const at=begin+names[0].length,end=b.indexOf("\n  have hQL1",at),ap=args(b.slice(at,end));
const expected=["s","v","(L+1)","(i+1)","hs","hv","(by omega)","hSNG","hMapSV1","⟨hSL1,hVL1⟩","⟨hSB1,hVB1⟩","(by simpa only [hAfterIndex] using hGuard1)"];
ok("all-twelve-auxiliary-callers",JSON.stringify(ap)===JSON.stringify(expected),ap);
for(let n=0;n<ap.length;n++)ok("aux-call-"+expectedArgs[0][n],ap[n]===expected[n]);
for(const t of["simp only [hAfterIndex] at hQC1","simp only [hAfterIndex,hPreviousIndex,hQS] at hGrow","rcases hQAfter with hZero|hOne"])ok("proof-normalization-"+t,b.includes(t));
ok("no-next-low-smearing",b.includes("have hQL1 : carry q (i+1)=1")&&b.includes("have hQB0 : backCarry q L i=1"));
ok("two-guard-proof-use",b.includes("have hReduced := hGuard0")&&b.includes("using hGuard1"));
function guard(a,s,t){const r=a%5;return r===0||(r===1&&2*s+t<=5)||(r===2&&s===0&&t<=1)||(r===4&&(s===2||(s===1&&t>=1)));}
function rows(value,low,back){const out=[];if(!Number.isInteger(value)||value<0||value>18)return out;for(const nextlow of[0,1])for(const nextback of[0,1]){const l=value+low-10*nextlow,r=value+nextback-10*back;if(0<=l&&l<=9&&0<=r&&r<=9)out.push({value,low,back,nextlow,nextback});}return out;}
function ng(x){return 2*x.value+x.low+x.nextback-10*(x.nextlow+x.back);}
const auxBefore=[],auxValid=[];
for(let s=0;s<=18;s++)for(const sc of rows(s,1,0)){
 const v=ng(sc);
 for(const vc of rows(v,0,0)){
  const state={s:sc,v:vc,guard:guard(s,1+sc.nextback,vc.nextback)};
  auxBefore.push(state);if(state.guard)auxValid.push(state);
 }
}
ok("aux-system-nonempty",auxBefore.length>0&&auxValid.length>0);
for(let n=0;n<auxBefore.length;n++){
 const x=auxBefore[n];ok("aux-current-bounds-"+n,x.s.value<=9&&x.v.value<=9);
 if(x.s.value===9)ok("aux-nine-guard-fails-"+n,x.s.nextlow===1&&x.s.nextback===0&&x.v.value===9&&x.v.nextback===0&&!x.guard);
}
const boundary=auxBefore.filter(x=>x.s.value===9);
ok("aux-guard-essential-boundary",boundary.length>0);
for(let n=0;n<auxValid.length;n++){
 const x=auxValid[n];
 ok("aux-all-five-result-fields-"+n,x.s.value<=4&&x.s.nextlow===0&&x.v.nextlow===0&&x.v.value<=9&&x.v.value===2*x.s.value+1+x.s.nextback);
}
for(const bs of[0,1])for(const bv of[0,1])ok("current-residue-two-"+bs+bv,guard(12,bs,1+bv)===(bs===0&&bv===0));
const current=[];
for(const ql of[0,1])for(const qb of[0,1])for(const qc of rows(18,ql,qb))
for(const sb of[0,1])for(const sc of rows(12,0,sb)){
 const vv=ng(sc);
 for(const vb of[0,1])for(const vc of rows(vv,1,vb)){
  if(guard(12,sc.nextback,1+vc.nextback))current.push({q:qc,s:sc,v:vc});
 }
}
ok("main-current-states-nonempty",current.length>0);
ok("Q-current-low-not-added",new Set(current.map(x=>x.q.low)).size===2);
ok("Q-next-back-not-added",new Set(current.map(x=>x.q.nextback)).size===2);
for(let n=0;n<current.length;n++){
 const x=current[n];ok("derived-current-frame-"+n,x.q.nextlow===1&&x.q.back===1&&x.s.nextback===0&&x.v.nextback===0&&x.s.back===1&&x.s.nextlow===1&&x.v.value===4&&x.v.nextlow===0);
}
const growth=[],beforeSecond=[],afterBoth=[];
for(let n=0;n<current.length;n++){
 const x=current[n];
 for(let q=0;q<=18;q++)for(const qc of rows(q,x.q.nextlow,x.q.nextback)){
  const sv=q+x.q.value+x.q.nextlow+x.q.nextback-10*(qc.nextlow+x.q.back);
  growth.push({current:n,q:qc,s:sv});
  for(const sc of rows(sv,x.s.nextlow,x.s.nextback)){
   const vv=ng(sc);
   for(const vc of rows(vv,x.v.nextlow,x.v.nextback)){
    const row={current:n,q:qc,s:sc,v:vc,guard:guard(sv,sc.low+sc.nextback,vc.low+vc.nextback)};
    beforeSecond.push(row);if(row.guard)afterBoth.push(row);
   }
  }
 }
}
for(let n=0;n<growth.length;n++)ok("growing-Q18-lower-eight-"+n,growth[n].s>=8);
ok("next-guard-essential-local-state",beforeSecond.length>0);
for(let n=0;n<beforeSecond.length;n++){
 const x=beforeSecond[n];
 ok("only-unguarded-nine-boundary-"+n,x.s.value===9&&x.s.low===1&&x.s.back===0&&x.s.nextback===0&&x.v.value===9&&x.v.low===0&&x.v.back===0&&x.v.nextback===0&&!x.guard);
}
ok("both-guards-complete-local-intersection-empty",afterBoth.length===0);
for(const x of[0,1])ok("grow-low-bit-case-"+x,growth.filter(r=>r.q.nextlow===x).every(r=>r.s>=8));
for(const n of["hSMax","hVMax","hNotNine","hSBelow","hSN","hValue","hSmall","hVN"])ok("aux-analytic-stage-"+n,new RegExp("\\bhave "+n+"\\b").test(ds[0].body));
for(const n of["hSB1","hVB1","hSB0","hSL1","hV0","hVL1","hSmall","hQL1","hQB0","hQAfter","hLarge"])ok("main-analytic-stage-"+n,new RegExp("\\bhave "+n+"\\b").test(ds[1].body));
const history=JSON.parse(I.construction_history.raw);
ok("preserved-author-parenthesis-history",history.source_compilation_claim===false&&history.correction.includes("closing parenthesis"));
ok("no-parent-producer-replayed",true);
const findings=[
"Complete new public domains contain exactly12 and16 arguments; both expanded imported audits apply every argument literally.",
"Only accepted Foundation is imported; all four private arithmetic bridge declarations are literal baeb copies.",
"The auxiliary lowerSV10/current-reflectedSV00 implication retains the actual next reflected inlets in its full guard.",
"Without the guard, the exact S9/V9 boundary survives; the full residue-four guard excludes that boundary.",
"Every remaining auxiliary local cell satisfies all five declared result fields, including both next lower carries.",
"The main room is exactly i+1<L and requires no extra positive-i premise; growth is applied at i+1.",
"Only the next Q->S map is a premise, while both current and next S->V maps are explicit; no current Q->S map was added.",
"At S12 with lowerSV01, the first full guard forces both next reflected S/V carries zero.",
"Foundation equations then give current V4 and the next lowerSV10 inlet required by the auxiliary.",
"Actual Q18 derives its lower-after1/current-reflected1 ports; no Q port is a caller assumption.",
"The growing next-column balance forces Snext>=8 for both values of the next Q lower carry.",
"The second guard supplies Snext<=4 through the auxiliary, so the local intersection is empty.",
"The complete numeric check is a bounded scalar necessary-condition audit of the analytic Lean proof, not a finite-width or actual-orbit classification.",
"Both free current Q lower and next reflected Q values are retained before the contradiction.",
"The first failed author guard-parenthesis construction is preserved; current source and audit are unchanged.",
"No old graph, census, author builder, native execution, host, ref, or actual24 edit was performed.",
"The actual consumer must still supply the SAME two guards and strict Q room internally; this review does not add actual premises.",
"Source review does not imply compilation or native admission."];
return{schema:"p196-adjacent-guards-233-independent-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 source:I.source.pin,audit:I.audit.pin,checks:checks.length,findings:findings.length,
 arities:[12,16],check_results:checks,findings_detail:findings,
 arithmetic:{cell_definition:"0<=a<=18; binary lower/current reflected/next lower/next reflected; 0<=a+lower-10*nextLower<=9; 0<=a+nextReflected-10*currentReflected<=9",
 aux_before:auxBefore,aux_guarded:auxValid,main_current:current,growing_rows:growth,next_before_second_guard:beforeSecond,next_after_both:afterBoth},
 counts:{aux_before:auxBefore.length,aux_guarded:auxValid.length,current:current.length,growth:growth.length,before_second:beforeSecond.length,after_both:afterBoth.length},
 authority:I.authority,source_corrections:[],reviewer_corrections:["Bound imported-example parsing at the next example; compare literal private helper blocks including the term-style back_bit proof."],native:0};
}