function adjacentCheck(){
 const rows=[],rejectedRay=[],seen={candidates:0,compatible:0,retained:0,ray:0};
 const mod=x=>x%10,low=(q,c)=>Math.floor((q+c)/10),back=(q,b)=>Math.floor((q+b)/10);
 for(const bm8 of [0,1])for(const m9 of [0,9])for(let m10=0;m10<=18;m10++)for(const bm11 of [0,1])for(let bits=0;bits<16;bits++){
  seen.candidates++;
  const [bk11,bj11,bc11,bb11]=[0,1,2,3].map(i=>(bits>>i)&1),m8=4+9*bm8,cm9=bm8,cm10=low(m9,cm9),bm10=back(m10,bm11),bm9=back(m9,bm10);
  if(back(m8,bm9)!==bm8||mod(m9+cm9)+mod(m8+bm9)!==4)continue;
  const cm11=low(m10,cm10),k10=mod(m10+cm10)+mod(m9+bm10);
  if(k10>18||back(k10,bk11)!==1)continue;
  const j10=mod(k10)+mod(k10+bk11);
  if(back(j10,bj11)!==0)continue;
  const c10=mod(j10+1)+mod(j10+bj11);
  if(back(c10,bc11)!==0)continue;
  const b10=mod(c10)+mod(c10+bc11),bb10=back(b10,bb11),f9=17+bb10,f10=mod(b10+1)+mod(b10+bb11);
  const r={m8,m9,m10,cm9,cm10,cm11,bm8,bm9,bm10,bm11,k10,j10,c10,b10,f9,f10,bk11,bj11,bc11,bb10,bb11,ck11:low(k10,0),cj11:low(j10,1),cc11:low(c10,0),cb11:low(b10,1)};
  seen.compatible++;
  if(!(k10>=9&&k10<=10))throw Error("K10 bounds");
  if(!((m9===0&&cm10===0&&bm9===0)||(m9===9&&cm10===1&&bm9===1)))throw Error("M9 phase");
  if(k10===10&&bk11===1){
   if(!(m9===0&&m10===9&&cm10===0&&bm10===1&&cm11===0&&bm11===1))throw Error("ray inlet");
   const extensions=[];
   for(let m11=0;m11<=18;m11++)for(const bm12 of [0,1])for(const bk12 of [0,1]){
    if(back(m11,bm12)!==bm11)continue;
    const k11=mod(m11+cm11)+mod(m10+bm11);
    if(back(k11,bk12)!==bk11)continue;
    if(!(m11===9&&k11===9&&cm11===0&&bm11===1&&bk11===1))throw Error("ray premise");
    extensions.push({m11,k11,bm12,bk12});
   }
   if(extensions.length===0)throw Error("ray local extension unexpectedly empty");
   rejectedRay.push({row:r,extensions});seen.ray++;continue;
  }
  if(k10===9){
   if(!(j10===9&&c10===9&&b10===18&&f9===18&&f10===17+bb11&&(f10===17||f10===18)&&(m10===9||m10===18)&&r.ck11===0&&r.cj11===1&&r.cc11===0&&r.cb11===1&&bk11===1&&bj11===0&&bc11===0))throw Error("nine branch");
  }else if(!(k10===10&&j10===0&&(c10===1||c10===2)&&b10>=2&&b10<=5&&f9===17&&f10===2*b10+1+bb11&&f10>=5&&f10<=12&&m9===0&&m10===9&&cm10===0&&bm10===1&&cm11===0&&bm11===1&&bk11===0))throw Error("ten branch");
  rows.push(r);seen.retained++;
 }
 if(!rows.some(r=>r.k10===9)||!rows.some(r=>r.k10===10)||!rejectedRay.length)throw Error("missing branch");
 return{status:"PASS_NEW_ADJACENT_ARITHMETIC_ONLY",counts:seen,retained_rows:rows,finite_ray_inlets:rejectedRay,limitations:["Local integer carry equations only; no decimal realization or actual196 occurrence.","The excluded inlet is locally consistent but impossible for the finite admissible growing pair by the separately supplied ray theorem.","No old producer, graph or scalar census was replayed."]};
}

function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),a=P.decl(O.audit.raw,"example");
for(const[n,o]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("full29-source",d.names.length===29&&JSON.stringify(d.names.slice(0,28))===JSON.stringify(p.names),d.names);
ok("only-extra-room",d.domain===p.domain+"\n    (hRoomNext : 11<N)",d.domain);
ok("whole-old28-result",P.compact(P.prop(d.result).left.raw)===P.compact(p.result),pin(p.result));
ok("exact-new-result",P.compact(P.prop(d.result).right.raw)===P.compact(B.extra),B.extra);
ok("literal-full29-audit",P.compact(a.domain)===P.compact(d.domain)&&P.compact(a.result)===P.compact(d.result),pin(a.header));
ok("audit-all29-applied",a.body.includes(B.module+"."+B.endpoint+" "+d.names.join(" ")),d.names);
ok("parent-all28-applied",P.compact(d.body).includes(P.compact(B.parent.endpoint+" m k j c b f N hm hk hj hc hb hRoom hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hLow hBack hMatched hExit hTenEleven")),p.names);
const oldFields=P.spine(P.prop(p.result));ok("old-nine-result-fields",oldFields.length===9,oldFields.length);
ok("old-m8-phase-equality",P.compact(oldFields[2].raw)==="m8=k8-3+9*backCarrymN8",oldFields[2].raw);
ok("old-next-low-matched",P.compact(oldFields[3].raw)==="carrym9=backCarrymN8",oldFields[3].raw);
let eleven=oldFields[7];ok("old-eleven-guard",eleven.kind==="arrow"&&P.compact(eleven.left.raw)==="f7=11",eleven.left.raw);
const ef=P.spine(eleven.right.right);ok("old-corner-twelve-fields",ef.length===12,ef.length);
ok("old-corner-nine-tuple",ef.slice(5,9).map(x=>P.compact(x.raw)).join(",")==="k9=4,j9=9,c9=9,b9=18",ef.slice(5,9).map(x=>x.raw));
ok("old-m9-two-options",P.compact(ef[11].raw)==="m9=0∨m9=9",ef[11].raw);
for(const n of B.helper_names)ok("literal-private-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
ok("only-private-copies",B.helper_names.length===4,B.helper_names);
for(const [n,o] of Object.entries({parent:B.parent.source,ray:B.ray.source,foundation:B.foundation})) {
  ok("dependency-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
}
const foundation=B.foundation.raw;
for(const name of ["carry_bounded","folded_carry_transition","next_column_overflow_interior","next_column_no_overflow","column_equation"])ok("public-Foundation-"+name,new RegExp("(?:theorem|def) "+name+"\\b").test(foundation),name);
const ray=P.decl(B.ray.source.raw,"theorem growing_matched_nine_ray_impossible");
ok("ray-full14",ray.names.length===14,ray.names);
ok("ray-same-pair-map",P.compact(ray.domain).includes("hMap:∀r,r<N→nextColumnsmNr=kr"),ray.domain);
ok("ray-all14-at11",P.compact(d.body).includes(P.compact("GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible m k N 11 hm hk hMGrow hMK hRoomNext hM11 hK11 hML11 hMB11 hOne")),ray.names);
ok("ray-no-new-domain",!d.domain.includes("hOne")&&!d.domain.includes("hM11"),d.names);
for(const q of ["k","j","c","b"]){
 for(let i=8;i<=10;i++){
  const nxt={k:"j",j:"c",c:"b",b:"f"}[q],map={k:"hKJ",j:"hJC",c:"hCB",b:"hBF"}[q];
  const atom="change output "+q+" "+i+" + 10*carry "+q+" "+(i+1)+" = "+q+" "+i+" + carry "+q+" "+i+" at lc_"+q+i;
  ok("literal-low-equation-"+q+i,d.body.includes(atom),atom);
  const bal="change "+nxt+" "+i+" + 10*(carry "+q+" "+(i+1)+" + backCarry "+q+" (N+1) "+i+") = 2*"+q+" "+i+" + carry "+q+" "+i+" + backCarry "+q+" (N+1) "+(i+1)+" at ng_"+q+i;
  ok("actual-NG-balance-"+q+i,d.body.includes(bal)&&d.body.includes("rw ["+map+" "+i+" (by omega)] at ng_"+q+i),bal);
 }
}
for(let i=9;i<=11;i++){
 const bal="change k "+i+" + 10*(carry m "+(i+1)+" + backCarry m N "+(i-1)+") = m "+i+" + m "+(i-1)+" + carry m "+i+" + backCarry m N "+i+" at gm"+i;
 ok("actual-growth-balance-"+i,d.body.includes(bal)&&d.body.includes("rw [hMK "+i+" (by omega)] at gm"+i),bal);
}
ok("room-all-indices",d.domain.includes("(hRoomNext : 11<N)")&&!d.domain.includes("12<N"),"11<N supplies row11 and carry12≤N; reflected bounds are globally valid.");
const hist=B.preventive_context_history;
ok("preventive-delta-history",!!hist&&hist.change.old==="    clear hOld hElevenRows _hTenRows _hBothBack\n"&&hist.change.current==="    try clear hOld hElevenRows _hTenRows _hBothBack\n",hist);
ok("exact-R0-source-inverse",O.source.raw.replace(hist.change.current,hist.change.old)===I.previous_outputs.source.raw,I.previous_outputs.source.pin);
ok("whole-audit-unchanged",O.audit.raw===I.previous_outputs.audit.raw,I.previous_outputs.audit.pin);
ok("R0-full-type-unchanged",P.decl(I.previous_outputs.source.raw,"theorem "+B.endpoint).header===d.header,pin(d.header));
ok("fixed-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>O.source.raw.includes(x)&&O.audit.raw.includes(x)),B.settings);
ok("no-placeholder-or-native",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(O.source.raw),"No new axiom, sorry, admit or native_decide.");
ok("only-two-imports",O.source.raw.match(/^import /gm).length===2,O.source.raw.split("\n").slice(0,2));
ok("whole-old28-conclusion-retained",d.body.includes("refine ⟨hOld,?_⟩"),"Old result is the first full conjunct.");
const extra=P.prop(P.prop(d.result).right.raw);
ok("guards-conclusion-side",extra.kind==="arrow"&&P.compact(extra.left.raw)==="f7=11"&&extra.right.kind==="arrow"&&P.compact(extra.right.left.raw)==="f8=18",B.extra);
const fields=P.spine(extra.right.right);
ok("new-result-nine-fields",fields.length===9,fields.map(x=>x.raw));
const branches=fields[8];ok("two-corner-branches",branches.kind==="or",branches.raw);
ok("nine-branch-fifteen-fields",P.spine(branches.left).length===15,P.spine(branches.left).map(x=>x.raw));
ok("ten-branch-sixteen-fields",P.spine(branches.right).length===16,P.spine(branches.right).map(x=>x.raw));
ok("finite-ray-used-after-derived-inlet",d.body.indexOf("have hK11 : k 11=9")<d.body.indexOf("GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible")&&d.body.includes("have hM11 : m 11=9 := by omega"),"The ray consumes actual derived coefficient/carry equalities.");

const data=adjacentCheck();
ok("adjacent-search-domain-exact",data.counts.candidates===2432,"2 M8 carry phases ×2 M9 values ×19 M10 values ×2 reflected M11 bits ×16 four-row reflected11 bits.");
ok("adjacent-both-survivors",data.retained_rows.some(r=>r.k10===9)&&data.retained_rows.some(r=>r.k10===10),data.counts);
ok("finite-ray-locally-consistent",data.finite_ray_inlets.length>0&&data.finite_ray_inlets.every(r=>r.extensions.length>0),"These are removed only through the supplied finite admissible-pair ray theorem.");
for(const [i,r] of data.retained_rows.entries()){
 const bits=["cm9","cm10","cm11","bm8","bm9","bm10","bm11","bk11","bj11","bc11","bb10","bb11","ck11","cj11","cc11","cb11"];
 ok("retained-binary-"+i,bits.every(k=>r[k]===0||r[k]===1),Object.fromEntries(bits.map(k=>[k,r[k]])));
 ok("retained-complete-branch-"+i,r.k10===9 ?
   r.j10===9&&r.c10===9&&r.b10===18&&r.f9===18&&r.f10===17+r.bb11&&[17,18].includes(r.f10)&&[9,18].includes(r.m10)&&r.ck11===0&&r.cj11===1&&r.cc11===0&&r.cb11===1&&r.bk11===1&&r.bj11===0&&r.bc11===0 :
   r.k10===10&&r.j10===0&&[1,2].includes(r.c10)&&r.b10>=2&&r.b10<=5&&r.f9===17&&r.f10===2*r.b10+1+r.bb11&&r.f10>=5&&r.f10<=12&&r.m9===0&&r.m10===9&&r.cm10===0&&r.bm10===1&&r.cm11===0&&r.bm11===1&&r.bk11===0,r);
}
for(const [i,v]of data.finite_ray_inlets.entries())ok("derived-finite-ray-inlet-"+i,
 v.row.m9===0&&v.row.m10===9&&v.row.cm10===0&&v.row.bm10===1&&v.row.cm11===0&&v.row.bm11===1&&v.row.bk11===1&&v.extensions.every(e=>e.m11===9&&e.k11===9),
 {row:v.row,extensions:v.extensions});

findings.push(
 {id:"old-domain-and-record",text:"The exact28 inherited inputs and entire result are preserved. Only11<N is added to this generic endpoint for the new finite-ray call; a future actual24 attachment must derive it internally."},
 {id:"conclusion-guards",text:"F7=11 and F8=18 remain conclusion-side. No future palindrome, extra reflected carry, arbitrary tail or fixed-width hypothesis is introduced."},
 {id:"source-proof",text:"Four private helper bodies are literal copies of the parent. New arithmetic uses actual Foundation low/reflected equations, actual maps and binary bounds; each numeral carry atom is explicitly normalized."},
 {id:"M9-correlation",text:"Actual growing column9 forces M9+backM9=10*lowM10. The two retained M9 values determine correlated low/reflected bits."},
 {id:"K10-cut",text:"The exact next reflected K inlet gives K10>=9; the growing M/output equations give K10<=10."},
 {id:"nine-arm",text:"K10=9 retains J10=C10=9,B10=18,F9=18,F10=17 or18 and both M10 phases9/18."},
 {id:"ten-arm",text:"K10=10 retains J10=0,C10=1 or2,B10=2..5,F9=17,F10=5..12 and exact M9/M10/carry ports."},
 {id:"ray-scope",text:"The locally consistent Kback11=1 subcase is rejected by the existing full14 finite growing matched-nine ray at11, using the SAME actual M/K and map. It is not rejected by local arithmetic alone."},
 {id:"room",text:"11<N permits every coefficient and map at11 and low carry12; reflected bounds remain valid at12 including equalityN=12."},
 {id:"new-DATA-only",text:"The saved small adjacent checker evaluates only the newly exposed corner. It does not rerun an old producer, graph, classifier or census and does not construct decimal or actual196 histories."},
 {id:"original-proof-history",text:"R0 was genuinely saved. R1 adds only try before an optional clear; public types/audit are unchanged and exact inverse is checked. No native failure is claimed."},
 {id:"wrapper-history",text:"One R1 build-comparison wrapper treated output objects as strings. This was corrected without changing the builder or source input; both complete R1 builds then matched."},
 {id:"source-only",text:"No Lean/native/original/ref operation occurred. This author report is not independent peer approval or native admission."},
 {id:"next-actual-obligation",text:"A later actual24 consumer must recover the SAME M/K/J/C/B/F, old28 assumptions and11<N from the retained stop7 record, preserving its entire parent."}
);
return {
 schema:"p196-eleven-eighteen-matched-next-author-report-v1",
 status:"PASS_SOURCE_ONLY_UNCOMPILED",
 module:B.module,endpoint:B.endpoint,
 checks_passed:checks.filter(x=>x.pass).length,checks_total:checks.length,
 findings_count:findings.length,checks,findings,
 input_sources:{source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,ray:B.ray.source.pin,foundation:B.foundation.pin},
 adjacent_data:data,
 histories:{preventive_context:B.preventive_context_history,build_wrapper:I.wrapper_history},
 native:0
};
}
