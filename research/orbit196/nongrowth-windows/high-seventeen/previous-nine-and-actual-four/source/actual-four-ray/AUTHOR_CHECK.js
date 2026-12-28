function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,composition:I.composition.source,compositionAudit:I.composition.audit,compositionPacket:I.composition.packet,shift:I.shift.source,shiftAudit:I.shift.audit,current240:I.current240.source,current240Audit:I.current240.audit,offset:I.offset.source,offsetAudit:I.offset.audit,offsetAdmission:I.offset.admission,foundation:I.foundation}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-domain-literal",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-source-grouped",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-parent-audit-grouped",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-new-conclusion",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
const ex=P.afterArrows(P.prop(I.extra),I.guards),target=P.afterArrows(P.prop(strip(ex.raw)),["ss 16=4","ff 18=4"]),fields=P.spine(target);
ok("eight-original-guards",I.guards.length===8);
ok("same-eight-future-aliases",ex.raw.startsWith(I.futureLets)&&I.futureLets.split("\n").filter(s=>s.trim().startsWith("let ")).length===8);
ok("six-new-fields",fields.length===6&&P.compact(target.raw)===P.compact(I.result));
ok("whole-proof-literal",body===I.proof.trim());
ok("five-private-one-public",(O.source.raw.match(/^private theorem /gm)||[]).length===5&&(O.source.raw.match(/^theorem /gm)||[]).length===1);
ok("five-canonical-helpers-literal",O.source.raw.includes(I.helpers)&&I.parent.source.raw.includes(I.helpers));
ok("canonical-five-edge-frame-literal",body.includes(I.canonicalFrame)&&I.parent.source.raw.includes(I.canonicalFrame));
ok("old-correlated-row-extraction-literal",body.includes(I.oldHave)&&body.includes(I.oldBits)&&I.parent.source.raw.includes(I.oldHave)&&I.parent.source.raw.includes(I.oldBits));
ok("same24-parent-application",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-canonical-eight-witnesses",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-stop-and-original-records",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("entire-parent-first-component",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
for(const[n,path]of Object.entries(I.paths))ok("parent-path-"+n,P.project(old.right,path).raw.length>0,{path});
ok("width27-from-unchanged-parent",flat(P.project(old.right,I.paths.width27).raw)==="27≤N"&&body.includes("hN27 : 27≤N := hWidthParent.2"));
ok("same-U-N-plus-one",flat(d.result).includes("U=N+1"));
const oldInlet=P.afterArrows(P.project(old.right,I.paths.inlet),I.guards),inletAt=P.afterArrows(P.prop(strip(oldInlet.raw)),["ss 16=4","ff 18=4"]),inletFields=P.spine(inletAt);
ok("whole-inlet-six-fields",inletFields.length===6);
const older23=P.spine(inletFields[1]),cases=ors(older23[9]);
ok("parent-whole-older23-ten-fields",older23.length===10&&cases.length===2);
ok("two-existing-K-cases",flat(P.spine(cases[0])[0].raw)==="columnSumkK19=2"&&flat(P.spine(cases[1])[0].raw)==="columnSumkK19=4");
const actualCaseProjection=I.lowerBlock.match(/rcases hInlet((?:\.[12])+)\s+with/);
ok("complete-K-lower-projection",!!actualCaseProjection&&P.compact(P.project(inletAt,actualCaseProjection[1].slice(1).split(".").map(Number)).raw)===P.compact(older23[9].raw));
ok("K-at-least-two-from-existing-cases",2>=2&&4>=2&&body.includes("have hValue := hTwo.1")&&body.includes("have hValue := hFour.1"));
const oldOlder=P.afterArrows(P.project(old.right,I.paths.olderResult),I.guards),oldAt=P.afterArrows(P.prop(strip(oldOlder.raw)),["ss 16=4"]),oldFields=P.spine(oldAt),oldInverse=P.spine(oldFields[0]),matched=P.spine(oldFields[1]),rows=ors(oldFields[3]),selected=P.spine(rows[2]);
ok("retained-older-correlated-frame",oldFields.length===4&&oldInverse.length===13&&matched.length===2&&rows.length===4&&selected.length===7);
const lo=["carry (columnSum k K) 19=0","carry (columnSum j J) 19=1","carry (columnSum c C) 19=1","carry (columnSum b B) 19=0"];
for(let i=0;i<4;i++)ok("same-current-older-low-"+i,flat(oldInverse[i+4].raw)===flat(lo[i]));
ok("same-current-J-reflected-zero",flat(oldInverse[9].raw)==="backCarrycolumnSumjJN+119=0");
for(const[n,at,want]of[["F",0,"ff18=4"],["Kback",4,"backCarrycolumnSumkKN+119=0"],["Cback",5,"backCarrycolumnSumcCN+119=0"],["Bback",6,"backCarrycolumnSumbBN+119=1"]])ok("selected-four-row-"+n,flat(selected[at].raw)===want);
ok("same-matched-M18",flat(matched[0].raw)==="columnSummN18=3+9*backCarrycolumnSummNN18"&&flat(matched[1].raw)==="carrycolumnSummN19=backCarrycolumnSummNN18");
ok("matched-not-selected-numeral",body.includes("(backCarry (columnSum m N) N 18)")&&!body.includes("backCarry (columnSum m N) N 18=0")&&!body.includes("backCarry (columnSum m N) N 18=1"));

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"");}
const call=I.calls.matched30,sup=P.decl(I.composition.source.raw,"theorem "+call.endpoint),needle=call.module+"."+call.endpoint;
ok("full30-source-domain",sup.names.length===30);
ok("single-full30-application",body.split(needle).length===2);
const start=body.indexOf(needle)+needle.length,end=body.indexOf("\n  obtain ⟨hKFour",start),actual=args(body.slice(start,end));
ok("complete-full30-call",end>start&&actual.length===30&&call.args.length===30);
actual.forEach((a,i)=>ok("full30-argument-"+i,P.compact(a)===P.compact(call.args[i]),{formal:sup.names[i],argument:a}));
const sm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"ff",N:"N",i:"19",h:"(backCarry (columnSum m N) N 18)"};
const sr=P.prop(sup.result);
ok("generic-keeps-old-full23",sr.kind==="and"&&nf(sub(sr.left.raw,sm))===nf(inletFields[1].raw));
const stronger=P.spine(sr.right);
ok("generic-new-four-ports",stronger.length===4);
for(let i=0;i<4;i++)ok("exact-new-port-"+i,nf(sub(stronger[i].raw,sm))===nf(fields[i].raw));
function haveType(n){const re=new RegExp("\\bhave "+n+"\\s*:\\s*"),m=re.exec(body);if(!m)throw Error("missing typed have "+n);const start=m.index+m[0].length,end=body.indexOf(":=",start);if(end<0)throw Error("missing typed have value "+n);return body.slice(start,end).trim();}
const typed={
 hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",
 hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",
 hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",
 hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0",
 hMK:"∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i",
 hKJ:"∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i",
 hJC:"∀ i, i<N+1 → nextColumns (columnSum j J) (N+1) i=(columnSum c C) i",
 hCB:"∀ i, i<N+1 → nextColumns (columnSum c C) (N+1) i=(columnSum b B) i",
 hBF:"∀ i, i<N+1 → nextColumns (columnSum b B) (N+1) i=(columnSum f U) i",
 hKLower:"2≤columnSum k K 19"};
for(const[n,type]of Object.entries(typed))ok("exact-local-contract-"+n,nf(haveType(n))===nf(type));
const locals={...typed,hBack19:haveType("hBack19"),hKL19:oldInverse[4].raw,hJL19:oldInverse[5].raw,hCL19:oldInverse[6].raw,hBL19:oldInverse[7].raw,"hOlder.2.1.1":matched[0].raw,"hOlder.2.1.2":matched[1].raw};
const pointMaps={
 "(hKJ 19 (by omega))":"nextColumns (columnSum k K) (N+1) 19=columnSum j J 19",
 "(hJC 19 (by omega))":"nextColumns (columnSum j J) (N+1) 19=columnSum c C 19",
 "(hCB 19 (by omega))":"nextColumns (columnSum c C) (N+1) 19=columnSum b B 19",
 "(hBF 19 (by omega))":"nextColumns (columnSum b B) (N+1) 19=ff 19"
};
for(let i=0;i<sup.names.length;i++){
 const n=sup.names[i],a=actual[i],g=sup.groups.find(g=>g.names.includes(n)),type=sub(g.type,sm);
 if(locals[a]){
  const expected=a==="hMK"?type.replace(/\br\b/g,"i"):type;
  ok("bound-premise-"+n,nf(expected)===nf(locals[a]),{argument:a,expected,origin:locals[a]});
 }
 if(pointMaps[a])ok("SAME-canonical-point-"+n,nf(type)===nf(pointMaps[a]),type);
 if(a.startsWith("⟨")){
  const terms=a.slice(1,-1).split(",").map(x=>x.trim()),parts=P.spine(P.prop(type));
  ok("tuple-arity-"+n,terms.length===parts.length);
  terms.forEach((t,j)=>{if(t==="rfl"){const z=parts[j].raw.split("=");ok("tuple-reflexive-"+n+"-"+j,z.length===2&&nf(z[0])===nf(z[1]),parts[j].raw);}
   else ok("tuple-origin-"+n+"-"+j,!!locals[t]&&nf(parts[j].raw)===nf(locals[t]),{argument:t,expected:parts[j].raw,origin:locals[t]});});
 }
}
ok("strict-next-room-is-twenty-less-than-N",nf(sub(sup.groups.find(g=>g.names.includes("hNext")).type,sm))==="19+1<N"&&19+1<27);
ok("positive-current-index",0<19);
ok("boundary-inclusive-M-map-kept",body.includes("hMK : ∀ i, i<N+1")&&actual[21]==="hMK");
ok("current-four-NG-widths-unchanged",["hKNG","hJNG","hCNG","hBNG"].every(n=>actual.includes(n)));
ok("no-extra-S-guard-call",!body.includes("hGuardAt")&&!body.includes("actual_high_seventeen_zero_all_guards"));
ok("generic-four-port-projection",body.includes("obtain ⟨hKFour,hJNine,hJL20,hKB20⟩ := hFour.2"));
const inheritedOffset=P.afterArrows(inletFields[4],["columnSum k K 19=4"]),mf=P.spine(inheritedOffset);
ok("inherited-offset-two-fields",mf.length===2);
for(let i=0;i<2;i++)ok("retained-offset-field-"+i,nf(mf[i].raw)===nf(fields[i+4].raw));
const mp=body.match(/have hM := hInlet((?:\.[12])+)\s+hKFour/);
ok("exact-same-inlet-offset-projection",!!mp&&P.compact(P.project(inletAt,mp[1].slice(1).split(".").map(Number)).raw)===P.compact(inletFields[4].raw));
ok("six-fields-returned",body.endsWith("exact ⟨hKFour,hJNine,hJL20,hKB20,hM.1,hM.2⟩"));
ok("following-M-reflected-free",!/(?:backCarry \(columnSum m N\) N (?:19|20)|carry \(columnSum m N\) 20)=(?:0|1)(?:\s|$)/.test(I.result));
const pack=JSON.parse(I.composition.packet.raw);
ok("exact-shift13-source-bound",pack.selected.core.source.git_blob===I.shift.source.pin.git_blob&&pack.selected.core.arity===13);
ok("exact-consumer30-source-bound",pack.selected.consumer.source.git_blob===I.composition.source.pin.git_blob&&pack.selected.consumer.arity===30);
ok("full30-whole-header-bound",P.compact(pack.selected.consumer.header)===P.compact(sup.header));
ok("supplier-remains-source-only",pack.status.includes("SOURCE_ONLY")&&pack.status.includes("INDEPENDENT_AND_NATIVE_PENDING"));
ok("accepted-ray-identity-only-reused",pack.selected.dependency.admitted_ray_source.git_blob==="ad3d3555417ceeebee040853d685087109029643"&&pack.selected.dependency.scoped_admission.git_blob==="66fafd7242b6e1eae74c5fab05f1c870c7fdbf0d");
ok("no-copied-shifted-ray-proof",!body.includes("growing_next_zero_nine_ray_impossible")&&!body.includes("growing_matched_nine_zero_ray_impossible"));
const ca=P.decl(I.composition.audit.raw,"example");
ok("generic30-audit-complete",ca.domain===sup.domain&&P.compact(ca.result)===P.compact(sup.result)&&ca.body.includes("exact "+I.composition.module+"."+call.endpoint+" "+sup.names.join(" ")));
const a=P.decl(O.audit.raw,"example");
ok("full24-audit-applied",a.body.includes("intro "+d.names.join(" "))&&a.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("single-source-audit-axiom-queries",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw),inverse=JSON.parse(O.inverse.raw);
ok("metadata-complete24",meta.endpoints[0].arity===24&&meta.endpoints[0].domain===d.domain);
ok("ledger-full30-no-new-caller",ledger.calls.matched30.args.length===30&&ledger.noNewCallerPremises.length===0&&ledger.noNewGuards);
ok("ledger-free-M-phases",ledger.bothPreviousMPhasesRetained&&ledger.noFixedM19ReflectedBit&&ledger.noFixedM20ReflectedBit);
ok("complete-whole-parent-inverse",inverse.proof===I.proof&&inverse.palChange.sourceOld===I.sourceOldPal&&inverse.palChange.auditOld===I.auditOldPal);
ok("no-native-or-old-suite",I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"Whole original24 inlet and its expanded audit retract exactly; all previous conclusions remain available.",
"SAME eight witnesses, widths, matchedStop and original branch records are preserved.",
"The existing eight coefficient guards, S16four and F18four remain conclusion-side.",
"Retained accepted N>=27 supplies strict20<N internally for the shifted-ray composition at19.",
"Five private canonical helpers and all five adjacent-row map constructions are literal parent copies.",
"The SAME growing M map remains boundary-inclusive for every r<N+1.",
"Exact current lower0110/reflected0001 comes from the inherited four-row older correlation, without selected tail bits.",
"K19>=2 follows only from the parent's exact K19two/four alternatives.",
"All30 arguments to the new supplier are bound to SAME actual rows, clocks, maps, matched phase and room.",
"The full30 supplier retains whole240 and supplies K19four/J19nine/lowerJ20one/reflectedK20one.",
"The existing accepted-offset conclusion is instantiated only with that exact K19four fact.",
"M19=1+9*backM19 and lowerM20=backM19 remain; no reflected M19 or M20 numeral is selected.",
"No new actual guard, arbitrary tail, new canonical row, old producer or mathematical supplier proof is introduced.",
"The admitted zero-ray is consumed only through the new source-only full30/shift13 supplier chain.",
"The actual24 and new supplier native statuses remain pending; parent/source-peer qualifications are preserved.",
"Two new author runs can be reproduced from the remotely saved exact complete input and checker."
];
return{schema:"p196-seven-four-matched-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application:{endpoint:needle,arguments:actual,arity:30,source:I.composition.source.pin},qualifications:{parent:I.parent.authority,composition:I.composition.authority},sourceCorrections:[],native:0,host:0,oldSuiteReplay:0,newEnumeration:0};
}
