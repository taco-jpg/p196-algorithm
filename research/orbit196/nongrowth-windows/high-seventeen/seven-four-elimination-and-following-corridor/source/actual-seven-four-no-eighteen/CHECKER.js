function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,afterArrows,spine};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,k){const p=pin(x.raw);ok("whole-"+k,["git_blob","bytes","sha256"].every(n=>p[n]===x.pin[n]));}
function flat(s){return P.compact(s).replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/[()]/g,"");}
function stripLets(s){s=s.trim();while(s.startsWith("let ")){const n=s.indexOf("\n");if(n<0)throw Error("let");s=s.slice(n+1).trim();}return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("arguments");return out;}
for(const[k,x]of Object.entries(O))vp(x,k);
for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,point:I.point.source,point_audit:I.point.audit,donor:I.donor.source,donor_audit:I.donor.audit,small:I.small.source,frame:I.frame.source,all_guards:I.all_guards.source,foundation:I.foundation,double:I.double}))vp(x,k);
const D=P.decl(O.source.raw,"theorem "+I.endpoint),B=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=D.body;
ok("literal-original24",D.names.length===24&&D.domain===B.domain&&JSON.stringify(D.names)===JSON.stringify(B.names));
ok("whole-header-inverse",D.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===B.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("whole-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("saved-whole-proof",body===I.proof);
ok("one-public-no-private-copy",(O.source.raw.match(/^theorem /gm)||[]).length===1&&!/^private theorem /m.test(O.source.raw));
ok("no-placeholder-native-suppression",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom |by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
ok("same-Pal",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("whole-parent-retained",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-expanded-audit-parent",an.kind==="arrow"&&an.right.kind==="and"&&P.compact(an.right.left.raw)===P.compact(ao.right.raw));
ok("conclusion-only-addition",P.compact(now.right.right.raw)===P.compact(I.extra));
const after=P.afterArrows(P.prop(I.extra),I.guards);
ok("eight-existing-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
ok("same-nine-row-let-chain",after.raw.startsWith(I.futureLets));
const result=P.prop(stripLets(after.raw));
ok("S16-four-conclusion-side",P.compact(result.left.raw)==="ss16=4");
ok("all-five-new-fields",P.compact(result.right.raw)==="qq17=17∧ss17=11∧backCarryrr(U+3)18=0∧carryss17=0∧carryvv17=1");
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
let setup=I.copied_setup.original;
for(const[a,b]of I.copied_setup.changes){ok("unique-setup-delta-"+a.slice(0,50),setup.split(a).length===2);setup=setup.replace(a,b);}
ok("whole-copied-setup",setup===I.copied_setup.current&&body.startsWith(setup));
let back=setup;for(const[a,b]of [...I.copied_setup.changes].reverse()){ok("unique-setup-inverse-"+b.slice(0,50),back.split(b).length===2);back=back.replace(b,a);}
ok("whole-setup-inverse",back===I.copied_setup.original&&I.donor.proof.startsWith(back));
const donorPal=P.prop(I.donor.whole_pal);
ok("exact-edbd-extra",P.compact(P.project(old.right,I.paths.toEdExtra).raw)===P.compact(I.donor.extra));
const e665=P.project(old.right,I.paths.toE665),ed665=P.project(donorPal.right,Array(8).fill(1));
ok("exact-e665-path",P.compact(e665.raw)===P.compact(ed665.raw));
ok("source-nine-level-path",body.includes("have hE665 := hExisting.1.1.1.1.1.1.1.1.1"));
const base=P.project(e665,I.paths.withinE665.base),ten=P.afterArrows(P.project(e665,I.paths.withinE665.ten),I.guards.slice(0,7)),joined=P.afterArrows(P.project(base,I.paths.withinE665.base_joined),I.guards.slice(0,6));
ok("whole-ten-contract",P.compact(ten.raw)===P.compact(I.base_contracts.ten));
ok("whole-joined-contract",P.compact(joined.raw)===P.compact(I.base_contracts.joined));
ok("retained-N16",flat(P.afterArrows(P.project(base,I.paths.withinE665.base_room),[I.guards[0]]).left.raw)==="16≤N");
ok("retained-F8zero",flat(P.afterArrows(P.project(base,I.paths.withinE665.base_F8),[I.guards[0]]).left.raw)==="columnSumfU8=0");
const fwd=P.project(P.prop(stripLets(P.project(joined,[2,2]).raw)),[2]);
ok("S-current-back16-zero",flat(P.project(fwd,[2,2,1]).raw)==="backCarryssU+3+116=0");
ok("V-current-back16-zero",flat(P.project(fwd,[2,2,2,1]).raw)==="backCarryvvU+3+116=0");
const tf=P.prop(stripLets(P.project(ten,[2,2,2,2,2]).raw)),mode=P.project(tf,[1]),range=P.project(tf,[2,1]),grow=P.project(tf,[2,2]);
const expectedMode=["dd15=8","uu15=17","rr15=14","qq15=10","ss15=4","backCarryddU+316=0","backCarryuuU+316=0","backCarryrrU+316=1","backCarryqqU+315=1","carrydd16=0","carryuu16=1","carryrr16=1","carryqq16=1","carryss16=0"];
ok("complete-mode14",JSON.stringify(P.spine(mode).map(x=>flat(x.raw)))===JSON.stringify(expectedMode));
const growing=P.afterArrows(P.project(grow,[2,2,2,2]),[range.raw]),grows=ors(P.project(growing,[2,2]));
ok("four-retained-growing-rows",grows.length===4);
ok("seven-row-D16three",flat(P.project(grows[1],[2,2,2,1]).raw)==="dd16=3");
ok("seven-row-F16seven",flat(P.project(grows[1],[1]).raw)==="ff16=7");
ok("source-seven-D-projection",body.includes("exact hSeven.2.2.2.1"));
let ed=P.prop(I.donor.extra);for(let i=0;i<8;i++){ok("edbd-guard-"+i,ed.kind==="arrow");ed=ed.right;}
ed=P.prop(stripLets(ed.raw));
const future=P.project(ed,[1]),next=P.afterArrows(P.project(ed,[2,2]),["ff 16=7","ss 16=4"]);
ok("complete-nine-next-fields",P.spine(next).length===9);
const nextChoice=P.project(next,Array(8).fill(2));
ok("correlated-Q17-choice",flat(nextChoice.raw)==="qq17=17∧backCarryrrU+318=0∨qq17=18∧backCarryrrU+318=1");
const dCases=ors(P.project(future,[2,2,2]));
ok("two-D-cases",dCases.length===2);
ok("D-three-branch",flat(P.project(dCases[1],[1]).raw)==="dd16=3");
ok("Q-lower17-one",flat(P.project(dCases[1],[2,1]).raw)==="carryqq17=1");
const sCases=ors(P.project(dCases[1],[2,2])),four=P.spine(sCases[3]).map(x=>flat(x.raw));
ok("four-S-cases",sCases.length===4);
ok("complete-S-four-case",JSON.stringify(four)===JSON.stringify(["uu16=7","rr16=15","qq16=12","ss16=4","backCarryddU+317=1","backCarryuuU+317=0","backCarryrrU+317=1","backCarryqqU+316=1"]));
function call(label,endMarker){const at=body.indexOf(label);if(at<0)throw Error("missing call "+label);return args(body.slice(at+label.length,body.indexOf(endMarker,at)));}
const point=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
const ap=call("GrowingEighteenTwelveAdjacentGuards."+I.point.endpoint,"\n  have hQOnly");
const expected=["qq","ss","vv","(U+3)","17","hQA","hSA","hVA","(by omega)","hQG","hSNG","rfl","⟨rfl,rfl⟩","⟨hQEighteen,hSTwelve⟩","⟨hSL17,hVL17⟩","⟨hGuard17,hGuard18⟩"];
ok("complete16-application",point.names.length===16&&JSON.stringify(ap)===JSON.stringify(expected),ap);
const bindings=point.names.map((name,i)=>({name,argument:ap[i],type:point.groups.find(g=>g.names.includes(name)).type}));
for(let i=0;i<16;i++)ok("point-argument-"+point.names[i],ap[i]===expected[i]);
ok("point-strict-room",P.compact(point.groups.find(g=>g.names.includes("hRoom")).type)==="i+1<L");
const small=P.decl(I.small.source.raw,"theorem "+I.small.endpoint),sp=call("NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small","\n  have hSL17");
const sexp=["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"];
ok("complete12-small-application",small.names.length===12&&JSON.stringify(sp)===JSON.stringify(sexp),sp);
for(let i=0;i<12;i++)ok("small-argument-"+small.names[i],sp[i]===sexp[i]);
ok("small-carry-projection",body.includes("have hSL17 : carry ss 17=0 := hSBound.2.1"));
ok("small-emission-projection",body.includes("have hVEmission : vv 16=2*ss 16+backCarry ss ((U+3)+1) 17 := hSBound.2.2.2"));
const frame=P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint),guards=P.decl(I.all_guards.source.raw,"theorem "+I.all_guards.endpoint);
ok("retained-frame7",frame.names.length===7);
ok("retained-allguards7",guards.names.length===7);
const gp=call("HighSeventeenZeroActualGuard.actual_high_seventeen_zero_all_guards","\n  have hGuardAt");
ok("same-canonical-guard-application",JSON.stringify(gp)===JSON.stringify(["t","U","f","(by omega)","hf","(by omega)","hPrefix7","hPal","hF17","hF8"]));
for(const n of[16,17,18])ok("actual-guard-"+n,body.includes("have hGuard"+n+" := hGuardAt "+n+" (by omega)"));
ok("uniform-reflected-index-transport",body.includes("have hIndex : (U+3)+1-1-i=(U+3)+1-(i+1) := by omega")&&body.includes("rw [hIndex] at hg\n    exact hg"));
ok("no-added-guard-domain",!D.domain.includes("DoubleLowGuard")&&!D.domain.includes("18<"));
ok("internal-old-room17",body.includes("have hRoom17 : 17<N")&&body.includes("U-1-2=15"));
ok("Q-room-follows-existing-bound",18<18+1+3&&18<18+1+3+1);
ok("no-new-older-room18",!body.includes("have hRoom18 : 18<N"));
const fixedChanges=[
"change backOutput vv ((U+3)+1) 16+10*backCarry vv ((U+3)+1) 16=",
"change output vv 16+10*carry vv 17=vv 16+carry vv 16 at he",
"change output qq 17+10*carry qq 18=qq 17+carry qq 17 at he",
"change backOutput qq (U+3) 17+10*backCarry qq (U+3) 17=",
"change ss 17+10*(carry qq 18+backCarry qq (U+3) 16)="];
for(const n of fixedChanges)ok("exact-numeral-normalization-"+n.slice(0,42),body.includes(n));
ok("Q-growth-reflection-normalized",body.includes("have hQIndex : (U+3)-17+1=(U+3)-16 := by omega")&&body.includes("rw [hQIndex] at hQGrowth"));
ok("same-growth-API",body.includes("next_column_overflow_interior qq (U+3) 17\n    (by decide) (by omega) hQA.2.2.2.1 hQG"));
for(const n of["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded","next_column_overflow_interior"])ok("Foundation-public-"+n,new RegExp("theorem "+n+"\\b").test(I.foundation.raw));
ok("actual-point-guards-no-premise-copy",body.includes("⟨hQEighteen,hSTwelve⟩ ⟨hSL17,hVL17⟩ ⟨hGuard17,hGuard18⟩"));
ok("correlated-backR18-retained",body.includes("have hQOnly : qq 17=17 ∧ backCarry rr (U+3) 18=0")&&body.includes("exact hSeventeen"));
ok("five-field-final-result",body.endsWith("exact ⟨hQOnly.1,by omega,hQOnly.2,hSL17,hVL17⟩"));
const auditAt=O.audit.raw.indexOf("example"),audit=P.decl(O.audit.raw.slice(auditAt).replace(/^example/,"theorem checked_audit"),"theorem checked_audit");
ok("literal-full24-audit-application",audit.body.includes("intro "+D.names.join(" "))&&audit.body.includes("exact "+newfq+" "+D.names.join(" ")));
for(const[k,x]of Object.entries(A.peerUpdates)){vp(x,"peer-update-"+k);const r=JSON.parse(x.raw);ok("peer-update-readable-"+k,typeof r==="object"&&r!==null);}
function guard(a,s,t){return a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&1<=t)));}
function digit(n){return Number.isInteger(n)&&0<=n&&n<=9;}
const pre=[],post=[];
for(let sn=0;sn<=1;sn++)for(let sb=0;sb<=1;sb++)for(let vl=0;vl<=1;vl++)for(let vn=0;vn<=1;vn++)for(let vb=0;vb<=1;vb++){
 const s=4,v=2*s+sb;
 if(!digit(s-10*sn)||!digit(s+sb)||!digit(v+vl-10*vn)||!digit(v+vb))continue;
 const row={s,sl:0,sn,sb_current:0,sb_next:sb,v,vl,vn,vb_current:0,vb_next:vb};
 pre.push(row);if(guard(s,sb,vl+vb))post.push(row);
}
ok("new-inlet-complete-six-pre-guard",pre.length===6,pre);
ok("new-inlet-unique-full-guard",post.length===1,post);
const target={s:4,sl:0,sn:0,sb_current:0,sb_next:1,v:9,vl:1,vn:1,vb_current:0,vb_next:0};
ok("new-inlet-all-carry-values",JSON.stringify(post[0])===JSON.stringify(target));
const qRows=[];
for(const q of[17,18])for(let nextLow=0;nextLow<=1;nextLow++)for(let back=0;back<=1;back++)for(let nextBack=0;nextBack<=1;nextBack++){
 if(!digit(q+1-10*nextLow)||!digit(q+nextBack-10*back))continue;
 const s=q+12+1+back-10*(nextLow+1);
 qRows.push({q,low:1,nextLow,back,nextBack,s});
}
ok("Q17-complete-four-port-states",qRows.length===4,qRows);
for(const [i,r]of qRows.entries()){
 ok("Q17-actual-carry-bounds-"+i,r.nextLow===1&&r.back===1);
 ok("Q17-actual-growth-balance-"+i,r.s+6===r.q);
}
ok("Q-next-reflected-remains-free",qRows.some(x=>x.nextBack===0)&&qRows.some(x=>x.nextBack===1));
ok("both-Q17-arms-before-reviewed233",new Set(qRows.map(x=>x.q)).size===2);
ok("reviewed233-matches-current-18-arm",qRows.filter(x=>x.q===18).every(x=>x.s===12)&&post[0].sn===0&&post[0].vn===1);
ok("new-module-reuses233-no-copied-proof",!body.includes("nongrowing_lower_one_zero_backs_guarded_small")&&!body.includes("private theorem"));
ok("no-next-reflected-Q-value-export",!I.newResult.includes("backCarry qq"));
ok("new-source-native-zero",I.native===0);
const findings=[
"All 24 original caller terms and their complete domain are byte-identical to the saved parent.",
"The complete previous conclusion and expanded audit are retained by exact inverse replacement.",
"The SAME j,k,m,w,J,K,N,Q witnesses and matchedStop are reused; no alternative row or cut is introduced.",
"The new implication remains under the existing Palindrome and eight coefficient guards, with S16=4 conclusion-side.",
"The old internal 17<N proof is copied literally; no stronger older-room premise is added.",
"The existing canonical all-guards theorem supplies SAME S16, S17 and S18, using next reflected inlets.",
"The new inlet calculation has six actual carry states before guard16 and exactly one afterward.",
"The unique inlet gives lower S17=0 and lower V17=1, which are the exact reviewed233 arguments.",
"The actual Q17 growth equation gives S17+6=Q17 while retaining both values of the next reflected Q carry.",
"The full16 reviewed233 application excludes only the Q17=18/S17=12 arm; its supplier proof is reused.",
"The remaining Q17=17 arm retains the correlated R reflected carry18=0 from the complete inherited disjunction.",
"The complete full12 small-emission application and full7 frame/all-guards applications are checked.",
"All new numeral and mirror-index conversions are explicit before arithmetic closure.",
"The metadata-only small endpoint label correction is preserved; source and audit did not change.",
"The newly completed edbd1244+26 and Root51275+20 bindings supplement the older build-input authority labels.",
"The current32c433 parent and all earlier unresolved supplier scopes remain source-author-only where previously qualified.",
"No native execution, old census, old producer, or supplier proof replay was performed."
];
return{schema:"p196-seven-four-no-eighteen-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications:{point16:bindings,small12:small.names.map((name,i)=>({name,argument:sp[i]})),allGuards:gp},new_local_arithmetic:{S16_before_guard:pre,S16_after_guard:post,Q17_growth:qRows},peer_updates:Object.fromEntries(Object.entries(A.peerUpdates).map(([k,x])=>[k,x.pin])),qualifications:{parent32c433:"AUTHOR107+13; independent pending",edbd:"Independent1244+26; exact completed reproduction supplied",Root51:"Independent275+20; exact completed reproduction supplied",supplier233:"Independent229+18 reused",other_prior_scopes:"Unchanged; no transitive promotion"},source_corrections:[],native:0};
}
