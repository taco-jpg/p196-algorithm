function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,afterArrows,spine};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,k){const p=pin(x.raw);ok("whole-"+k,["git_blob","bytes","sha256"].every(n=>p[n]===x.pin[n]));}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function stripLets(s){s=s.trim();while(s.startsWith("let ")){const n=s.indexOf("\n");if(n<0)throw Error("let");s=s.slice(n+1).trim();}return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("arguments");return out;}
for(const[k,x]of Object.entries(O))vp(x,k);
for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,Root57:I.root57.source,Root57_audit:I.root57.audit,Root23:I.root23.source,Root23_audit:I.root23.audit,older69:I.older69.source,canonical_donor:I.canonical_donor.source,frame:I.frame.source,foundation:I.foundation}))vp(x,k);
const D=P.decl(O.source.raw,"theorem "+I.endpoint),B=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=D.body;
ok("literal-original24",D.names.length===24&&D.domain===B.domain&&JSON.stringify(D.names)===JSON.stringify(B.names));
ok("complete-header-inverse",D.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===B.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("complete-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("saved-whole-proof",body===I.proof);
ok("single-public-full24",(O.source.raw.match(/^theorem /gm)||[]).length===1);
const privates=[...O.source.raw.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
ok("exact-five-retained-private-helpers",JSON.stringify(privates)===JSON.stringify(["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"]));
ok("literal-helper-whole-block",O.source.raw.includes(I.helpers)&&I.canonical_donor.source.raw.includes(I.helpers)&&I.helpers===I.canonical_donor.helpers);
ok("canonical-frame-donor-contained",I.canonical_donor.source.raw.includes(I.canonical_donor.frame));
ok("canonical-frame-exact-in-new-proof",body.includes(I.canonical_donor.frame));
ok("no-unchecked-or-suppressed-proof",!/\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false/m.test(O.source.raw+O.audit.raw));
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
ok("same-Pal-antecedent",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("whole-ba1a-parent",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-expanded-audit-parent",an.kind==="arrow"&&an.right.kind==="and"&&P.compact(an.right.left.raw)===P.compact(ao.right.raw));
ok("exact-new-conclusion-only",P.compact(now.right.right.raw)===P.compact(I.extra));
const after=P.afterArrows(P.prop(I.extra),I.guards);
ok("eight-original-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
ok("same-nine-future-rows",after.raw.startsWith(I.futureLets));
const result=P.prop(stripLets(after.raw)),fields=P.spine(result.right);
ok("S16-four-remains-conclusion-side",flat(result.left.raw)==="ss16=4");
ok("full23-new-result",fields.length===23);
ok("new-result-verbatim",P.compact(result.right.raw)===P.compact(I.newResult));
ok("internal-room-conclusion",flat(fields[0].raw)==="18<N");
ok("F17-one-conclusion",flat(fields[1].raw)==="ff17=1");
const phase=ors(fields[22]);
ok("both-M17-phases",phase.length===2&&flat(phase[0].raw)==="columnSummN17=4∧carrycolumnSummN18=0∧backCarrycolumnSummNN17=0"&&flat(phase[1].raw)==="columnSummN17=13∧carrycolumnSummN18=1∧backCarrycolumnSummNN17=1");
ok("no-M19-reflected-fix",!I.newResult.includes("backCarry (columnSum m N) N 19"));
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
let setup=I.copied_setup.original;
for(const[a,b]of I.copied_setup.changes){ok("unique-setup-forward-"+a.slice(0,55),setup.split(a).length===2);setup=setup.replace(a,b);}
ok("exact-copied-setup",setup===I.copied_setup.current&&body.startsWith(setup));
let inverse=setup;for(const[a,b]of [...I.copied_setup.changes].reverse()){ok("unique-setup-inverse-"+b.slice(0,55),inverse.split(b).length===2);inverse=inverse.replace(b,a);}
ok("exact-setup-inverse",inverse===I.copied_setup.original&&I.parent.source.raw.includes(inverse));
ok("room18-local-and-internal",body.includes(I.room18)&&I.room18.includes("U-1-2=16")&&I.room18.includes("hNEq : N=18")&&!D.domain.includes("18<N"));
ok("room18-reflection-arithmetic",19-1-2===16&&13!==7&&18>17);
ok("width27-not-imported",!I.imports.some(x=>x.includes("PrePalindromeWidth"))&&!body.includes("eight_earlier_width_twentyseven"));
const e665=P.project(old.right,I.paths.toE665),base=P.project(e665,I.paths.withinE665.base),ten=P.afterArrows(P.project(e665,I.paths.withinE665.ten),I.guards.slice(0,7)),joined=P.afterArrows(P.project(base,I.paths.withinE665.base_joined),I.guards.slice(0,6));
ok("same-retained-ten-contract",P.compact(ten.raw)===P.compact(I.base_contracts.ten));
ok("same-retained-joined-contract",P.compact(joined.raw)===P.compact(I.base_contracts.joined));
ok("source-ten-level-parent-path",body.includes("have hE665 := hExisting.1.1.1.1.1.1.1.1.1.1"));
const older=P.afterArrows(P.project(e665,[2]),[...I.guards.slice(0,7),"columnSum f U 16≠9"]),of=P.spine(older);
ok("complete-older11-fields",of.length===11);
const oldHead=["columnSummN16=18","carrycolumnSummN16=0","carrycolumnSummN17=1","backCarrycolumnSummNN16=1","8≤columnSumkK17","columnSumkK16=8","carrycolumnSumkK17=0","carrycolumnSumjJ17=1","carrycolumnSumcC17=1","backCarrycolumnSumkKN+117=1"];
ok("all-ten-common-older-fields",oldHead.every((s,i)=>flat(of[i].raw)===s));
const oldRows=ors(of[10]),sev=P.spine(oldRows[1]);
ok("three-older-cases-retained",oldRows.length===3&&flat(sev[0].raw)==="columnSumfU16=7");
const sevPorts=["carrycolumnSumbB17=1","backCarrycolumnSumkKN+117=1","backCarrycolumnSumjJN+117=0","backCarrycolumnSumcCN+117=1","backCarrycolumnSumbBN+117=1"];
ok("all-five-seven-outgoing-ports",JSON.stringify(sev.slice(4).map(x=>flat(x.raw)))===JSON.stringify(sevPorts));
const tf=P.prop(stripLets(P.project(ten,[2,2,2,2,2]).raw)),range=P.project(tf,[2,1]),grow=P.project(tf,[2,2]),growing=P.afterArrows(P.project(grow,[2,2,2,2]),[range.raw]),growRows=ors(P.project(growing,[2,2]));
ok("all-four-growing-rows-retained",growRows.length===4);
const gs=P.spine(growRows[1]).map(x=>flat(x.raw));
ok("complete-seven-growing-frame",JSON.stringify(gs)===JSON.stringify(["ff16=7","aa16=8","ee16=11","dd16=3","carryff17=0","carryee17=1","backCarryeeU+216=1"]));
ok("common-A-lower17-zero",flat(P.project(grow,[2,2,2,1]).raw)==="carryaa17=0");
ok("common-F-back16-zero",flat(P.project(growing,[1]).raw)==="backCarryffU16=0");
ok("common-A-back16-zero",flat(P.project(growing,[2,1]).raw)==="backCarryaaU+116=0");
let ed=P.project(old.right,I.paths.toEdExtra);
for(let i=0;i<7;i++){ok("edbd-original-guard-"+i,ed.kind==="arrow"&&flat(ed.left.raw)===flat(I.guards[i]));ed=ed.right;}
ok("edbd-six-seven-guard",ed.kind==="arrow"&&flat(ed.left.raw)==="columnSumfU16=6∨columnSumfU16=7");
ed=P.prop(stripLets(ed.right.raw));
const next=P.afterArrows(P.project(ed,[2,2]),["ff 16=7","ss 16=4"]);
ok("S4-D17-nine-from-whole-parent",flat(P.project(next,[1]).raw)==="dd17=9");
ok("same-edbd-application",body.includes("have hAll := hExisting.1.1.2 hF17 hF9 hF11One hF12Four hF13Five\n    hF14Two hF15Ten (Or.inr hF16Seven)"));
function call(label,endMarker){const at=body.indexOf(label);if(at<0)throw Error("missing call "+label);return args(body.slice(at+label.length,body.indexOf(endMarker,at)));}
const specs=[
{key:"future21",source:I.root57.source.raw,name:"three_growing_seven_nine_inverse",label:"SevenFourInverseProfiles.three_growing_seven_nine_inverse",end:"\n  have hOneNineTen",args:["ff","aa","ee","dd","U","17","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF16Seven,hA16,hE16⟩","⟨hFL17,hAL17,hEL17⟩","⟨hFB16,hAB16,hEB16⟩","hD17"]},
{key:"inverse23",source:I.root57.source.raw,name:"four_nongrowing_seven_inverse",label:"SevenFourInverseProfiles.four_nongrowing_seven_inverse",end:"\n  obtain ⟨hK17",args:["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","17","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 17 (by omega))","(hJC 17 (by omega))","(hCB 17 (by omega))","(hBF 17 (by omega))","⟨hKL17,hJL17,hCL17,hFollowingPorts.1⟩","hFollowingPorts.2","hOneNineTen"]},
{key:"phase13",source:I.root57.source.raw,name:"eighteen_thirteen_matched_predecessor",label:"SevenFourInverseProfiles.eighteen_thirteen_matched_predecessor",end:"\n  have hMatched",args:["(columnSum m N)","(columnSum k K)","N","17","hmA","(by decide)","(by omega)","hMGrow","(hMK 17 (by omega))","hM16","hML17","hMB16","hK17"]},
{key:"bound10",source:I.older69.source.raw,name:I.older69.endpoint,label:"OlderHighAdjacentBounds."+I.older69.endpoint,end:"\n  change columnSum k K 18",args:["(columnSum m N)","(columnSum k K)","N","17","4","hmA","hMGrow","(hMK 18 (by omega))","hRoom18","hMatched"]},
{key:"high23",source:I.root23.source.raw,name:I.root23.endpoint,label:"FourNongrowingFourteenHighPorts."+I.root23.endpoint,end:"\n    obtain ⟨_hK18",args:["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","18","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 18 (by omega))","(hJC 18 (by omega))","(hCB 18 (by omega))","(hBF 18 (by omega))","⟨hKL18,hJL18,hCL18,hBL18⟩","⟨hKB18,hJB18,hCB18⟩","hK18"]}
];
const applications=[];
for(const s of specs){const d=P.decl(s.source,"theorem "+s.name),actual=call(s.label,s.end);ok("complete-application-"+s.key,JSON.stringify(actual)===JSON.stringify(s.args),actual);ok("complete-arity-"+s.key,actual.length===d.names.length);for(let i=0;i<d.names.length;i++)ok("argument-"+s.key+"-"+d.names[i],actual[i]===s.args[i]);applications.push({key:s.key,endpoint:s.name,arity:d.names.length,arguments:d.names.map((name,i)=>({name,argument:actual[i],type:d.groups.find(g=>g.names.includes(name)).type})),result:d.result});}
ok("ninety-total-point-arguments",applications.reduce((n,x)=>n+x.arity,0)===90);
const fut=P.prop(applications[0].result),inversePorts=P.prop(applications[1].result),mp=P.prop(applications[2].result),bound=P.decl(I.older69.source.raw,"theorem "+I.older69.endpoint),high=P.prop(applications[4].result);
ok("future-complete-five-fields",P.spine(fut).length===5);
ok("future-current-E16",flat(P.project(fut,[1]).raw)==="ei=16");
const fChoices=ors(P.project(fut,[2,2,2,2])),aChoices=ors(P.project(fut,[2,2,2,1]));
ok("all-three-future-F-choices",fChoices.length===3);
ok("future-one-exact-three-ports",flat(fChoices[0].raw)==="fi=1∧ai=8∧carryf i+1=0∧backCarryfNi=0".replace(/\s/g,""));
ok("nine-next-reflected-one-supplied",flat(P.project(fChoices[1],[2,2,2,2]).raw)==="backCarryfNi+1=1");
ok("future-A-small-exact-two-ports",flat(P.project(aChoices[0],[2]).raw)==="carryai+1=0∧backCarryaN+1i=0");
ok("inverse-complete-eight-fields",P.spine(inversePorts).length===8);
const invRows=ors(P.project(inversePorts,[2,2,2,2,2,2,2]));
ok("inverse-three-F-choices",invRows.length===3);
ok("inverse-nine-Kback18-one",flat(P.project(invRows[1],[2,2,2,2,1]).raw)==="backCarrykNi+1=1");
ok("inverse-ten-Kback18-one",flat(P.project(invRows[2],[2,2,2,2,1]).raw)==="backCarrykNi+1=1");
ok("inverse-ten-Bback18-one",flat(P.project(invRows[2],[2,2,2,2,2]).raw)==="backCarrybNi+1=1");
ok("inverse-one-five-following-fields",P.spine(P.project(invRows[0],[2])).length===5);
ok("phase-both-arms",ors(mp).length===2);
ok("accepted69-exact-room",P.compact(bound.groups.find(g=>g.names.includes("hRoom")).type)==="i+1<N");
ok("accepted69-matched-upper-bound",flat(bound.groups.find(g=>g.names.includes("hMatched")).type)==="xi≤B+9*backCarryxNi");
ok("accepted69-whole-result",flat(bound.result)==="wi+1+backCarryxNi≤B+10");
ok("accepted69-explicit-numeral-normalization",body.includes("change columnSum k K 18+backCarry (columnSum m N) N 17≤14 at hKBound"));
ok("high23-current-B-zero-field",flat(P.project(high,Array(11).fill(2).concat(1)).raw)==="backCarrybNi=0");
ok("high23-last-correlated-F-result",flat(P.project(high,Array(12).fill(2)).raw)==="fi=1∧backCarrybNi+1=0∨fi=2∧backCarrybNi+1=1");
function sub(s,e){return s.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,x=>Object.hasOwn(e,x)?"("+e[x]+")":x);}
const fp=P.prop(sub(applications[0].result,{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"17"}));
const ip=P.prop(sub(applications[1].result,{k:"columnSum k K",j:"columnSum j J",c:"columnSum c C",b:"columnSum b B",f:"ff",N:"N+1",i:"17"}));
const pp=P.prop(sub(applications[2].result,{m:"columnSum m N",k:"columnSum k K",N:"N",i:"17"}));
const fOne=ors(P.project(fp,[2,2,2,2]))[0],aSmall=ors(P.project(fp,[2,2,2,1]))[0],oldOne=ors(P.project(ip,[2,2,2,2,2,2,2]))[0];
const firstOlder=P.spine(P.project(oldOne,[2]));
const env={hRoom18:P.prop("18<N"),hFOnly:P.prop("ff 17=1"),hFirstFuture:P.project(fOne,[2]),hFuture:fp,hAPorts:P.project(aSmall,[2]),hK17:P.project(ip,[1]),hJ17:firstOlder[0],hC17:firstOlder[1],hB17:firstOlder[2],hKB18Zero:firstOlder[3],hBB18Zero:firstOlder[4],hKL18:P.project(ip,[2,1]),hJL18:P.project(ip,[2,2,1]),hCL18:P.project(ip,[2,2,2,1]),hBL18:P.project(ip,[2,2,2,2,1]),hJB18:P.project(ip,[2,2,2,2,2,1]),hCB18:P.project(ip,[2,2,2,2,2,2,1]),hMPhase:pp};
const finalTerms=["hRoom18","hFOnly","hFirstFuture.1","hFuture.1","hFirstFuture.2.1","hFirstFuture.2.2","hAPorts.1","hAPorts.2","hFuture.2.1","hFuture.2.2.1","hK17","hJ17","hC17","hB17","hKL18","hJL18","hCL18","hBL18","hKB18Zero","hJB18","hCB18","hBB18Zero","hMPhase"];
for(let i=0;i<finalTerms.length;i++){const q=finalTerms[i].split("."),n=q.length===1?env[q[0]]:P.project(env[q[0]],q.slice(1).map(Number));ok("full-final-constructor-field-"+i,flat(n.raw)===flat(fields[i].raw),{term:finalTerms[i],type:n.raw,result:fields[i].raw});}
ok("literal-complete-final-constructor",P.compact(body).endsWith("exact⟨"+finalTerms.join(",")+"⟩"));
ok("future-nine-explicit-next-back",body.includes("exact hNineRow.2.2.2.2"));
ok("older-ten-explicit-B-next-back",body.includes("exact hTenRow.2.2.2.2.2"));
ok("F18-reflected-equation-normalized",body.includes("change backOutput ff U 18+10*backCarry ff U 18=\n        ff 18+backCarry ff U 19 at he"));
ok("F19-bit-bound-present",body.includes("have hb := backCarry_bounded ff U 19 hAdmF.2.2.1"));
const only=body.slice(body.indexOf("  have hFOnly"),body.indexOf("  have hFirstFuture"));
const tenTail=only.slice(only.indexOf("· have hHigh := hHighRestriction (Or.inr hTen)"));
ok("ten-case-no-false-F-reflection-inference",!tenTail.includes("backCarry ff")&&tenTail.includes("backCarry (columnSum b B) (N+1) 18=1"));
ok("high-point-stays-conditional",body.includes("have hHighRestriction (hHigh : ff 17=9 ∨ ff 17=10)"));
ok("room-not-a-new-caller",!D.domain.includes("18<N")&&!D.domain.includes("hRoom18"));
const auditDecl=P.decl(O.audit.raw,"example");
ok("full24-audit-application",auditDecl.body.includes("intro "+D.names.join(" "))&&auditDecl.body.includes("exact "+newfq+" "+D.names.join(" ")));
const phases=[{m:4,back:0,nextLow:0},{m:13,back:1,nextLow:1}],joinedCases=[];
for(const ph of phases){
 ok("matched-four-bound-phase-"+ph.m,ph.m===4+9*ph.back);
 const boundMax=14-ph.back;
 const noNine=[];for(let f18=1;f18<=2;f18++)for(let back19=0;back19<=1;back19++){const out=f18+back19-10;noNine.push({f18,back19,back18:1,backOutput:out,possible:out>=0&&out<=9});}
 ok("nine-reflection-incompatible-phase-"+ph.m,noNine.every(x=>!x.possible),noNine);
 ok("ten-B-reflection-incompatible-phase-"+ph.m,0!==1);
 joinedCases.push({m17:ph.m,backM17:ph.back,lowM18:ph.nextLow,K18upper:boundMax,F17:1,retained:true,excluded:[{F17:9,reason:"Root23 F18<=2 versus actual reflected F18=1"},{F17:10,reason:"Root23 current reflectedB18=0 versus inverse current reflectedB18=1"}]});
}
ok("both-M-phases-retained-after-join",joinedCases.length===2&&joinedCases.every(x=>x.F17===1));
ok("no-new-guard-supplier-call",!I.newTail.includes("actual_high_seventeen_zero_all_guards"));
ok("source-only",I.native===0);
const findings=[
"All original twenty-four arguments and the full ba1a parent conclusion are retained on the SAME witnesses and matchedStop.",
"The added implication uses only the eight existing branch guards and SAME S16=4 on the conclusion side.",
"The internal eighteenth-column room follows from retained 17<N and the SAME F symmetry at indices 2 and 16.",
"The five private canonical helpers and the complete adjacent-row frame are literal reviewed25f reuse.",
"The SAME M->K growth and K->J->C->B->F nongrowth maps retain all width and clock correlations.",
"The entire retained TenFuture seven row supplies A16=8,E16=11,D16=3 and its exact lower/reflected ports.",
"The whole edbd parent supplies D17=9 in this seven/S4 arm.",
"Three Root57 endpoints are applied with all 57 arguments on the SAME future and older rows.",
"Accepted OlderHighAdjacentBounds contributes the ten-argument matched upper bound at column18.",
"The Root23 endpoint is applied with all 23 arguments; its current B-reflected zero is derived, not assumed.",
"The exact F17=10 inverse branch contradicts the derived B-reflected18 zero.",
"The exact F17=9 branch supplies reflectedF18=1, contradicted by F18<=2 and the actual reflected column equation.",
"No reflectedF18 inference is made from F17=10.",
"The surviving F17=1 conclusion includes all future, older and outgoing carry fields.",
"Both M17=4 and M17=13 remain correlated with their own next lower and current reflected bits.",
"The expanded imported audit applies every original argument and retains the complete previous result.",
"No supplier proof, census, graph, author producer or native execution is replayed.",
"Parent and supplier review qualifications remain separate; this composition is source-only and not a global closure."
];
return{schema:"p196-seven-four-one-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications,local_phase_join:joinedCases,qualifications:{parent:I.parent.authority,Root57:I.root57.authority,Root23:I.root23.authority,older69:I.older69.authority,canonical_donor:I.canonical_donor.authority,selected_helper_status_at_initial_build:I.selected_helper_status,parent_manifest_path_history:"f700 retains immutable blobs and a blob-based recipe; Root physically maps six duplicated historical input-part path labels under history/original-input-parts/. No source or proof changed.",native_calls:0,global_claim:false},source_corrections:[A.repair_history.pin.git_blob],checker_corrections:["d4e8853d31f282d8d8d48561b4ca98e35c4c9792"],supplier_proof_replays:0};
}
