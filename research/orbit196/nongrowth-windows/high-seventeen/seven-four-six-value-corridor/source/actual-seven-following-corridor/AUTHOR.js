function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-"+n+"-"+k,p[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function substitute(s,e){return s.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,x=>Object.hasOwn(e,x)?"("+e[x]+")":x);}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument balance");return out;}
for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,Root36:I.root36.source,Root36Audit:I.root36.audit,Root36Peer:I.root36.peer,frame:I.frame.source,donor:I.canonicalPrefixDonor.source,admittedWidth:I.acceptedWidth.source,admission:I.acceptedWidth.admission}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body;
ok("unchanged-original24",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("whole-public-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("whole-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oldA=P.prop(I.auditOldPal),newA=P.prop(I.auditNewPal);
ok("whole-parent-retained",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-audit-parent-retained",newA.kind==="arrow"&&newA.right.kind==="and"&&P.compact(newA.right.left.raw)===P.compact(oldA.right.raw));
ok("same-future-Pal",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("same-new-conclusion",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("one-public-no-private-helper",(O.source.raw.match(/^theorem /gm)||[]).length===1&&!O.source.raw.includes("private theorem"));
ok("literal-saved-proof",body.trimEnd()===I.proof.trimEnd());
ok("no-proof-hole-or-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("original-three-inner-guards",body.includes("intro hM11 hGroup hF6"));
ok("width27-from-parent",flat(P.project(old.right,[2]).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hExisting.2"));
ok("no-new-room-proof",!body.includes("hNEq")&&!body.includes("hSym")&&!body.includes("numeric196_width_bounds")&&!body.includes("Classical.byContradiction"));
ok("same-eight-conclusion-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
const extra=P.afterArrows(P.prop(I.extra),I.guards);
ok("complete-future-let-prefix",extra.raw.startsWith(I.futureLets));
const out=P.prop(strip(extra.raw));
ok("same-S16-four-only-guard",out.kind==="arrow"&&flat(out.left.raw)==="ss16=4");
ok("exact-new-result",P.compact(out.right.raw)===P.compact(I.newResult));
const parts=P.spine(out.right);
ok("whole-two-contracts-plus-six-rows",parts.length===3);
ok("whole-small-contract-returned",P.compact(parts[0].raw)===P.compact(I.smallResult));
ok("whole-growing-contract-returned",P.compact(parts[1].raw)===P.compact(I.growingResult));
ok("all-six-rows-returned",P.compact(parts[2].raw)===P.compact(I.sixRows)&&ors(parts[2]).length===6);
const aee=P.project(old.right,[1]),ba1a=P.project(aee,[1]),one=P.prop(strip(P.afterArrows(P.project(aee,[2]),I.guards).raw)),oneFields=P.spine(P.afterArrows(one,["ss 16=4"]));
ok("complete-aee23-retained",oneFields.length===23&&P.compact(P.afterArrows(one,["ss 16=4"]).raw)===P.compact(I.paths.oldSevenResult));
const needed=["ff17=1","aa17=8","ee17=16","carryff18=0","backCarryffU17=0","carryaa18=0","backCarryaaU+117=0","carryee18=1","backCarryeeU+217=1"];
ok("all-nine-growing-inlets",needed.every((s,i)=>flat(oneFields[i+1].raw)===s));
ok("exact-aee-application",body.includes("have hOne := hAee.2 hF17 hF9 hF11One hF12Four hF13Five\n    hF14Two hF15Ten hF16Seven hSFour"));
const no18=P.prop(strip(P.afterArrows(P.project(ba1a,[2]),I.guards).raw)),no18fields=P.spine(P.afterArrows(no18,["ss 16=4"]));
ok("same-ba1a-five-fields",no18fields.length===5);
ok("actual-R-reflected18-zero",flat(no18fields[2].raw)==="backCarryrrU+318=0"&&body.includes("hNo18.2.2.1"));
let ed=P.project(ba1a,[1,1,2]);ed=P.afterArrows(ed,I.guards.slice(0,7));ed=P.afterArrows(ed,["columnSum f U 16=6 ∨ columnSum f U 16=7"]);ed=P.prop(strip(ed.raw));
const next=P.afterArrows(P.project(ed,[2,2]),["ff 16=7","ss 16=4"]),nf=P.spine(next);
ok("whole-edbd-next-contract",P.compact(next.raw)===P.compact(I.paths.edNext)&&nf.length===9);
ok("D-U-lower18-zero",flat(nf[3].raw)==="carrydd18=0"&&flat(nf[4].raw)==="carryuu18=0");
ok("D-U-reflected18-one-zero",flat(nf[6].raw)==="backCarryddU+318=1"&&flat(nf[7].raw)==="backCarryuuU+318=0");
ok("same-edbd-exact-path",body.includes("have hAll := hBa1a.1.1.2"));
const e665=P.project(old.right,I.paths.e665),base=P.project(e665,[1,1,1]),m=/hBase((?:\.[12])+)[ ]+hF17/.exec(I.canonicalPrefixDonor.baseF8);
ok("exact-e665-path",body.includes("have hE665 := hBa1a"+".1".repeat(10))&&!!m);
const f8=P.project(P.afterArrows(P.project(base,m[1].slice(1).split(".").map(Number)),[I.guards[0]]),[1]);
ok("same-F8-zero-inlet",flat(f8.raw)==="columnSumfU8=0");
ok("literal-prefix-frame-reuse",body.includes(I.canonicalPrefixDonor.fprefix)&&I.canonicalPrefixDonor.source.raw.includes(I.canonicalPrefixDonor.fprefix));
ok("literal-F8-projection-reuse",body.includes(I.canonicalPrefixDonor.baseF8)&&I.canonicalPrefixDonor.source.raw.includes(I.canonicalPrefixDonor.baseF8));
function call(label,end){const at=body.indexOf(label);if(at<0)throw Error("missing call");return args(body.slice(at+label.length,body.indexOf(end,at)));}
const specs=[
{key:"small15",name:"two_nongrowing_one_zero_zero_bounds",end:"\n  change 10≤dd",args:["dd","uu","rr","(U+3)","18","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","⟨hDL18,hUL18⟩","⟨hDB18,hUB18,hRBack18⟩"],sub:{d:"dd",u:"uu",r:"rr",N:"U+3",i:"18"},expected:I.smallResult},
{key:"growing21",name:"three_growing_one_eight_sixteen_corridor",end:"\n  change 4≤aa",args:["ff","aa","ee","dd","U","18","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF17One,hA17,hE17⟩","⟨hFL18,hAL18,hEL18⟩","⟨hFB17,hAB17,hEB17⟩","⟨hBounds.1,hBounds.2.1⟩"],sub:{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"18"},expected:I.growingResult}
];
const applications=[];
for(const x of specs){const sd=P.decl(I.root36.source.raw,"theorem "+x.name),actual=call("SevenFourFollowingCorridor."+x.name,x.end);ok("whole-call-"+x.key,JSON.stringify(actual)===JSON.stringify(x.args),actual);ok("full-arity-"+x.key,actual.length===sd.names.length);for(let j=0;j<actual.length;j++)ok("argument-"+x.key+"-"+sd.names[j],actual[j]===x.args[j],{argument:actual[j],type:sd.groups.find(g=>g.names.includes(sd.names[j])).type});ok("complete-instantiated-result-"+x.key,flat(substitute(sd.result,x.sub))===flat(x.expected));applications.push({endpoint:x.name,arity:actual.length,arguments:actual,completeResult:x.expected});}
ok("all-thirty-six-arguments",applications.reduce((s,x)=>s+x.arity,0)===36);
ok("both-contracts-returned-before-rows",body.includes("refine ⟨hBounds,hGrowing,?_⟩"));
const resolved=[];
for(let D=10;D<=12;D++)for(let h=0;h<=1;h++){const a=D-6,e=D+2,f=a+9*h-1;resolved.push({f,a,e,d:D,h});}
ok("complete-six-correlated-algebra-rows",JSON.stringify(resolved)===JSON.stringify(I.rowData),resolved);
for(let i=0;i<resolved.length;i++){const x=resolved[i],row=ors(parts[2])[i];ok("row-type-"+i,flat(row.raw)===flat("ff 18="+x.f+" ∧ aa 18="+x.a+" ∧ ee 18="+x.e+" ∧ dd 18="+x.d+" ∧ carry ff 19="+x.h+" ∧ backCarry ff U 18="+x.h));ok("row-growing-equations-"+i,x.a+6===x.d&&x.e===x.d+2&&x.f+1===x.a+9*x.h);}
ok("explicit-three-D-values",body.includes("have hDValues : dd 18=10 ∨ dd 18=11 ∨ dd 18=12"));
ok("six-small-wrap-cases",body.includes("rcases hDValues with hTen | hEleven | hTwelve <;>\n    rcases hWrap with hSmall | hLarge"));
ok("six-constructor-leaves",(body.match(/⟨by omega,by omega,by omega,by omega,by omega,by omega⟩/g)||[]).length===6);
ok("no-next-reflected-D-or-U-fix",I.newResult.includes("backCarry dd (U+3) 19")&&I.newResult.includes("backCarry uu (U+3) 19"));
ok("no-M-phase-elimination",!I.extra.includes("columnSum m N 17=")&&oneFields[22].raw.includes("=4")&&oneFields[22].raw.includes("=13"));
ok("no-new-actual-guard-call",!body.includes("actual_high_seventeen_zero_all_guards")&&!body.includes("DoubleLowGuard"));
ok("width27-supplies-all-room",27+1>19&&27+1+3>19);
const audit=P.decl(O.audit.raw,"example");ok("complete-full24-audit",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
const peer=JSON.parse(I.root36.peer.raw);ok("Root36-independent-scope",peer.checks===167&&peer.findings===18&&peer.public_arities.join(",")==="15,21"&&peer.files.some(x=>x.git_blob===I.root36.source.pin.git_blob));
ok("source-only-wrapper",I.native===0&&I.status==="SOURCE_ONLY_UNCOMPILED");
const findings=[
"The full original24 parent, SAME witnesses, matchedStop and admitted width27 are retained.",
"The added implication keeps all eight original branch guards and SAME S16=4 on the conclusion side.",
"The SAME aee57 result supplies F17/A17/E17=1/8/16 with all six growing carry inlets.",
"The SAME edbd result supplies lowerD/U18=00 and reflectedD/U18=10.",
"The ba1a result supplies reflectedR18=0 without a new reflected-port premise.",
"The exact full15 and full21 Root36 endpoints are applied with all thirty-six arguments.",
"The complete result of each supplier remains in the new conclusion.",
"Six D-and-wrap combinations give the exact correlated F18/A18/E18/D18 rows.",
"Every row retains its correlated lowerF19 and reflectedF18 bit.",
"The future aliases and prefix/frame extraction are literal prior-source reuse.",
"All room at indices18/19 follows from the already retained accepted width bound.",
"No new future guard, older phase selection, caller assumption or numerical occurrence claim is added.",
"The next reflected D/U bits stay free in the returned balances.",
"Both older M17four/thirteen phases remain available through the complete parent.",
"Root36 independent167/18 is reused without replaying its proof or author computation.",
"The adapter remains source-only and inherits every parent qualification."
];
return{schema:"p196-seven-following-corridor-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications,six_rows:resolved,qualifications:{parent:I.parent.authority,Root36:I.root36.authority,frame:I.frame.authority,width:I.acceptedWidth.authority,native:0},source_corrections:[],supplier_proof_replays:0};
}
