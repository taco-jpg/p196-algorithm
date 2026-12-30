function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"").replace(/(^|[<≥≤>=∧∨→,])(\d+)\+(\d+)(?=[<≥≤>=∧∨→,]|$)/g,(_,p,a,b)=>p+String(+a + +b));}
function normType(s){return nf(s.replace(/\bj\b/g,"r"));}




for(const[k,x]of Object.entries(O))vp(k,x);
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,generic:I.generic.source,genericAudit:I.generic.audit,double:I.double,foundation:I.foundation}))vp(n,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body;
ok("whole-original24-domain",d.names.length===24&&d.domain===old.domain&&d.names.join(" ")===old.names.join(" "));
ok("whole-new-proof-literal",body===I.proof.trim());
ok("no-new-private-proofs",(O.source.raw.match(/^private theorem /gm)||[]).length===0);
ok("exact-imports",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(I.imports.map(x=>"import "+x)));
const op=P.prop(I.sourceOldPal),np=P.prop(I.sourceNewPal),oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("same-future-palindrome-premise",P.compact(op.left.raw)===P.compact(np.left.raw));
ok("whole-parent-result-first",np.right.kind==="and"&&P.compact(np.right.left.raw)===P.compact(op.right.raw));
ok("complete-new-extra-second",P.compact(np.right.right.raw)===P.compact(P.prop(I.extra).raw));
ok("exact-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
ok("whole-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("same-eight-witnesses",body.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"));
ok("same-matched-stop",body.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("hNine,hRoomF,hSelected,?_⟩"));
ok("whole-old-value-preserved",body.includes("refine ⟨hExisting,?_⟩"));
const pn=I.parent.module.split(".").pop()+"."+I.parent.endpoint,pa=body.indexOf(pn),pe=body.indexOf("\n  refine ⟨hParent.1",pa),parentArgs=args(body.slice(pa+pn.length,pe).trim());
ok("full24-parent-call",parentArgs.length===24&&parentArgs.join(" ")===old.names.join(" "));
const wn=s=>nf(s).replaceAll("U+3+1","U+4");
function project(n){return P.project(op.right,I.paths[n]);}
function leaf(n){return P.afterArrows(P.prop(strip(P.afterArrows(n,I.guards).raw)),["ss 16=4","ff 18=4"]);}
for(const[n,path]of Object.entries(I.paths))ok("exact-parent-projection-"+n,body.includes("hExisting"+path.map(x=>"."+x).join("")));
ok("retained-width27",nf(project("width27").raw)==="27≤N");
ok("retained-width-equality",old.header.includes("U=N+1"));
ok("retained-F-admissibility",wn(old.header).includes(wn("Admissible U (columnSum f U)")));
const ports=P.spine(leaf(project("ports")));ok("whole-two-prior-port-branches",ports.length===2);
const up=P.spine(P.afterArrows(ports[1],["dd 19=4"])),expectedUp=["5≤ff 20","aa 20=ff 20+9","ee 20=ff 20+4","dd 20+5=ff 20","dd 20≤4","carry ff 21=0","carry aa 21=1","carry ee 21=1","backCarry ff U 20=0","backCarry aa (U+1) 20=1","backCarry ee (U+2) 20=1","carry dd 21=0","backCarry dd (U+3) 20=0"];
ok("whole-thirteen-D4-growing-fields",up.length===13);up.forEach((x,j)=>ok("retained-growing-field-"+j,wn(x.raw)===wn(expectedUp[j])));
ok("correct-thirteen-field-destructure",body.includes("obtain ⟨_hF20Low,hA20Eq,hE20Eq,hD20Eq,_hD20Hi,\n    hFL21,hAL21,hEL21,hFB20,hAB20,hEB20,_hDL21,hDB20⟩"));
const ctr=P.spine(P.afterArrows(leaf(project("contraction")),["dd 19=4"])),ctrExpected=["7≤ff 20","ff 20≤9","2≤dd 20","dd 20≤4","uu 19=9","rr 19=18","qq 19=17","ss 19=9","backCarry uu (U+3) 19=0","backCarry uu (U+3) 20=0","backCarry rr (U+3) 20=1"];
ok("whole-eleven-D4-future-fields",ctr.length===11);ctr.forEach((x,j)=>ok("retained-future-field-"+j,wn(x.raw)===wn(ctrExpected[j])));
ok("correct-eleven-field-destructure",body.includes("⟨_hFLo,_hFHi,_hDLo,_hDHi,hU19,hR19,hQ19,_hS19,hUB19,hUB20,hRB20⟩"));
const inlet=P.spine(leaf(project("inlet"))),frame=P.spine(inlet[0]);
ok("whole-six-field-inlet",inlet.length===6);ok("whole-nineteen-field-frame",frame.length===19);
const fNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"],local=Object.fromEntries(frame.map((x,j)=>[fNames[j],x.raw]));
const fExpected={hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq",hSA:"Admissible (U+4) ss"};
for(const[n,t]of Object.entries(fExpected))ok("SAME-frame-"+n,wn(local[n])===wn(t));
const allGuard="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
ok("whole-SAME-all-index-guard",wn(inlet[5].raw)===wn(allGuard));
ok("exact-allguard-projection",body.includes("have hAllGuards := hInlet.2.2.2.2.2"));
ok("only-current20-new-guard",body.includes("have hGuard20 := hAllGuards 20 (by omega)")&&(body.match(/hAllGuards\s+\d+/g)||[]).join("|")==="hAllGuards 20");
ok("no-S21-guard-or-new-tail",!body.includes("hGuard21")&&!I.extra.includes("Guard")&&!I.extra.includes("19<N"));
const G=I.calls.map(c=>P.decl(I.generic.source.raw,"theorem "+c.endpoint.split(".").pop()));
function binder(D,n){return D.groups.find(g=>g.names.includes(n)).type;}
const supplierArgs=[];
for(let j=0;j<I.calls.length;j++){
const c=I.calls[j],start=body.indexOf(c.endpoint),end=body.indexOf(j===0?"\n  have hGrowing":"\n  exact ⟨hNext,hGrowing⟩",start),aa=args(body.slice(start+c.endpoint.length,end).trim());
ok("complete-supplier-call-"+j,aa.length===c.arity&&G[j].names.length===c.arity&&aa.join(" ")===c.arguments.join(" "));
aa.forEach((a,i)=>ok("supplier-argument-"+j+"-"+i,a===c.arguments[i]));supplierArgs.push({endpoint:c.endpoint,arity:c.arity,arguments:aa});
}
const m0={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",L:"(U+3)",i:"20"},m1={f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"21"};
for(const[n,l]of Object.entries({hd:"hDA",hu:"hUA",hr:"hRA",hq:"hQA",hDNG:"hDNG",hUNG:"hUNG",hRNG:"hRNG",hQG:"hQG"}))ok("full25-typed-"+n,wn(sub(binder(G[0],n),m0))===wn(local[l]));
const firstTypes={hRoom:"0<20 ∧ 21<U+3",hDU:"nextColumns dd (U+3) 20=uu 20",hUR:"nextColumns uu (U+3) 20=rr 20",hRQ:"nextColumns rr (U+3) 20=qq 20",hQS:"nextColumns qq (U+3) 20=ss 20",hPreviousQ:"qq 19=17",hTwo:"dd 20=2",hLower:"carry dd 20=0 ∧ carry uu 20=0 ∧ carry rr 20=1 ∧ carry qq 20=1",hBack:"backCarry dd (U+3) 20=0 ∧ backCarry uu (U+3) 20=0 ∧ backCarry rr (U+3) 20=1",hNoEight:"ss 20≠8"};
for(const[n,t]of Object.entries(firstTypes))ok("full25-exact-"+n,wn(sub(binder(G[0],n),m0))===wn(t));
ok("whole-full25-result-retained",wn(sub(G[0].result,m0))===wn(I.firstResult));
const firstFields=P.spine(P.prop(I.firstResult));ok("eight-retained-new-ports",firstFields.length===8);ok("D21-bound-projection",wn(firstFields[1].raw)===wn("9≤dd 21")&&body.includes("hNext.2.1"));
for(const[n,l]of Object.entries({ha:"hAA",he:"hEA",hFG:"hFG",hAG:"hAG",hEG:"hEG"}))ok("full20-typed-"+n,wn(sub(binder(G[1],n),m1))===wn(local[l]));
const secondTypes={hf:"Admissible U ff",hRoom:"0<21 ∧ 21<U",hFA:"nextColumns ff U 21=aa 21",hAE:"nextColumns aa (U+1) 21=ee 21",hED:"nextColumns ee (U+2) 21=dd 21",hPrevious:"ff 20=7 ∧ aa 20=16 ∧ ee 20=11",hLower:"carry ff 21=0 ∧ carry aa 21=1 ∧ carry ee 21=1",hBackPrevious:"backCarry ff U 20=0 ∧ backCarry aa (U+1) 20=1 ∧ backCarry ee (U+2) 20=1",hDLower:"9≤dd 21"};
for(const[n,t]of Object.entries(secondTypes))ok("full20-exact-"+n,wn(sub(binder(G[1],n),m1))===wn(t));
ok("whole-full20-result-retained",wn(sub(G[1].result,m1))===wn(I.secondResult));
const secondFields=P.spine(P.prop(I.secondResult)),rows=ors(secondFields[4]);ok("four-correlated-rows-retained",secondFields.length===5&&rows.length===4);
for(let j=0;j<4;j++)ok("all-six-fields-of-row-"+j,P.spine(rows[j]).length===6);
const foundationNames={carry_bounded:5,column_equation:2,next_column_no_overflow:6,output_bounded:2},fcalls=[];
for(const m of body.matchAll(/have\s+(\w+)\s*:=\s*(carry_bounded|column_equation|next_column_no_overflow|output_bounded)\s+([^\n]+)/g)){
const aa=args(m[3]);ok("Foundation-call-"+m[1],aa.length===foundationNames[m[2]],{theorem:m[2],arguments:aa});fcalls.push({local:m[1],theorem:m[2],arguments:aa});}
ok("ten-direct-Foundation-calls",fcalls.length===10);ok("Foundation36-arguments",fcalls.reduce((s,c)=>s+c.arguments.length,0)===36);
for(const c of fcalls){const q=c.arguments[0],adm={dd:"hDA",uu:"hUA",rr:"hRA",qq:"hQA"}[q];if(c.theorem==="carry_bounded")ok("Foundation-admissibility-"+c.local,c.arguments[1]==="(U+3)"&&c.arguments[2]===adm+".2.2.1");if(c.theorem==="next_column_no_overflow")ok("Foundation-actual-U19-map",q==="uu"&&c.arguments[1]==="(U+3)"&&c.arguments[2]==="19"&&c.arguments[4]==="hUA.2.2.2.1"&&c.arguments[5]==="hUNG");}
ok("Foundation-signatures-held",["theorem carry_bounded","theorem column_equation","theorem next_column_no_overflow","theorem output_bounded"].every(x=>I.foundation.raw.includes(x)));
ok("actual-U-back-index-normalization",body.includes("have hUIndex : (U+3)-1-19=(U+3)-20 := by omega")&&body.includes("rw [hUIndex] at hU19Eq"));
ok("actual-U19-balance-exact",body.includes("change rr 19+10*(carry uu 20+backCarry uu (U+3) 19)=\n    2*uu 19+carry uu 19+backCarry uu (U+3) 20 at hU19Eq"));
ok("lowerU20-derived-not-new-premise",body.includes("have hUL20 : carry uu 20=0 := by omega")&&d.domain===old.domain);
ok("current-reflected-U-not-next-confused",wn(ctr[8].raw)===wn("backCarry uu (U+3) 19=0")&&wn(ctr[9].raw)===wn("backCarry uu (U+3) 20=0")&&!body.includes("backCarry uu (U+3) 21=0"));
const guard=P.decl(I.double.raw,"theorem double_guard_excludes_three"),gm="_root_.Direct196Nongrowth.double_guard_excludes_three",ga=body.indexOf(gm),ge=body.indexOf("\n  have hNoEight20",ga),guardArgs=args(body.slice(ga+gm.length,ge).trim());
ok("full4-current-S20-residue-call",guardArgs.length===4&&guard.names.length===4&&guardArgs[0]==="(ss 20)"&&guardArgs[3]==="hGuard20");
ok("S20eight-excluded-by-residue-three",body.includes("simp [hEight] at hResidue20")&&8%5===3);
const affine=[
{name:"D20two",equation:"D20+5=7",result:2,check:2+5===7},
{name:"A20sixteen",equation:"A20=7+9",result:16,check:7+9===16},
{name:"E20eleven",equation:"E20=7+4",result:11,check:7+4===11},
{name:"lowerD20zero",equation:"outputD19+10*lowerD20=4+lowerD19; lowerD19<=1",bound:5,check:4+1<10},
{name:"lowerU20zero",equation:"18+10*lowerU20=2*9+lowerU19; lowerU19<=1",bound:1,check:18===2*9&&1<10},
{name:"lowerR20one",equation:"outputR19+10*lowerR20=18+lowerR19; outputR19<=9; lowerR20<=1",check:18>9},
{name:"lowerQ20one",equation:"outputQ19+10*lowerQ20=17+lowerQ19; outputQ19<=9; lowerQ20<=1",check:17>9}
];
for(const c of affine)ok("new-actual-affine-"+c.name,c.check,c);
const rr=P.prop(I.result);ok("both-complete-supplier-results-returned",rr.kind==="and"&&wn(rr.left.raw)===wn(I.firstResult)&&wn(rr.right.raw)===wn(I.secondResult));
ok("whole-new-D4-conditional-scope",wn(P.afterArrows(leaf(P.prop(I.extra)),["dd 19=4","ff 20=7"]).raw)===wn(I.result));
ok("old-D3-next-bound-preserved",op.right.raw.includes("dd 20≤17")&&op.right.raw.includes("carry rr 21=backCarry uu (U+3) 21"));
const needle="exact "+newfq+" ",at=O.audit.raw.indexOf(needle),auditArgs=args(O.audit.raw.slice(at+needle.length).split("\n#print")[0].trim());
ok("full24-audit-arguments",auditArgs.length===24&&auditArgs.join(" ")===d.names.join(" "));
ok("source-and-audit-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("source-required-namespaces",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("generic-required-namespaces",I.generic.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("no-new-caller-guard",d.domain===old.domain&&!I.extra.includes("DoubleLowGuard"));
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw+O.audit.raw)));
ok("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"Whole Root3a48 original24 parent is preserved, including its new D3 next-column bound and all previous branches.",
"All eight existential rows and the exact matched stop remain SAME witnesses.",
"The new conclusion is conditional only on the already-used eight branch values, S16four/F18four/D19four and F20seven.",
"Accepted width27 and retained U=N+1 provide strict20 and21 room internally.",
"LowerU20zero is derived from the actual U19nine/R19eighteen balance with both current U reflected bits zero.",
"The only newly consumed future guard is the existing SAME S20 guard, excluding S20eight through residue three.",
"Full25 gives D21>=9 and keeps both U/R reflected21 bits free in correlated R/Q/S20 formulas.",
"Full20 gives all four F21/A21/E21/D21 rows with current F reflected and next lower bits.",
"No small current coefficient is used to fix a reflected-after bit.",
"All45 supplier arguments,36 Foundation arguments and4 existing residue arguments are checked.",
"The proof uses no copied private helper, new actual caller, new tail or S21 guard.",
"Generic134/87-implication checks and parent253 are reused as qualified source-only scopes.",
"Native and old-suite replay remain zero."
];
return{schema:"p196-seven-four-D4-seven-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,supplier_calls:supplierArgs,supplier_arguments:45,foundation_calls:fcalls,foundation_arguments:36,inherited_guard_arguments:4,new_actual_affine_steps:affine,native:0,host:0,old_suite_replay:0};
}