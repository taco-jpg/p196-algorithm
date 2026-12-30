function check(I){
const B=JSON.parse(I.build_input_raw),H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,spine,compact,project,afterArrows};")(),C=[];
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}},eq=(a,b)=>P.compact(a)===P.compact(b);
function add(id,pass,evidence){C.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
const bodies={parent_source:B.parent.source,parent_audit:B.parent.audit,donor:B.donor.source,Foundation:B.foundation,...I.outputs};
for(const[n,v]of Object.entries(B.suppliers)){bodies[n+"_source"]=v.source;bodies[n+"_audit"]=v.audit;}
for(const[n,v]of Object.entries(bodies)){const q=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add(n+"-"+f,q[f]===v.pin[f],q[f]);}
for(const[n,p]of Object.entries(I.output_custody))add("custody-"+n,p.genuine_create&&p.full_readback,p);
add("saved-builder",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("saved-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("two-builds",I.build_receipt.saved_before_execution&&I.build_receipt.runs===2&&I.build_receipt.whole_equal,I.build_receipt);
const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint);
add("full24-domain",d.names.length===24&&d.domain===p.domain&&JSON.stringify(d.names)===JSON.stringify(p.names),d.domain);
add("whole-source-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Whole previous result retracts exactly.");
const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
add("whole-audit-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"Complete full24 audit retracts.");
add("whole-proof",d.body===B.proof.trimEnd(),"Only terminal LF is outside parsed proof.");
const old=P.prop(B.sourceOldPal),now=P.prop(B.sourceNewPal),olda=P.prop(B.auditOldPal),nowa=P.prop(B.auditNewPal);
add("same-Pal",eq(old.left.raw,now.left.raw)&&eq(olda.left.raw,nowa.left.raw),now.left.raw);
add("whole-parent",eq(now.right.left.raw,old.right.raw)&&eq(nowa.right.left.raw,olda.right.raw),"Every old SAME-witness result retained.");
add("new-audit-result",eq(now.right.right.raw,B.extra)&&eq(nowa.right.right.raw,B.extra),"Whole new result literal in audit.");
const guards=["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15"];
function peel(raw){raw=raw.trim();const lets=[];while(raw.startsWith("let ")){const m=raw.match(/^let (\w+) := ([^\n]+)\n\s*/);if(!m)throw Error("let");lets.push([m[1],m[2]]);raw=raw.slice(m[0].length);}return{lets,body:P.prop(raw)};}
const e=peel(P.afterArrows(now.right.right,guards).raw);
add("same-eight-future-aliases",e.lets.length===8&&e.lets.every(([n,v])=>s.includes("let "+n+" := "+v)),e.lets);
const remaining=["backCarry cutR (U+3) 13=1","cutS 13=0","columnSum f U 14=4","columnSum f U 15=16"];
const out=P.afterArrows(e.body,remaining);
add("F16-zero-retained",eq(out.left.raw,"columnSum f U 16=0 ∨ columnSum f U 16=1 ∨ columnSum f U 16=2 ∨ columnSum f U 16=3 ∨ columnSum f U 16=6 ∨ columnSum f U 16=7"),out.left.raw);
add("complete196ports",eq(out.right.left.raw,B.smallResult),"Every small-sixteen actual port retained.");
const zero=P.afterArrows(out.right.right,["columnSum f U 16=0"]);
add("F17-lower",eq(zero.left.raw,"9≤columnSum f U 17"),zero.left.raw);
add("F17-upper",eq(zero.right.left.raw,"columnSum f U 17≤16"),zero.right.left.raw);
add("complete200freeports",eq(zero.right.right.raw,B.freeResult),"All four after-reflected bits and correlations retained.");
add("literal-five-helpers",typeof B.donor.literal_helpers==="string"&&B.donor.source.raw.includes(B.donor.literal_helpers)&&s.includes(B.donor.literal_helpers),"Exact prior helpers, no missing placeholder.");
add("literal-canonical-frame",B.donor.source.raw.includes(B.donor.canonical_frame)&&s.includes(B.donor.canonical_frame),"Same canonical M/K/J/C/B/F joins.");
add("literal-ports-after-path-rebind",B.donor.source.raw.includes(B.donor.ports_original)&&s.includes(B.donor.ports_current),"Only inherited projection path changes.");
const oldPath=B.donor.ports_original.match(/hExisting((?:\.[12])+) hStop/)[1].slice(1).split(".").map(Number);
const orig=P.project(P.prop(B.donor.pal_contract).right,oldPath),cur=P.project(old.right,B.paths.record);
add("exact-stop-record",eq(orig.raw,cur.raw),"Same complete sixth-family stop8 record.");
const ft=P.afterArrows(P.project(old.right,B.paths.F10),guards.slice(0,3));
add("F10eighteen-derived",eq(P.project(ft,[2,2,1]).raw,"columnSum f U 10=18"),"Inherited matched-seven result, no added F10 premise.");
const D={};for(const[n,v]of Object.entries(B.suppliers))D[n]=P.decl(v.source.raw,"theorem "+v.endpoint);
function fullAudit(raw,decl){for(const m of raw.matchAll(/\bexample\b/g)){const x=P.decl(raw,"example",m.index);if(x.domain){if(eq(x.domain,decl.domain)&&eq(x.result,decl.result))return true;}else{const t=P.prop(x.result);if(t.kind==="forall"&&eq(t.binders,decl.domain)&&eq(t.body.raw,decl.result))return true;}}return false;}
for(const[n,count]of Object.entries({small42:42,room19:7,free43:43,future7:7,no18:44,room20:6})){
 add(n+"-full-arity",D[n].names.length===count,D[n].names);
 add(n+"-full-audit",fullAudit(B.suppliers[n].audit.raw,D[n]),"Exact complete source type and imported audit.");
}
add("free43-retains-small42",eq(P.prop(D.free43.result).left.raw,D.small42.result),"Corrected source200 retains all196.");
add("no18-retains-free43",eq(P.prop(D.no18.result).left.raw,D.free43.result),"202 uses corrected200, never rejected198.");
const six=["f i=7","f (i+2)=3","f (i+3)=2","f (i+4)=15","f (i+5)=4","f (i+6)=16"];
const substitute=x=>x.replace(/\b(m|k|j|c|b|f|i)\b/g,n=>({m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"}[n]));
const small=P.afterArrows(P.prop(D.small42.result).right,six),free=P.afterArrows(P.prop(D.free43.result).right,[...six,"f (i+7)=0"]);
add("small-literal-instantiation",eq(B.smallResult,substitute(small.raw)),"Complete p=i+7=16 record.");
add("free-literal-instantiation",eq(B.freeResult,substitute(free.raw)),"Complete p=i+8=17 record.");
const smallFields=P.spine(peel(small.raw).body),freeFields=P.spine(peel(free.raw).body);
add("small-bound-projection",smallFields.length===15&&eq(smallFields[9].raw,"f p≤7")&&s.includes("hSmall.2.2.2.2.2.2.2.2.2.1"),smallFields[9].raw);
add("free-bound-projections",freeFields.length===15&&eq(freeFields[6].raw,"8≤f p")&&eq(freeFields[7].raw,"f p≤18")&&s.includes("hFree.2.2.2.2.2.2.1")&&s.includes("hFree.2.2.2.2.2.2.2.1"),freeFields.slice(6,8).map(x=>x.raw));
for(const x of["k","j","c","b"])add("free-after-"+x,freeFields[5].raw.includes("backCarry "+x+" (N+1) (p+1)"),"Actual after-reflected "+x+" bit retained.");
function toks(x){const a=[];let b="",dep=0;for(const c of x){if("([{⟨".includes(c))dep++;if(")]}⟩".includes(c))dep--;if(/\s/.test(c)&&dep===0){if(b){a.push(b);b="";}}else b+=c;}if(b)a.push(b);if(dep!==0)throw Error("Call nesting");return a;}
function call(anchor,start,end){const p=s.indexOf(anchor),q=s.indexOf(start,p),r=s.indexOf(end,q);if(p<0||q<0||r<0)throw Error("Call anchor");return toks(s.slice(q,r).trim());}
const ca=call("  have hMatchedFree :=","\n      (columnSum m N)","\n  have hSmall");
add("all43-arguments",ca.length===43&&ca.every((x,n)=>eq(x,B.args43[n])),ca.map((x,n)=>({parameter:D.free43.names[n],argument:x})));
const na=call("    have hNoEighteen :=","\n        (columnSum m N)","\n    exact hNoEighteen");
add("all44-arguments",na.length===44&&na.every((x,n)=>eq(x,n===43?"(by omega)":B.args43[n])),na.map((x,n)=>({parameter:D.no18.names[n],argument:x})));
for(const[n,anchor,start,end,w]of [
 ["room19","  have hURoom19","\n      (columnSum f U)","\n  have hNRoom",["(columnSum f U)","U","hAdmF","hURoom","hTwo","hThree","hF14"]],
 ["future7","  have hFuture :=","\n      t U f","\n  have hNotFourFive",["t","U","f","(by omega)","hf","(by omega)","hPrefixEight"]],
 ["room20","    have hURoom20","\n        (columnSum f U)","\n    have hNRoom18",["(columnSum f U)","U","hAdmF","hURoom19","hOne","hEighteen"]]
 ]){const args=call(anchor,start,end);add(n+"-all-arguments",args.length===w.length&&args.every((x,i)=>eq(x,w[i])),args.map((x,i)=>({parameter:D[n].names[i],argument:x})));}
add("room17-internal",s.includes("have hURoom : 17≤U := by omega")&&s.includes("have hURoom19 : 19≤U")&&s.includes("have hNRoom : 17<N := by omega"),"SAME stop8 width plus room7, no added hypothesis.");
add("room18-only-under-F17eighteen",s.includes("intro hEighteen\n    have hURoom20")&&s.includes("have hNRoom18 : 18<N := by omega"),"Temporary18 uses actual F1=16 symmetry room6.");
add("M-boundary-map-retained",s.includes("have hMK : ∀ i, i<N+1 →")&&ca[30]==="hMK","SAME growing map includes r=N.");
add("B-maps16-17",ca.includes("(hBF 16 (by omega))")&&ca.includes("(hBF 17 (by omega))"),"Actual adjacent canonical map, no point assumption added.");
const cguards=["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=7","columnSum f W 10=18","columnSum f W 11=3","columnSum f W 12=2","columnSum f W 13=15"];
const cr=P.prop(D.future7.result),futureCases=[["no45",[1,1,2],false],["no8",[1,2],true],["no17",[2],true]];
for(const[name,path,needsZero]of futureCases){
 const r=peel(P.afterArrows(P.project(cr,path),cguards).raw);
 add("canonical-"+name+"-same-aliases",r.lets.length===8&&r.lets[0][0]==="N"&&eq(r.lets[0][1],"W+3"),r.lets);
 const cg=["backCarry r N 13=1","s 13=0","columnSum f W 14=4","columnSum f W 15=16"];
 if(needsZero)cg.push("columnSum f W 16=0");
 const t=P.afterArrows(r.body,cg).raw;
 const want=name==="no45"?"columnSum f W 16≠4 ∧ columnSum f W 16≠5":name==="no8"?"columnSum f W 17≠8":"columnSum f W 17≠17";
 add("canonical-"+name+"-exact-result",eq(t,want),t);
}
for(const[name,line]of[
 ["no45","hFuture.1.1.2 hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero hF14 hF15"],
 ["no8","hFuture.1.2 hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero hF14 hF15 hF16"],
 ["no17","hFuture.2 hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero hF14 hF15 hF16"]])add("canonical-"+name+"-application",s.includes(line),line);
const chosen=[];
for(let x=0;x<=7;x++)if(x!==4&&x!==5)chosen.push(x);
add("F16-finite-Nat-complement",JSON.stringify(chosen)==="[0,1,2,3,6,7]",chosen);
const interval=[];
for(let x=8;x<=18;x++)if(![8,17,18].includes(x))interval.push(x);
add("F17-finite-Nat-complement",JSON.stringify(interval)==="[9,10,11,12,13,14,15,16]",interval);
add("final-free-record-retained",s.includes("exact ⟨by omega,by omega,hFree⟩"),"Bounds append to complete corrected actual carries.");
add("prefix-extraction",s.includes("hNine 6 (by decide) (by omega)")&&s.includes("hNine 7 (by decide) (by omega)")&&s.includes("simp only [hZero,hOne,hTwo,hThree,hFour,hFive,hSix,hSeven]"),"Both six/seven nines follow SAME stop8, not a new prefix premise.");
add("no-guard-callers",!d.domain.includes("DoubleLowGuard")&&!d.domain.includes("columnSum f U 16")&&!d.domain.includes("Palindrome"),"Only original24 callers.");
add("no-old198-import",!/^import P196\.Direct196Nongrowth\.(GrowingZeroZeroSixteenZeroFollowing|GroupThreeMatchedSevenThreeFourSixteenZero)\s*$/m.test(s),B.imports);
add("corrected200-import-chain",B.suppliers.no18.source.raw.includes("import P196.Direct196Nongrowth.GroupThreeMatchedSevenThreeFourSixteenZeroFreePorts")&&!B.suppliers.no18.source.raw.includes("import P196.Direct196Nongrowth.GroupThreeMatchedSevenThreeFourSixteenZero\n"),"Only corrected200 imported.");
add("blocked-R0-inverse",s.replace(B.donor.literal_helpers,"undefined")===I.r0_source.raw&&pin(I.r0_source.raw).git_blob===I.r0_source.pin.git_blob,"Original missing-helper draft preserved; one exact literal insertion.");
add("no-missing-token",!s.includes("\nundefined\n")&&!s.includes("sorry")&&!s.includes("admit")&&!/\bby_contra\b/.test(s),"Static source blockers absent.");
add("same-full-audit",a===I.r0_audit_raw,"Audit is byte-identical across the helper insertion.");
const current=I.shared_current,oldShared=I.shared_old;
add("shared-current-hash",pin(current.source.raw).git_blob===current.source.pin.git_blob,current.source.pin);
add("shared-public30-identical",P.decl(current.source.raw,"theorem after_twelve_thirteen_guarded_profiles").header===P.decl(oldShared.raw,"theorem after_twelve_thirteen_guarded_profiles").header,"Root-selected private-proof repair retains the used public contract.");
const findings=[
 "Original24 domain and every previous conclusion retained on the SAME canonical rows and matchedStop.",
 "F10eighteen is obtained from the inherited matched-seven theorem.",
 "F16zero/one/two/three/six/seven are all retained; zero is not excluded.",
 "The complete196 small-port record is appended, not only its numerical upper bound.",
 "The complete corrected200 free-port record retains all four reflected-after bits.",
 "SAME stop8 and F2/F3/F14 supply19<=U internally; temporaryF17eighteen supplies20<=U.",
 "The growing map remains boundary-inclusive, and actual B-to-F16/17 maps are supplied.",
 "Canonical201 supplies no-four/no-five, no-eight and no-seventeen under the exact original future guard.",
 "Matched202 excludes eighteen only after the internally derived strict room.",
 "Rejected198 is not imported or used; its publication remains explicitly rejected history.",
 "The missing-helper R0 source is preserved; the public type and full audit did not change.",
 "New supplier proofs are reused at their source-only author scope; this checker does not promote their independence or native status.",
 "Root reported shared101 selected0e5 native admission; only its exact source/public contract was read here, with failed0382 history retained.",
 "Author DATA checks and portable reproduction are not Lean compilation; no host/native/ref action."
];
return{schema:"p196-cut8-sixteen-free-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:findings.length,check_results:C,finding_results:findings,outputs:Object.fromEntries(Object.entries(I.outputs).map(([n,v])=>[n,v.pin])),native:0};
}
