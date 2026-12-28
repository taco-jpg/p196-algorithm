function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,afterArrows};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,label){const p=pin(x.raw);ok("whole-pin-"+label,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
for(const[k,x]of Object.entries(O))vp(x,k);
for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,point:I.point.source,point_audit:I.point.audit,donor:I.donor.source,following:I.old_following.source,frame:I.frame.source,foundation:I.foundation}))vp(x,k);
const source=O.source.raw,audit=O.audit.raw,D=P.decl(source,"theorem "+I.endpoint),B=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),PD=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
ok("original24-domain",D.names.length===24&&D.domain===B.domain&&JSON.stringify(D.names)===JSON.stringify(B.names));
ok("complete-header-inverse",D.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===B.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("complete-audit-inverse",audit.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("whole-proof",D.body===I.proof);
ok("one-public",(source.match(/^theorem /gm)||[]).length===1);
ok("no-new-private-proof",(source.match(/^private theorem /gm)||[]).length===0);
ok("no-placeholder-or-native",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom )/m.test(source+audit));
ok("no-unavailable-tactic-or-lint-suppression",!/(?:by_contra|set_option linter|set_option warningAsError false)/.test(source));
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),aold=P.prop(I.auditOldPal),anow=P.prop(I.auditNewPal);
ok("same-Pal-guard",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("whole-parent-result",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("new-conclusion-only",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("whole-audit-parent",anow.kind==="arrow"&&anow.right.kind==="and"&&P.compact(anow.right.left.raw)===P.compact(aold.right.raw));
const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=14","columnSum f U 13=11","columnSum f U 14=15"];
ok("six-existing-guards",P.compact(P.afterArrows(P.prop(I.extra),guards).raw)==="columnSumfU15≠4∧columnSumfU15≠13");
ok("same-wrapper",D.body.startsWith(I.copied_wrapper.replace(...I.original_adapter.proofChanges[0])));
ok("same-j-k-m-w",D.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-stop",D.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
const donor=P.decl(I.donor.source.raw,"theorem "+I.donor.endpoint),donorPal=P.prop(I.donor.whole_pal);
ok("retained66",P.compact(P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.to66]).raw)===P.compact(donorPal.right.raw));
ok("before66-path",P.compact(P.project(old.right,I.paths.toBefore66).raw)===P.compact(donorPal.right.left.raw));
ok("base-path",P.compact(P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.toBase]).raw)===P.compact(P.project(donorPal.right.left,[1,1,1,1]).raw));
const following=P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.toFollowing]);
ok("following-path",P.compact(following.raw)===P.compact(I.old_following.contract));
ok("six-level-source-path",D.body.includes("have hPriorFollowing := hExisting.1.1.1.1.1.1")&&D.body.includes("have hBefore66 := hPriorFollowing.1.1.1.1"));
ok("source-following-alias",D.body.includes("have hBase := hBefore66.1.1.1.1")&&D.body.includes("have hFollowing := hBefore66.1.1.1.2 hF7 hF9 hF11 hF12 hF13"));
const dFuture=donor.body.slice(donor.body.indexOf("    let futureF"),donor.body.indexOf("\n    obtain ⟨z,Z")).split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n");
ok("literal-future-derivation",I.donor.future_block===dFuture&&D.body.includes(dFuture));
ok("unused-age-transport-removed",!D.body.includes("DecimalWidthGrowth.numeric196_width_bounds")&&!D.body.includes("have hGuards"));
const tail=P.afterArrows(following,guards.slice(0,5)).raw,start=tail.indexOf("(columnSum f U 14=5"),followResult=P.prop(tail.slice(start)),front=P.project(followResult,[2,2]);
const norm=s=>P.compact(s).replaceAll("(13+1)","14").replaceAll("(13+2)","15");
for(const[path,wanted]of [[[1],"futureA14=futureD14"],[[2,1],"futureE14=futureA14+7"],[[2,2,1],"(futureA14=7∨futureA14=8)"],[[2,2,2,2,1],"futureF14+2=futureD14+9*backCarryfutureFU14"]]){
 const actual=norm(P.project(front,path).raw).replace(/^\((.*)\)$/,"$1"),expected=wanted.replace(/^\((.*)\)$/,"$1");ok("front-"+path.join("."),actual===expected,{actual});}
const small=norm(P.project(followResult,I.paths.smallS).raw);
ok("retained-S14-bound",small==="futureS14≤4",{actual:small});
ok("small-S-source-projection",D.body.includes("have hSSmall : futureS 14≤4 := hFollowing.2.1.1"));
const fronts=[];for(const d of[7,8])for(const b of[0,1])if(15+2===d+9*b)fronts.push({F:15,A:d,E:d+7,D:d,Q_previous:1,backF:b});
ok("front15-unique",JSON.stringify(fronts)==='[{"F":15,"A":8,"E":15,"D":8,"Q_previous":1,"backF":1}]');
function args(text){const out=[];let token="",depth=0;for(const c of text.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(token){out.push(token);token="";}}else token+=c;}if(token)out.push(token);if(depth)throw Error("argument balance");return out;}
const label="HighSeventeenNineFifteenHighObstruction.fifteen_four_thirteen_forces_preceding_large",from=D.body.indexOf(label)+label.length,to=D.body.indexOf("\n    have hLargeS",from),ap=args(D.body.slice(from,to));
const expected=["futureF","futureA","futureE","futureD","futureU","futureR","futureQ","futureS","U","15","hAdmF","hA","hE","hD","hU","hR","hQ","(by decide)","(by omega)","hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG",...Array(9).fill("rfl"),"⟨hF14,hA14,hE14,hD14,hQ13⟩","⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩","hChoice"];
ok("full38-application",ap.length===38&&JSON.stringify(ap)===JSON.stringify(expected));
ok("full38-contract",PD.names.length===38);
ok("final-choice-only",PD.names[37]==="hFFourThirteen"&&P.compact(PD.groups.find(g=>g.names.includes("hFFourThirteen")).type)==="fi=4∨fi=13");
const oldPD=P.decl(I.point.source.raw,"theorem fifteen_high_forces_preceding_three");
ok("first37-literal",JSON.stringify(PD.groups.slice(0,-1))===JSON.stringify(oldPD.groups.slice(0,-1)));
let forward=I.original_adapter.proof;
for(const[before,after]of I.original_adapter.proofChanges){ok("unique-proof-delta-"+before.slice(0,54),forward.split(before).length===2);forward=forward.replace(before,after);}
ok("whole-original-forward",forward===D.body);
let reverse=D.body;
for(let n=I.original_adapter.proofChanges.length-1;n>=0;n--){
 const[before,after]=I.original_adapter.proofChanges[n];
 if(after!==""){ok("unique-proof-inverse-"+n,reverse.split(after).length===2);reverse=reverse.replace(after,before);}
 else{
  let originalAtStep=I.original_adapter.proof;
  for(let j=0;j<n;j++)originalAtStep=originalAtStep.replace(...I.original_adapter.proofChanges[j]);
  const at=originalAtStep.indexOf(before),left=originalAtStep.slice(Math.max(0,at-100),at),right=originalAtStep.slice(at+before.length,at+before.length+100),anchor=left+right;
  ok("unique-omitted-age-anchor",reverse.split(anchor).length===2);
  reverse=reverse.replace(anchor,left+before+right);
 }
}
ok("whole-original-inverse",reverse===I.original_adapter.proof);
const bindings=PD.names.map((name,i)=>({name,argument:ap[i],type:PD.groups.find(g=>g.names.includes(name)).type}));
for(const b of bindings)ok("argument-"+b.name,b.argument===expected[PD.names.indexOf(b.name)]);
ok("nine-definitional-maps",ap.slice(26,35).every(x=>x==="rfl"));
const large=P.project(P.prop(PD.result),[2,1]);
ok("same-S-choice-result",P.compact(large.raw)==="s(i-1)=10∨s(i-1)=11");
ok("actual-choice-projection",D.body.includes("rcases hLarge.2.1 with hTen | hEleven <;> omega"));
ok("no-new-allguards",!D.body.includes("actual_high_seventeen_zero_all_guards")&&!D.domain.includes("DoubleLowGuard"));
ok("internal-room",D.body.includes("have hNRoom : 16≤N")&&D.body.includes("hAdmF hA hE hD hU hR hQ (by decide) (by omega)"));
ok("existing-frame7",P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint).names.length===7);
ok("final-two-negations",D.body.endsWith("exact ⟨fun hFour => hNoChoice (Or.inl hFour),\n    fun hThirteen => hNoChoice (Or.inr hThirteen)⟩"));
for(const s of[10,11])ok("large-versus-small-"+s,!(s<=4));
const findings=[
"The exact original24 caller domain and the entire edbd parent conclusion retract literally.",
"The same j/k/m/w, J/K/N/Q and matchedStop are retained throughout.",
"All six coefficient branch guards remain conclusion-side beneath the existing future palindrome.",
"The six-conjunct path to ff357 and nested old66/base/following projections are checked against complete parent bytes.",
"The inherited Q13 and lower D/U/R14 derivation remains literal.",
"F14fifteen forces the same A14/D14eight and E14fifteen through the retained following frame.",
"The generic full38 is applied at i15 to the same nine definitional maps and both coefficient phases.",
"The exact retained S14 upper bound is projected from hFollowing.2.1.1.",
"The new point returns S14ten or eleven, contradicting that upper bound without invoking another palindrome guard.",
"The obsolete age/allguards tail is removed exactly; no original caller or selected-frame premise is added.",
"The public result preserves both explicit exclusions rather than selecting a carry phase.",
"The new38 supplier remains author-only/source-only; earlier613 parent and all pending transitive qualifications remain distinct.",
"No old graph, census, supplier mathematical suite, native execution or actual occurrence search was replayed."];
return{schema:"p196-fifteen-four-thirteen-actual24-author-composition-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),check_results:checks,findings_detail:findings,full38_application:bindings,local_front:fronts,dependency_qualifications:{parent:I.parent.authority,point:I.point.authority,frame:I.frame.authority},native:0};
}