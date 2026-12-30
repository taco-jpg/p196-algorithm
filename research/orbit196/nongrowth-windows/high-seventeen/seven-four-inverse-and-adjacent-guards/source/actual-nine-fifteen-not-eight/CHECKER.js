function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,afterArrows,spine,closeAt};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,label){const p=pin(x.raw);ok("whole-pin-"+label,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
for(const[k,x]of Object.entries(O))vp(x,k);
for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,point:I.point.source,point_audit:I.point.audit,donor:I.donor.source,following:I.old_following.source,frame:I.frame.source,guard:I.all_guards.source,foundation:I.foundation,double:A.double}))vp(x,k);
const source=O.source.raw,audit=O.audit.raw,D=P.decl(source,"theorem "+I.endpoint),B=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),PD=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
ok("exact-original24-domain",D.names.length===24&&D.domain===B.domain&&JSON.stringify(D.names)===JSON.stringify(B.names));
ok("complete-header-inverse",D.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===B.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("complete-audit-inverse",audit.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("whole-proof",D.body===I.proof);
ok("one-public",(source.match(/^theorem /gm)||[]).length===1);
ok("no-added-private-proof",(source.match(/^private theorem /gm)||[]).length===0);
ok("no-placeholder-or-native",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom )/m.test(source+audit));
ok("no-unavailable-tactic-or-lint-suppression",!/(?:by_contra|set_option linter|set_option warningAsError false)/.test(source));
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),aold=P.prop(I.auditOldPal),anow=P.prop(I.auditNewPal);
ok("same-future-Pal-guard",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("whole-old-Pal-result",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("new-conclusion-only",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("whole-old-audit-Pal-result",anow.kind==="arrow"&&anow.right.kind==="and"&&P.compact(anow.right.left.raw)===P.compact(aold.right.raw));
const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=14","columnSum f U 13=11","columnSum f U 14=15"];
ok("six-existing-branch-guards",P.compact(P.afterArrows(P.prop(I.extra),guards).raw)==="columnSumfU15≠8");
ok("same-witness-wrapper",D.body.startsWith(I.copied_wrapper.replace(...I.original_adapter.proofChanges[0])));
ok("same-j-k-m-w-and-widths",D.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",D.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
const donor=P.decl(I.donor.source.raw,"theorem "+I.donor.endpoint),donorPal=P.prop(I.donor.whole_pal);
ok("retained66-whole",P.compact(P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.to66]).raw)===P.compact(donorPal.right.raw));
ok("correct-before66-projection",P.compact(P.project(old.right,I.paths.toBefore66).raw)===P.compact(donorPal.right.left.raw));
ok("correct-base-projection",P.compact(P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.toBase]).raw)===P.compact(P.project(donorPal.right.left,[1,1,1,1]).raw));
const following=P.project(old.right,[...I.paths.toOldFf357,...I.paths.oldPaths.toFollowing]);
ok("correct-following-projection",P.compact(following.raw)===P.compact(I.old_following.contract));
ok("source-before66-alias",D.body.includes("have hPriorFollowing := hExisting.1.1.1.1")&&D.body.includes("have hBefore66 := hPriorFollowing.1.1.1.1"));
ok("source-base-and-following-aliases",D.body.includes("have hBase := hBefore66.1.1.1.1")&&D.body.includes("have hFollowing := hBefore66.1.1.1.2 hF7 hF9 hF11 hF12 hF13"));
const dFuture=donor.body.slice(donor.body.indexOf("    let futureF"),donor.body.indexOf("\n    obtain ⟨z,Z")).split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n");
const dWidth=donor.body.slice(donor.body.indexOf("    obtain ⟨z,Z"),donor.body.indexOf("    have hmA")).split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n");
ok("literal-inherited-future-derivation",I.donor.future_block===dFuture&&D.body.includes(dFuture));
ok("literal-internal-age-width",I.donor.width_block===dWidth&&D.body.includes(dWidth));
ok("no-new-age-caller",D.domain===B.domain);
const tail=P.afterArrows(following,guards.slice(0,5)).raw,start=tail.indexOf("(columnSum f U 14=5"),front=P.project(P.prop(tail.slice(start)),[2,2]);
const norm=s=>P.compact(s).replaceAll("(13+1)","14").replaceAll("(13+2)","15");
for(const[path,wanted]of [[[1],"futureA14=futureD14"],[[2,1],"futureE14=futureA14+7"],[[2,2,1],"(futureA14=7∨futureA14=8)"],[[2,2,2,2,1],"futureF14+2=futureD14+9*backCarryfutureFU14"]]){
 const actual=norm(P.project(front,path).raw).replace(/^\((.*)\)$/,"$1"),expected=wanted.replace(/^\((.*)\)$/,"$1");ok("front-projection-"+path.join("."),actual===expected,{actual});}
const fronts=[];for(const d of[7,8])for(const b of[0,1])if(15+2===d+9*b)fronts.push({F:15,A:d,E:d+7,D:d,Q_previous:1,backF:b});
ok("front15-unique",JSON.stringify(fronts)==='[{"F":15,"A":8,"E":15,"D":8,"Q_previous":1,"backF":1}]');
function args(text){const out=[];let token="",depth=0;for(const c of text.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(token){out.push(token);token="";}}else token+=c;}if(token)out.push(token);if(depth)throw Error("argument balance");return out;}
const label="HighSeventeenNineFifteenHighObstruction.fifteen_eight_forces_preceding_three",from=D.body.indexOf(label)+label.length,to=D.body.indexOf("\n  have hS3",from),ap=args(D.body.slice(from,to));
const expected=["futureF","futureA","futureE","futureD","futureU","futureR","futureQ","futureS","U","15","hAdmF","hA","hE","hD","hU","hR","hQ","(by decide)","(by omega)","hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG",...Array(9).fill("rfl"),"⟨hF14,hA14,hE14,hD14,hQ13⟩","⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩","hF15"];
ok("full38-point-application",ap.length===38&&JSON.stringify(ap)===JSON.stringify(expected));
ok("full38-point-contract",PD.names.length===38);
ok("point-final-equality-only",PD.names[37]==="hFEight"&&P.compact(PD.groups.find(g=>g.names.includes("hFEight")).type)==="fi=8");
const oldPD=P.decl(I.point.source.raw,"theorem fifteen_high_forces_preceding_three");
ok("first37-point-callers-literal",JSON.stringify(PD.groups.slice(0,-1))===JSON.stringify(oldPD.groups.slice(0,-1)));
let inverseProof=D.body;for(const [before,after]of [...I.original_adapter.proofChanges].reverse()){ok("unique-proof-inverse-"+before.slice(0,64),inverseProof.split(after).length===2);inverseProof=inverseProof.replace(after,before);}
ok("whole-original-proof-inverse",inverseProof===I.original_adapter.proof);
ok("no-new-physical-caller",PD.names.length===oldPD.names.length);
const bindings=PD.names.map((name,i)=>({name,argument:ap[i],type:PD.groups.find(g=>g.names.includes(name)).type}));
for(const b of bindings)ok("argument-"+b.name,b.argument===expected[PD.names.indexOf(b.name)]);
ok("all-nine-maps-definitional",ap.slice(26,35).every(x=>x==="rfl"));
ok("same-S14-result",D.body.includes("have hS3 : futureS 14=3 := hThree.1"));
const G=P.decl(I.all_guards.source.raw,"theorem "+I.all_guards.endpoint),F=P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint);
ok("existing-allguards7",G.names.length===7&&G.result.includes("∀ i, i<N+1"));
ok("existing-frame7",F.names.length===7);
ok("same-allguards-application",D.body.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF7 hF8"));
ok("guard14-current-and-next-inlet",D.body.includes("(carry futureS 14+carry futureS (futureWidth+1-1-14))")&&D.body.includes("(carry futureV 14+carry futureV (futureWidth+1-1-14))"));
ok("only-existing-S14-guard",D.body.includes("hGuards 14 (by dsimp [futureWidth]; omega)")&&!D.domain.includes("DoubleLowGuard"));
const def="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
ok("exact-Double-definition",A.double.raw.includes(def));
ok("residue-three-absent",!def.includes("a % 5 = 3"));
for(let l=0;l<=2;l++)for(let r=0;r<=2;r++){const x=3%5,guard=x===0||(x===1&&2*l+r<=5)||(x===2&&l===0&&r<=1)||(x===4&&(l===2||(l===1&&r>=1)));ok("S3-guard-inlets-"+l+"-"+r,!guard);}
ok("exact-final-guard-closure",D.body.endsWith("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS3] using hGuard14"));
const findings=["The original24 domain, complete parent result and fully expanded audit retract literally.","The same j/k/m/w and J/K/N/Q witnesses and the same matchedStop are retained.","The six implication guards occur only after the existing future palindrome assumption; the appended conclusion excludes F15=8.","The exact four-conjunct path to ff357 and the nested old66/base/following projections is checked structurally.","The previous Q13 and low D/U/R14 derivation is copied literally from the retained66 proof.","The retained following frame forces A14/D14=8 and E14=15 when F14=15.","The full38 point is applied at i15 with all nine maps definitionally equal and no tail assumption.","The physical source remains author-reviewed only in this packet; it is not reclassified as compiled.","The existing all-index actual guard supplies S14 on the very same seven-step row.","The residue-three contradiction uses no additional carry or selected-frame assumption.","The internal width/age proof is unchanged and adds no original caller.","All previous author-only or source-only dependency qualifications remain.","No old graph, census, supplier mathematical suite, native run or actual occurrence search was performed."];
return{schema:"p196-fifteen-eight-actual24-author-composition-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),check_results:checks,findings_detail:findings,full38_application:bindings,local_front:fronts,dependency_qualifications:{parent:I.parent.authority,point:I.point.authority,frame:I.frame.authority,all_guards:I.all_guards.authority},native:0};
}