"use strict";
function check(A){
 const I=A.build_input,O=A.outputs;
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")();
 const checks=[],findings=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const same=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const [k,v]of Object.entries(O))ok("whole-output-"+k,same(v.raw,v.pin));
 for(const [k,v]of Object.entries({parent:I.parent,point:I.point,future_parent:I.future_parent,older_parent:I.older_parent,frame:I.frame,allguards:I.allguards})){
  ok("whole-input-source-"+k,same(v.source.raw,v.source.pin));
  ok("whole-input-audit-"+k,same(v.audit.raw,v.audit.pin));
 }
 ok("whole-Foundation",same(I.foundation.raw,I.foundation.pin));
 ok("whole-Double",same(I.double.raw,I.double.pin));
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),pd=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),ad=P.decl(T,"example"),pad=P.decl(I.parent.audit.raw,"example");
 ok("original24",d.names.length===24,{arguments:d.names});
 ok("exact-original-domain",d.domain===pd.domain);
 ok("exact-original-audit-domain",ad.domain===pad.domain);
 const inverse=d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal);
 ok("whole-header-inverse",inverse===pd.header);
 const auditInverse=T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(I.module+"."+I.endpoint).join(I.parent.module+"."+I.parent.endpoint).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-audit-inverse",auditInverse===I.parent.audit.raw);
 const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),auditOld=P.prop(I.auditOldPal),auditNow=P.prop(I.auditNewPal);
 ok("same-Pal-guard",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
 ok("whole-old-Pal-result-left",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
 ok("whole-old-audit-result-left",auditNow.right.kind==="and"&&P.compact(auditNow.right.left.raw)===P.compact(auditOld.right.raw));
 ok("exact-new-result",P.compact(now.right.right.raw)===P.compact(I.extra));
 ok("same-expanded-extra-in-audit",P.compact(auditNow.right.right.raw)===P.compact(I.extra));
 const result=P.afterArrows(now.right.right,I.guards);
 ok("five-existing-conclusion-guards",I.guards.length===5&&result.kind==="and");
 ok("new-negative",P.compact(result.left.raw)==="columnSumfU14≠14");
 ok("remaining-three",P.compact(result.right.raw)==="columnSumfU14=5∨columnSumfU14=6∨columnSumfU14=15");
 const base=P.project(old.right,I.paths.base),following=P.project(old.right,I.paths.following),older=P.project(old.right,I.paths.older);
 ok("exact-four-parent-base",P.compact(base.raw)===P.compact(P.prop(I.future_parent.source_old_pal).right.raw));
 const fd=P.decl(I.future_parent.source.raw,"theorem "+I.future_parent.endpoint),od=P.decl(I.older_parent.source.raw,"theorem "+I.older_parent.endpoint);
 ok("following-retained-public-type",fd.header.includes(following.raw));
 ok("older-retained-public-type",od.header.includes(older.raw));
 P.afterArrows(following,I.guards);ok("following-guards-exact",true);
 P.afterArrows(older,I.guards);ok("older-guards-exact",true);
 const room=P.afterArrows(P.project(base,I.paths.base_room),[I.guards[0]]);
 ok("internal-room-sixteen",P.compact(P.spine(room)[0].raw)==="16≤N");
 const f8=P.afterArrows(P.project(base,I.paths.base_F8),[I.guards[0]]);
 ok("retained-F8zero",P.compact(P.spine(f8)[0].raw)==="columnSumfU8=0");
 const fbody=fd.body,obody=od.body;
 const expectedFuture=fbody.slice(fbody.indexOf("  let futureF"),fbody.indexOf("  have hNarrow")).replaceAll("hExisting","hBase");
 const expectedOlder=obody.slice(obody.indexOf("  obtain ⟨z,Z"),obody.indexOf("  have hOld"));
 ok("literal-future-projection-block",I.copied_blocks.future===expectedFuture);
 ok("literal-five-older-map-block",I.copied_blocks.older===expectedOlder);
 ok("literal-five-private-helpers",S.includes(I.donor.literal_helpers));
 for(const text of ["same_actual_previous_step t 8","same_actual_previous_step t 7","same_actual_previous_step t 6","same_actual_previous_step t 5","same_actual_previous_step t 4"])
  ok("same-adjacent-time-"+text,I.proof.includes(text));
 for(const h of ["hMK","hKJ","hJC","hCB","hBF"])
  ok("exact-column15-map-"+h,I.proof.includes("("+h+" 15 (by omega))"));
 ok("same-tuple-retained",I.proof.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-stop-retained",I.proof.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 ok("explicit-private-helper-import",I.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"));
 ok("no-new-canonical-witness",!I.proof.includes("canonical_exists"));
 ok("no-unchecked-source-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(S));
 ok("no-unavailable-by-contra",!S.includes("by_contra"));
 function terms(raw){
  const pairs={"(":")","[":"]","{":"}","⟨":"⟩"},stack=[],out=[];let start=-1;
  for(let i=0;i<=raw.length;i++){const c=raw[i]||" ";if(start<0&&!/\s/.test(c))start=i;
   if(pairs[c])stack.push(pairs[c]);else if(stack.length&&c===stack[stack.length-1])stack.pop();
   if(start>=0&&/\s/.test(c)&&!stack.length){out.push(raw.slice(start,i));start=-1;}}
  if(stack.length)throw Error("argument delimiter");return out;
 }
 const calls=[];
 for(const [name,arity,next]of [
  ["matched_eight_seventeen_forces_next_zero",28,"    have hF15"],
  ["fourteen_zero_forces_preceding_three",38,"    have hS3"]]){
   const marker="HighSeventeenNineElevenFourteenObstruction."+name;
   const at=I.proof.indexOf(marker),end=I.proof.indexOf(next,at),ts=terms(I.proof.slice(at+marker.length,end));
   ok("complete-argument-count-"+name,ts.length===arity,{count:ts.length});
   const decl=P.decl(I.point.source.raw,"theorem "+name);
   ok("exact-supplier-arity-"+name,decl.names.length===arity);
   calls.push({name,arity,arguments:ts});
 }
 const ac=calls[1].arguments;
 ok("all-nine-physical-future-maps",ac.slice(26,35).every(x=>x==="rfl"));
 ok("generic38-previous-low-frame",ac[36]==="⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩");
 ok("generic28-older-next-low-frame",calls[0].arguments[26]==="⟨hKL15,hJL15,hCL15,hBL15⟩");
 ok("generic28-same-M-phase",calls[0].arguments[25]==="⟨hFourteenFrame.1,hMLow15⟩");
 ok("only-guard14-applied",I.proof.includes("hGuards 14 (by dsimp [futureWidth]; omega)")&&!/hGuards (?:15|16)/.test(I.proof));
 ok("actual-allguards-original-call",I.proof.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF7 hF8"));
 ok("correct-reflected-inlet-index",I.proof.includes("carry futureS (futureWidth+1-1-14)")&&I.proof.includes("carry futureV (futureWidth+1-1-14)"));
 ok("coefficient-three-contradiction",I.proof.includes("have hS3 : futureS 14=3 := hThree.1")&&I.proof.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS3] using hGuard14"));
 ok("no-selected-frame-added",!I.extra.includes("FullProfiledRun"));
 ok("source-axioms",S.includes("#print axioms "+I.endpoint));
 ok("audit-axioms",T.includes("#print axioms "+I.module+"."+I.endpoint));
 findings.push(
 {id:"A1",text:"All24 original callers, the whole1e164 parent, the same eight older witnesses and matchedStop are retained by exact inverse."},
 {id:"A2",text:"The existing high17 parent supplies16≤N internally, so the new maps at15 require no extra room premise."},
 {id:"A3",text:"The same canonical older map block supplies M→K growth and K→J→C→B→F nongrowth, including every exact point15 application."},
 {id:"A4",text:"The following and older projections are checked against their complete retained public type slices; the four-parent alias retracts exactly."},
 {id:"A5",text:"The old14 coefficient profiles provide all full28 premises; all previous M phases remain in the generic domain."},
 {id:"A6",text:"The new full38 consumes the same iterated future rows and actual lowDUR14 ports, with nine definitional point maps."},
 {id:"A7",text:"Only the already derived actual S14 DoubleLowGuard is used. No S15 guard, tail, selected-frame or new actual caller is introduced."},
 {id:"A8",text:"The first new theorem forces F15zero; the second forces S14three. The exact DoubleLowGuard definition rejects residue3 for all inlets."},
 {id:"A9",text:"F14five/six/fifteen remain. The current cut8 free-port branch, both original M8 phases, and the disjoint one-arm result are preserved."},
 {id:"A10",text:"The generic point authority is author2111+10, not independent. Parent author206+15 and all earlier coverage qualifications remain."},
 {id:"A11",text:"No native compilation, original acquisition, old census, old producer, or supplier author suite was run by this checker."},
 {id:"A12",text:"Source-only composition verification is distinct from independent proof review and native Lean admission."}
 );
 return{schema:"p196-nine-eleven-not-fourteen-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,calls,authority:{parent:I.parent.authority,point:I.point.authority,frame:I.frame.authority,allguards:I.allguards.authority},native:0};
}
