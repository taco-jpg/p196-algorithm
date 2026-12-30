function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project};")();
 const checks=[],findings=[],add=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
 const C=P.compact,B=I.build_input,O=I.outputs,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const valid=x=>{const z=pin(x.raw);return z.git_blob===x.pin.git_blob&&z.bytes===x.pin.bytes&&z.sha256===x.pin.sha256;};
 for(const[k,x]of Object.entries(O))add("output-pin:"+k,valid(x),x.pin);
 for(const[k,x]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,point_source:B.point.source,point_audit:B.point.audit,frame_source:B.frame.source,frame_audit:B.frame.audit,foundation:B.foundation}))add("dependency-pin:"+k,valid(x),x.pin);
 add("saved-before-build",I.build_receipt.genuinely_saved_before_execution&&I.build_receipt.executions===2&&I.build_receipt.whole_outputs_identical,I.build_receipt);
 add("GET-qualification",I.build_receipt.git_get_readback_before_execution===false&&I.build_receipt.qualification.includes("Root explicitly authorized"),"Actual create is separate from pending GET; no readback claim");
 const d=P.decl(O.source.raw,"theorem "+B.endpoint),pd=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint);
 const ad=P.decl(O.audit.raw,"example");
 add("original24",d.names.length===24&&JSON.stringify(d.names)===JSON.stringify(pd.names),d.names);
 add("whole24-domain",d.domain===pd.domain,d.domain);
 const inverse=d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal);
 add("whole-parent-header-inverse",inverse===pd.header,{parent:pin(pd.header),inverse:pin(inverse)});
 const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
 const ai=O.audit.raw.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal);
 add("whole-audit-inverse",ai===B.parent.audit.raw,{parent:B.parent.audit.pin,inverse:pin(ai)});
 add("whole-proof-body",d.body.trim()===B.proof.trim(),d.body.length);
 add("one-public",O.source.raw.match(/^theorem /gm).length===1,"One full24 endpoint");
 add("literal-full-audit",O.audit.raw.includes("exact "+newfq)&&O.audit.raw.includes("#print axioms "+newfq),ad.result.length);
 add("no-bypass",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bnative_decide\b|\bby_contra\b)/.test(O.source.raw),"No holes, new axioms, native_decide or unsupported tactic");
 const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
 add("same-Pal-domain",C(np.left.raw)===C(op.left.raw)&&C(na.left.raw)===C(oa.left.raw),np.left.raw);
 add("whole-Pal-parent",np.right.kind==="and"&&C(np.right.left.raw)===C(op.right.raw),{parent_characters:op.right.raw.length});
 add("whole-audit-Pal-parent",na.right.kind==="and"&&C(na.right.left.raw)===C(oa.right.raw),{parent_characters:oa.right.raw.length});
 add("new-clause-exact",C(np.right.right.raw)===C(B.extra)&&C(na.right.right.raw)===C(B.extra),B.extra);
 add("same-parent-call",B.proof.includes(B.parent.module.replace("P196.Direct196Nongrowth.","")+"."+B.parent.endpoint+"\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"),"All24 original arguments in original order");
 for(const s of ["refine ⟨hParent.1,?_⟩","hParent.2 hr6 hD5 hThird","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])add("same-witness:"+s,B.proof.includes(s),s);
 add("no-new-witness",!B.proof.includes("canonical_exists")&&!B.proof.includes("choose "),["Same j,k,m,w,J,K,N,Q,matchedStop retained"]);
 add("no-extra-guard",!B.extra.includes("DoubleLowGuard")&&!B.proof.includes("actual_seven_step_guards")&&!B.proof.includes("all_guards"),"No new guard premise or new actual transport");
 const nodes={};for(const[k,p]of Object.entries({room:B.paths.room,F8:B.paths.F8,future:B.paths.future}))nodes[k]=P.project(op.right,p);
 add("room-selector",C(nodes.room.raw).startsWith(C("columnSum f U 7=17 → 16≤N ∧")),nodes.room.raw);
 add("F8-selector",C(nodes.F8.raw).startsWith(C("columnSum f U 7=17 → columnSum f U 8=0 ∧")),nodes.F8.raw);
 let fn=nodes.future;for(const h of ["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9"]){add("future-arrow:"+h,fn.kind==="arrow"&&C(fn.left.raw)===C(h),fn.left.raw);fn=fn.right;}
 let future=P.spine(fn)[0].raw.trim(),lets=[];while(future.startsWith("let ")){const m=future.match(/^let (\w+) := ([^\n]+)\n\s*/);if(!m)throw Error("let extraction");lets.push([m[1],m[2]]);future=future.slice(m[0].length);}
 add("all-ten-SAME-aliases",JSON.stringify(lets)===JSON.stringify(B.futureLets),lets);
 add("whole-future-record",C(future)===C(B.futureBody),{characters:future.length});
 add("literal-future-change",B.proof.includes("change "+B.futureBody+" at hFuture"),"Complete inferred type retained");
 const fb=P.prop(future),f={};for(const[k,p]of Object.entries(B.paths.futureFields)){f[k]=P.project(fb,p);add("future-field:"+k,!!f[k]&&f[k].raw.length>0,{path:p,type:f[k].raw});}
 add("old-nine-arrow",C(f.oldNine.raw).startsWith(C("futureF 11=9 →"))&&C(f.oldNine.raw).includes(C("futureF 12=futureD 12+9")),f.oldNine.raw);
 add("fourteen-affine",C(f.fourteen.raw).includes(C("futureF 13+5=futureD 13+9*backCarry futureF U 13"))&&C(f.fourteen.raw).includes(C("futureA 13=futureD 13"))&&C(f.fourteen.raw).includes(C("futureE 13=futureD 13+4")),f.fourteen.raw);
 add("return-D5-Q3",C(f.returnTwelve.raw).includes(C("futureD 12=5 ∧ futureU 12=10 ∧ futureR 12=1 ∧ futureQ 12=3")),f.returnTwelve.raw);
 const splitOr=q=>q.kind==="or"?splitOr(q.left).concat(splitOr(q.right)):[q];
 const mode=P.spine(f.nextThree.right)[2],rows=splitOr(mode);
 add("four-retained-rows",rows.length===4,rows.map(x=>x.raw));
 const d13=rows.map(x=>Number(x.raw.match(/^futureD 13=(\d+)/)[1]));
 add("unique-D13-seven",JSON.stringify(d13)==="[7,8,8,9]",d13);
 const row=rows[0].raw;
 for(const s of ["futureQ 13=1","backCarry futureD futureWidth 14=0","backCarry futureU futureWidth 14=1","backCarry futureR futureWidth 14=1","carry futureD 14=0","carry futureU 14=1","carry futureR 14=1","carry futureS 14=0"])add("inlet-from-row:"+s,C(row).includes(C(s)),s);
 add("S-current-back-zero",C(f.nextCommonSBack.raw)===C("backCarry futureS (futureWidth+1) 14=0"),f.nextCommonSBack.raw);
 add("V-current-back-zero",C(f.nextCommonVBack.raw)===C("backCarry futureV (futureWidth+1) 14=0"),f.nextCommonVBack.raw);
 add("V-current-low-one",C(f.nextCommonVLow.raw)===C("carry futureV 14=1"),f.nextCommonVLow.raw);
 const scalar=[];for(let d13=7;d13<=9;d13++)for(let b=0;b<=1;b++)if(11+5===d13+9*b)scalar.push({d13,b,A13:d13,E13:d13+4});
 add("exact-inlet-bridge",JSON.stringify(scalar)===JSON.stringify([{d13:7,b:1,A13:7,E13:11}]),scalar);
 add("bound-api",B.foundation.raw.includes("theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)")&&B.proof.includes("backCarry_bounded futureF U 13 hAdmF.2.2.1"),"Actual admissibility bound");
 const frame=P.decl(B.frame.source.raw,"theorem "+B.frame.endpoint);
 add("frame-full7",frame.names.length===7,{arity:frame.names.length,domain:frame.domain});
 add("frame19-obtain",B.proof.includes("obtain ⟨hSame,hFG,hAG,hEG,hDNg,hUNg,hRNg,hQG,\n    hA,hE,hD,hU,hR,hQ,hS,hV,hSNg,hVNg,hWNg⟩"),"All19 ordered facts retained");
 function tokens(s){let out=[],start=0,depth=0;for(let i=0;i<s.length;i++){let c=s[i];if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){let t=s.slice(start,i).trim();if(t)out.push(t);start=i+1;}}let t=s.slice(start).trim();if(t)out.push(t);return out;}
 function app(name,end){const at=B.proof.indexOf(name);if(at<0)throw Error(name);const raw=B.proof.slice(at+name.length,B.proof.indexOf(end,at));return tokens(raw);}
 const a29=app("HighSeventeenNineElevenFollowing.after_one_four_seven_eight","  have hD14");
 const a20=app("HighSeventeenNineElevenFollowing.three_growing_eleven_seven_next","  exact ⟨hFront");
 add("complete29-application",a29.length===29,a29);
 add("complete20-application",a20.length===20,a20);
 const e29=P.decl(B.point.source.raw,"theorem after_one_four_seven_eight"),e20=P.decl(B.point.source.raw,"theorem three_growing_eleven_seven_next");
 for(const[e,a]of [[e29,a29],[e20,a20]])for(let j=0;j<a.length;j++)add("argument:"+e.marker+":"+e.names[j],a[j].length>0,{name:e.names[j],actual:a[j]});
 add("exact29-pointmaps",a29.slice(21,26).every(x=>x==="rfl"),"Five SAME local nextColumns maps");
 add("exact20-pointmaps",a20.slice(13,16).every(x=>x==="rfl"),"Three SAME growing nextColumns maps");
 add("internal-room",B.proof.includes("have hNRoom : 16≤N")&&B.proof.includes("(by dsimp [futureWidth]; omega)")&&B.proof.includes("hAdmF hA hE (by omega)"),"N≥16 and U=N+1 from unchanged parent");
 add("no-old-suite-replay",I.reuse_policy==="Types/projections only; supplier proofs and old DATA are not executed.",I.reuse_policy);
 findings.push(
 "All original24 callers and the entire previous theorem/audit contract are preserved by exact inverse.",
 "The SAME original eight witnesses and matchedStop are retained; no canonical witness is substituted.",
 "The new bound is only inside the existing future-Palindrome clause and the explicit F7seventeen/F9zero/F11nine/F12fourteen/F13eleven branch.",
 "The retained high17 clause givesN≥16 andU=N+1; both new point rooms follow internally.",
 "The existing future13 record forcesQ12three andD13seven; the other three retained rows are excluded by that exact value.",
 "All low01101/reflected01100 ports for the new29 are supplied by the SAME retained future rows.",
 "Previous F/A/E11/7/11 and actual carries101 are derived without a new future guard or tail premise.",
 "The new29 at14 andnew20 at13 are applied with all arguments and exact same-row maps.",
 "The complete new point conclusions are appended, including the affine F14/backF14 correlation.",
 "The parent and new point retain their separate author-only/peer-pending qualifications; no transitive promotion.",
 "Git create receipts are genuine, while GET readbacks are pending quota recovery; code/input creation precedes execution.",
 "No host/native/original/ref action or prior supplier-suite replay occurred."
 );
 return{schema:"p196-nine-eleven-next-actual24-author-report-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED_GIT_GET_PENDING",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,complete_calls:{point29:a29,point20:a20},native:0};
}