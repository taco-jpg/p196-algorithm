function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project,afterArrows};")();
 const checks=[],findings=[],add=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
 const B=I.build_input,O=I.outputs,C=P.compact,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const valid=x=>{const p=pin(x.raw);return["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]);};
 for(const[k,x]of Object.entries(O))add("output-pin:"+k,valid(x),x.pin);
 for(const[k,x]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,point_source:B.point.source,point_audit:B.point.audit,canonical_donor:B.donor.source,foundation:B.foundation}))add("input-pin:"+k,valid(x),x.pin);
 add("genuine-inputs-before-build",I.build_receipt.saved_before_execution&&I.build_receipt.whole_executions===2&&I.build_receipt.whole_outputs_identical,I.build_receipt);
 for(const p of [I.builder_pin,I.build_input_pin,...Object.values(O).map(x=>x.pin)])add("post-recovery-readback:"+p.git_blob,I.readback.members.some(x=>x.git_blob===p.git_blob&&x.full_readback),p);
 const d=P.decl(O.source.raw,"theorem "+B.endpoint),pd=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),ad=P.decl(O.audit.raw,"example");
 add("full24-arity",d.names.length===24&&JSON.stringify(d.names)===JSON.stringify(pd.names),d.names);
 add("literal24-domain",d.domain===pd.domain,d.domain);
 const inv=d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal);
 add("whole-parent-header-inverse",inv===pd.header,{parent:pin(pd.header),inverse:pin(inv)});
 const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
 const ai=O.audit.raw.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal);
 add("whole-audit-inverse",ai===B.parent.audit.raw,{parent:B.parent.audit.pin,inverse:pin(ai)});
 add("exact-new-proof",d.body.trim()===B.proof.trim(),d.body.length);
 add("one-public",O.source.raw.match(/^theorem /gm).length===1,"One full24 endpoint");
 add("expanded-audit",O.audit.raw.includes("exact "+newfq)&&O.audit.raw.includes("#print axioms "+newfq),ad.result.length);
 add("no-holes-or-unsupported-tactic",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bnative_decide\b|\bby_contra\b)/.test(O.source.raw),"No proof holes, new axioms, native_decide or bare by_contra");
 const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
 add("same-Pal-domain",C(np.left.raw)===C(op.left.raw)&&C(na.left.raw)===C(oa.left.raw),np.left.raw);
 add("whole-parent-Pal",np.right.kind==="and"&&C(np.right.left.raw)===C(op.right.raw),op.right.raw.length);
 add("whole-parent-audit-Pal",na.right.kind==="and"&&C(na.right.left.raw)===C(oa.right.raw),oa.right.raw.length);
 add("exact-extra",C(np.right.right.raw)===C(B.extra)&&C(na.right.right.raw)===C(B.extra),B.extra);
 add("all24-parent-arguments",B.proof.includes(B.parent.module.replace("P196.Direct196Nongrowth.","")+"."+B.parent.endpoint+"\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"),"Original order");
 for(const s of ["refine ⟨hParent.1,?_⟩","hParent.2 hr6 hD5 hThird","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])add("same-witness:"+s,B.proof.includes(s),s);
 add("no-substituted-witness",!B.proof.includes("canonical_exists")&&!B.proof.includes("choose "),"Same eight witnesses and matchedStop");
 add("no-new-guard",!B.extra.includes("DoubleLowGuard")&&!B.proof.includes("actual_seven_step_guards"),"No new future guard or tail");
 const paths={};for(const[k,depth]of Object.entries(B.paths)){paths[k]=Array(depth-1).fill(1).concat(2);add("projection:"+k,!!P.project(op.right,paths[k]),paths[k]);}
 const room=P.project(op.right,paths.room);
 add("room16-from-parent",C(room.raw).startsWith(C("columnSum f U 7=17 → 16≤N ∧")),room.raw);
 const following=P.afterArrows(P.project(op.right,paths.following),B.guards);
 add("following-four-values",C(following.raw).includes(C("columnSum f U 14=5 ∨ columnSum f U 14=6 ∨ columnSum f U 14=14 ∨ columnSum f U 14=15")),following.raw);
 const future=P.afterArrows(P.project(op.right,paths.future13),B.guards.slice(0,3)),futureFields=P.spine(future);
 add("K11-selector",futureFields.length===3&&C(futureFields[2].raw)===C("columnSum f U 12=14 → columnSum k K 11=10"),futureFields[2].raw);
 const older=P.afterArrows(P.project(op.right,paths.old33),B.guards.slice(0,3).concat("columnSum k K 11=10"));
 const normal=older.raw.replace(/\(9\+([2345])\)/g,(_,v)=>String(9+Number(v)));
 add("exact-numeral-normalization",normal===B.donor.old33_normalized,normal);
 add("literal-normalized-change",B.proof.includes("change "+normal+" at hOld"),"Complete old33 record, only closed numeral atoms normalized");
 const os=P.spine(P.prop(normal));
 add("old33-common-four-fields",os.length===4,os.map(x=>x.raw.slice(0,140)));
 add("same-M-low14",C(os[0].raw)===C("carry (columnSum m N) 14=backCarry (columnSum m N) N 13"),os[0].raw);
 add("M13-affine",C(os[1].raw)===C("(columnSum m N) 13+5=(columnSum k K) 13+9*backCarry (columnSum m N) N 13"),os[1].raw);
 add("both-F12-arms",os[3].kind==="or",os[3].raw);
 const fourteen=P.spine(os[3].left),fifteen=P.spine(os[3].right);
 add("fourteen-arm-guard",C(fourteen[0].raw)===C("(columnSum f U) 12=14"),fourteen[0].raw);
 add("fifteen-arm-guard",C(fifteen[0].raw)===C("(columnSum f U) 12=15"),fifteen[0].raw);
 add("retained-low0101",C(fourteen[1].raw)===C("(carry (columnSum k K) 14=0 ∧ carry (columnSum j J) 14=1 ∧ carry (columnSum c C) 14=0 ∧ carry (columnSum b B) 14=1)"),fourteen[1].raw);
 const splitOr=q=>q.kind==="or"?splitOr(q.left).concat(splitOr(q.right)):[q];
 const rows=splitOr(fourteen[2]);add("four-old-alternatives",rows.length===4,rows.map(x=>x.raw));
 const selected=P.spine(rows[2]);add("selected-nine-fields",selected.length===9,selected.map(x=>x.raw));
 const expected=["(columnSum k K) 13=6","(columnSum j J) 13=13","(columnSum c C) 13=7","(columnSum b B) 13=15","(columnSum f U) 13=11","backCarry (columnSum k K) (N+1) 14=0","backCarry (columnSum j J) (N+1) 14=1","backCarry (columnSum c C) (N+1) 14=1","backCarry (columnSum b B) (N+1) 14=1"];
 for(let i=0;i<expected.length;i++)add("selected-field:"+i,C(selected[i].raw)===C(expected[i]),selected[i].raw);
 const evaluation=[];for(let bb=0;bb<=1;bb++)for(const[row,f13]of [[0,2+bb],[1,4],[2,11],[3,12+bb]])evaluation.push({bb,row,f13,selected:f13===11});
 add("only-third-row-has-F13eleven",evaluation.filter(x=>x.selected).every(x=>x.row===2)&&evaluation.filter(x=>x.selected).length===2,evaluation);
 add("B-bound-before-selection",B.proof.indexOf("have hBBack14")<B.proof.indexOf("have hPorts")&&B.proof.includes("backCarry_bounded (columnSum b B) (N+1) 14 hbA.2.2.1"),"Current explicit binary reflected bound");
 const mPhases=[];for(let back=0;back<=1;back++)for(let m=0;m<=18;m++)if(m+5===6+9*back)mPhases.push({m,back});
 add("both-M13-phases",JSON.stringify(mPhases)===JSON.stringify([{m:1,back:0},{m:10,back:1}]),mPhases);
 add("M-bound-before-phase",B.proof.indexOf("have hMBack13")<B.proof.indexOf("have hM13")&&B.proof.includes("backCarry_bounded (columnSum m N) N 13 hmA.2.2.1"),"No reflected-bit inference from a small unrelated coefficient");
 add("canonical-helper-block-literal",O.source.raw.includes(B.donor.literal_helpers)&&B.donor.source.raw.includes(B.donor.literal_helpers),{characters:B.donor.literal_helpers.length,donor:B.donor.source.pin});
 add("five-local-canonical-helpers",(B.donor.literal_helpers.match(/^private theorem /gm)||[]).length===5,"Copies are exact, private visibility local");
 add("explicit-PrefixObstruction-import",O.source.raw.includes("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n"),"Public canonical_columns_agree scope");
 add("same-canonical-setup",B.proof.includes(B.donor.canonical_setup)&&B.donor.source.raw.includes(B.donor.canonical_setup),{characters:B.donor.canonical_setup.length});
 for(const s of ["orbit 196 (t-8)","orbit 196 (t-7)","orbit 196 (t-6)","orbit 196 (t-5)","orbit 196 (t-4)","orbit 196 (t-3)"])add("actual-time:"+s,B.donor.canonical_setup.includes(s),s);
 for(const s of ["hMK : ∀ i, i<N+1","hKJ : ∀ i, i<N+1","hJC : ∀ i, i<N+1","hCB : ∀ i, i<N+1","hBF : ∀ i, i<N+1"])add("map-room:"+s,B.proof.includes(s),s);
 add("age-from-existing-width",B.proof.includes("have hNRoom : 16≤N")&&B.proof.includes("have ht : 8≤t := by omega")&&B.foundation.raw.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"),"N≥16,L=N+4,Z=L and2Z≤t+7 give t≥33≥8");
 const point=P.decl(B.point.source.raw,"theorem "+B.point.endpoint);
 add("point29-public-arity",point.names.length===29,point.names);
 function tokens(s){let out=[],start=0,depth=0;for(let i=0;i<s.length;i++){let c=s[i];if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){let t=s.slice(start,i).trim();if(t)out.push(t);start=i+1;}}let t=s.slice(start).trim();if(t)out.push(t);return out;}
 const callName="HighSeventeenNineElevenOlderNext.eleven_matched_following_profiles",at=B.proof.indexOf(callName),args=tokens(B.proof.slice(at+callName.length,B.proof.indexOf("  exact hPoint",at)));
 add("complete29-application",args.length===29,args);
 for(let i=0;i<args.length;i++)add("argument:"+point.names[i],args[i].length>0,{name:point.names[i],argument:args[i]});
 add("same-five-point-maps",JSON.stringify(args.slice(20,25))===JSON.stringify(["(hMK 14 (by omega))","(hKJ 14 (by omega))","(hJC 14 (by omega))","(hCB 14 (by omega))","(hBF 14 (by omega))"]),args.slice(20,25));
 add("all-original-inlets",JSON.stringify(args.slice(25))===JSON.stringify(["⟨hM13,hMLow14⟩","hPorts.2.1","hPorts.2.2","hF14"]),args.slice(25));
 const sub={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"14"};
 const expectedResult=point.result.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>sub[x]);
 add("complete-point-conclusion",expectedResult===B.result,expectedResult);
 const result=P.afterArrows(P.prop(B.extra),B.guards);
 add("no-dropped-point-fields",C(result.raw)===C(expectedResult),result.raw);
 add("reuse-only",I.reuse_policy==="No old supplier/census execution; contracts, projections and the new composition only.",I.reuse_policy);
 findings.push(
 "The entire full24 caller domain and previous theorem/audit conclusion retract exactly.",
 "The SAME j/k/m/w functions, J/K/N/Q widths and matchedStop are retained.",
 "The new conclusion remains under the original future-Palindrome and F7seventeen/F9zero/F11nine/F12fourteen/F13eleven guards.",
 "The parent supplies F14five/six/fourteen/fifteen and N≥16 internally.",
 "The exact retained future13 record supplies K11ten; no alternative canonical witness is introduced.",
 "The existing old33 conclusion gives four F12fourteen alternatives; an explicit actual Bback14≤1 leaves only the F13eleven row.",
 "That row gives K13six, next lows0101 and reflected ports0111 on the SAME rows.",
 "The retained affine M13 relation gives both one/ten phases, with lowM14=backM13 preserved.",
 "Five exact private canonical helpers and their actual adjacent-row construction are literal copies; PrefixObstruction is explicitly imported.",
 "All29 point arguments and all correlated conclusion fields are retained, including free reflected ports.",
 "Git creation preceded new build execution; post-recovery whole GET readbacks are recorded separately without rewriting quota-era history.",
 "This is author source review only. Parent and supplier qualifications remain separate; no native, original-provider, host or ref operation occurred."
 );
 return{schema:"p196-nine-eleven-older-actual24-author-report-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,complete_call:args,native:0};
}