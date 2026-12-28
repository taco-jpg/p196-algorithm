function check(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact};")(),checks=[];
 const ok=(name,test,details)=>{if(!test)throw Error("FAILED "+name+(details===undefined?"":" "+JSON.stringify(details)));checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const vp=(label,x)=>{const p=pin(x.raw);ok("whole-pin-"+label,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));};
 for(const[k,x]of Object.entries(O))vp(k,x);
 for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,point:I.point.source,point_audit:I.point.audit,point_packet:I.point.packet,point_reproduction:I.point.reproduction,point_ledger:I.point.ledger,frame:I.frame.source,all_guards:I.all_guards.source,Foundation:I.foundation,Double:I.double,following:I.following.source,eight:I.eight.source,width_donor:I.width_donor.source}))vp(k,x);
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),point=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
 ok("original24-domain",d.names.length===24&&d.domain===old.domain&&JSON.stringify(d.names)===JSON.stringify(old.names));
 ok("whole-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 ok("whole-audit-inverse",T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
 ok("whole-proof",d.body===I.proof);ok("only-one-public",(S.match(/^theorem /gm)||[]).length===1);ok("no-new-private-proof",!/^private theorem /m.test(S));
 const op=P.prop(I.sourceOldPal),np=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
 ok("same-Pal-guard",op.kind==="arrow"&&np.kind==="arrow"&&P.compact(op.left.raw)===P.compact(np.left.raw));
 ok("whole-old-Pal-result",np.right.kind==="and"&&P.compact(np.right.left.raw)===P.compact(op.right.raw));
 ok("whole-old-audit-Pal-result",na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
 ok("new-result-conclusion-only",P.compact(np.right.right.raw)===P.compact(I.extra));
 const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=8"];
 ok("exact-eight-conclusion-side-guards",P.compact(P.afterArrows(P.prop(I.extra),guards).raw)==="backCarry(columnSumfU)U18=0∧backCarry(columnSumfU)U19=0∧columnSumfU19≤9");
 ok("whole-SAME-witness-wrapper",d.body.startsWith(I.copied_wrapper));
 ok("SAME-eight-witnesses",d.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("SAME-matchedStop",d.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
 const b=P.project(op.right,I.paths.base),foll=P.afterArrows(P.project(op.right,I.paths.following),guards),eightRaw=P.afterArrows(P.project(op.right,I.paths.eight),guards).raw,tenRaw=P.afterArrows(P.project(op.right,I.paths.ten),guards.slice(0,7)).raw;
 function lets(raw){let r=raw.trim();const defs=[];while(r.startsWith("let ")){const e=r.indexOf("\n");if(e<0)throw Error("let without body");defs.push(r.slice(0,e));r=r.slice(e+1).trimStart();}return{defs,node:P.prop(r)};}
 const eight=lets(eightRaw),ten=lets(P.project(P.prop(tenRaw),[2,2,2,2,2]).raw),expectedLets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)"];
 ok("SAME-eight-future-aliases",JSON.stringify(eight.defs)===JSON.stringify(expectedLets));
 ok("SAME-ten-future-aliases",expectedLets.every((v,i)=>P.compact(ten.defs[i])===P.compact(v)));
 const norm=x=>P.compact(x).replaceAll("(17+1)","18").replaceAll("(17+2)","19").replaceAll("(16+1)","17");
 function pp(label,node,path,want){const x=P.project(node,path).raw;ok(label,norm(x)===norm(want),{path,actual:x});}
 pp("retained-room16",P.afterArrows(P.project(b,I.paths.base_room),[guards[0]]),[1],"16≤N");
 pp("retained-F8zero",P.afterArrows(P.project(b,I.paths.base_F8),[guards[0]]),[1],"columnSum f U 8=0");
 pp("current-F17ten",eight.node,[1,1],"(columnSum f U) 17=10");
 pp("following-F18nine",foll,[2,2,2,2,2,1],"(columnSum f U) (17+1)=9");
 const four=P.project(eight.node,[2,1]),future=P.project(eight.node,[2,2]);
 pp("Q16zero",four,[2,2,1],"qq 16=0");pp("lowD17zero",four,[2,2,2,2,1],"carry dd (16+1)=0");
 pp("lowU17one",four,[2,2,2,2,2,1],"carry uu (16+1)=1");pp("lowR17one",four,[2,2,2,2,2,2,1],"carry rr (16+1)=1");
 pp("backA17zero",future,[2,1],"backCarry aa (U+1) 17=0");
 const grow=P.project(ten.node,[2,2]);
 pp("lowA17zero-from-original220-caller",grow,[2,2,2,1],"carry aa (16+1)=0");
 const cases=[];let c=future.left;while(c.kind==="or"){cases.push(c.left);c=c.right;}cases.push(c);
 ok("three-correlated-current-alternatives",cases.length===3);
 const wanted=[[0,8,17,11],[1,9,18,12],[10,9,18,12]];
 for(let n=0;n<3;n++){const fields=P.spine(cases[n]);for(let j=0;j<4;j++)ok("current-case-"+n+"-field-"+j,norm(fields[j].raw)===["ff","aa","ee","dd"][j]+"17="+wanted[n][j]);}
 ok("only-F17ten-survives",wanted.filter(r=>r[0]===10).length===1&&wanted[2].slice(1).join(",")==="9,18,12");

 const donor=I.width_donor.source.raw;
 ok("literal-width-donor-block",donor.includes(I.copied_width)&&d.body.includes(I.copied_width));
 ok("same-width-U-Nplus1",old.result.includes("U=N+1 ∧ L=N+4"));
 const boundary=[{N:16,U:17,index:2,mirror:14,left:13,right:2},{N:17,U:18,index:2,mirror:15,left:13,right:10},{N:18,U:19,index:1,mirror:17,left:16,right:10}];
 for(const x of boundary){ok("symmetry-boundary-index-"+x.N,x.U===x.N+1&&x.U-1-x.index===x.mirror);ok("symmetry-boundary-conflict-"+x.N,x.left!==x.right);}
 ok("room18-internally-derived",d.body.includes("have hRoom18 : 18<N := by")&&!d.domain.includes("18<N"));
 ok("generic-room-is-F-width",d.body.includes("ff aa ee dd uu rr qq ss U 17")&&!d.body.includes("ff aa ee dd uu rr qq ss N 17"));
 ok("age-derived-on-SAME-current-canonical",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("(orbit 196 t) d z L Z hd hz"));
 ok("existing-prefix-seven-construction",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"));
 const frame=P.decl(I.frame.source.raw,"theorem high_seventeen_zero_full_frame");
 ok("frame-public7",frame.names.length===7);
 ok("frame-call-exact",d.body.includes("ff U hAdmF (by omega) hPrefix7 hF17 hF8"));
 ok("nineteen-frame-fields",d.body.includes("obtain ⟨_hIter,hFG,hAG,hEG,hDNG,hUNG,hRNG,hQG,\n    hAA,hEA,hDA,hUA,hRA,hQA,_hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hFrame"));
 const guard=P.decl(I.all_guards.source.raw,"theorem actual_high_seventeen_zero_all_guards");
 ok("all-guards-public7",guard.names.length===7);
 ok("all-guards-original-canonical-F",d.body.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8"));
 ok("SAME-S17-not-current-reflected",d.body.includes("(carry ss 17+carry ss ((U+3)+1-1-17))")&&d.body.includes("(carry vv 17+carry vv ((U+3)+1-1-17))"));
 ok("existing-guard17-with-room",d.body.includes("hGuards 17 (by omega)")&&!d.domain.includes("DoubleLowGuard"));
 ok("exact-guard3-closure",d.body.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hThree] using hGuard17"));
 const def="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
 ok("exact-Double-guard-definition",I.double.raw.includes(def));ok("residue3-universally-absent",!def.includes("a % 5 = 3"));
 function args(s){let out=[],token="",depth=0;for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(token){out.push(token);token="";}}else token+=c;}if(token)out.push(token);if(depth)throw Error("arg imbalance");return out;}
 const marker="ThreeGrowingTenNineFollowingGuard."+I.point.endpoint,start=d.body.indexOf(marker)+marker.length,end=d.body.indexOf("\n  exact ⟨hZero",start),actual=args(d.body.slice(start,end));
 const expected=["ff","aa","ee","dd","uu","rr","qq","ss","U","17","hAdmF","hAA","hEA","hDA","hUA","hRA","hQA","⟨by decide,by omega⟩","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","⟨rfl,rfl⟩","⟨rfl,rfl⟩","rfl","rfl","⟨hF17Ten,hA17E17D17.1,hA17E17D17.2.1,hA17E17D17.2.2⟩","⟨hAL17,hDL17,hUL17,hRL17⟩","hAB17","hQ16","hF18","hSNotThree"];
 ok("full38-arity",point.names.length===38&&actual.length===38);
 const bindings=actual.map((value,index)=>({name:point.names[index],actual:value,expected:expected[index]}));
 for(let i=0;i<38;i++)ok("full38-argument-"+point.names[i],P.compact(actual[i])===P.compact(expected[i]));
 ok("full38-public-result",P.compact(point.result)==="backCarryfN(i+1)=0∧backCarryfN(i+2)=0∧(i+2<N→f(i+2)≤9)");
 ok("point-audit-full38",I.point.audit.raw.includes(I.point.module+"."+I.point.endpoint+" "+point.names.join(" ")));
 ok("final-three-results-and-internal-room",d.body.endsWith("exact ⟨hZero.1,hZero.2.1,hZero.2.2 (by omega)⟩"));
 ok("no-new-canonical-witness",!d.body.includes("canonical_exists"));ok("no-fixed-M-phase-in-new-result",!I.extra.includes("columnSum m"));ok("no-fixed-later-K-exit",!I.extra.includes("columnSum k"));
 ok("no-placeholder-native-or-lint-suppression",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom |by_contra|set_option linter|set_option warningAsError false)/m.test(S+T));
 ok("source-axioms",S.includes("#print axioms "+I.endpoint));ok("audit-fully-applied",T.includes("exact "+newfq+" "+d.names.join(" ")));ok("audit-axioms",T.includes("#print axioms "+newfq));

 const findings=[
 "All original24 callers and the entire5bb226 parent retract exactly in source and expanded audit.",
 "The SAME canonical eight-witness tuple and matchedStop remain unchanged, including the separate nine-arm F15notnine result.",
 "Every additional implication remains inside the existing future Pal(t+7) branch with the same eight coefficient guards.",
 "The previous219/220/222 result supplies the correlated F/A/E/D17=10/9/18/12 frame and D/U/R17 low011.",
 "The required A17 low0 comes from the retained original220 caller via the old Ten result; it is not inferred from an incomplete return tuple.",
 "The same219 frame supplies Q16zero and220 supplies reflectedA17zero; the same224 application supplies F18nine.",
 "Internal width room reuses literal SAME-F symmetry exclusions at olderN16,17,18, giving19<U without a new caller.",
 "The existing frame7 returns the actual seven-step clocks, admissibilities and row aliases; every point map is definitionally the same transition.",
 "The SAME all-guards7 supplies S17notthree using the next reflected inlet; no new guard or selected-frame premise is added.",
 "All38 arguments of225 are fully supplied at i17 with generic width U, not the older M width.",
 "Both reflectedF18 and reflectedF19 vanish, and the generic conditional bound F19<=9 is made unconditional by the internally derived room.",
 "Both original M phases and all later K exits remain; no actual occurrence, finite realization or whole-family exclusion is asserted.",
 "Only the new composition is checked here. Prior supplier suites, census, model producers and native Lean are not replayed.",
 "225 and earlier author-only dependencies remain source-only. The later699+22 actualEightTen receipt is a separate authority update."
 ];
 return{schema:"p196-following-zero-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",checks_count:checks.length,findings_count:findings.length,source:O.source.pin,audit:O.audit.pin,checks,findings,application:bindings,width_boundary_certificate:boundary,authority:{parent:I.parent.authority,point:I.point.authority,eight:I.eight.authority,update:A.authority_update},native:0};
}