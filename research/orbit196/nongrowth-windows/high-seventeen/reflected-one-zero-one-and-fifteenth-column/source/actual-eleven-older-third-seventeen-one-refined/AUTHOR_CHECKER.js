function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project,afterArrows};")(),eq=(a,b)=>P.compact(a)===P.compact(b),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const C=[],F=[],add=(id,ok,evidence)=>{C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
const B=I.build_input,O=I.outputs,s=O.source.raw,a=O.audit.raw;
for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("output-"+k+"-"+f,p[f]===v.pin[f],p[f]);add("custody-"+k,I.output_custody[k].genuine_create&&I.output_custody[k].full_readback,I.output_custody[k]);}
for(const [key,v]of[["parent-source",B.parent.source],["parent-audit",B.parent.audit],["root-source",B.root.source],["root-audit",B.root.audit],["root-reproduction",B.root.reproduction]]){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add(key+"-"+f,p[f]===v.pin[f],p[f]);}
add("builder-saved",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("input-saved",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("whole-input-retained",JSON.stringify(JSON.parse(I.build_input_raw))===JSON.stringify(B),"Complete input bodies match the saved build input.");
add("two-exact-builds",I.build_receipt.runs===2&&I.build_receipt.whole_equal&&I.build_receipt.saved_before_execution,I.build_receipt);
const d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example");
add("same-24-domain",d.names.length===24&&d.domain===p.domain,d.domain);
add("same-24-argument-order",JSON.stringify(d.names)===JSON.stringify(p.names),d.names);
add("complete-parent-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Only new theorem name and additive Pal result differ.");
const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
add("whole-audit-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"The entire imported audit is recovered exactly.");
add("whole-proof-input",d.body===B.proof,"Complete saved proof body.");
const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
add("same-Pal-guard",np.kind==="arrow"&&eq(np.left.raw,op.left.raw),np.left.raw);
add("whole-source-parent-result",np.right.kind==="and"&&eq(np.right.left.raw,op.right.raw),pin(np.right.left.raw));
add("whole-audit-parent-result",na.right.kind==="and"&&eq(na.right.left.raw,oa.right.raw),pin(na.right.left.raw));
add("same-literal-new-audit",eq(np.right.right.raw,na.right.right.raw)&&eq(np.right.right.raw,B.extra),B.extra);
const gs=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4"],end=P.afterArrows(np.right.right,gs);
add("two-result-arms",end.kind==="and"&&end.left.kind==="arrow"&&end.right.kind==="arrow",end.raw);
add("five-arm",eq(end.left.raw,"columnSum f U 13=5 → columnSum f U 14=2 ∨ columnSum f U 14=11 ∨ columnSum f U 14=12"),end.left.raw);
add("fourteen-arm",eq(end.right.raw,"columnSum f U 13=14 → columnSum f U 14=2 ∨ columnSum f U 14=3"),end.right.raw);
const rd=P.decl(B.root.source.raw,"theorem "+B.root.endpoint),ra=P.decl(B.root.audit.raw,"example");
add("root-full30",rd.names.length===30,rd.names);
add("root-literal-audit-domain",eq(rd.domain,ra.domain),rd.domain);
add("root-literal-audit-result",eq(rd.result,ra.result),rd.result);
const spec=rd.result.replace(/\b(f|i)\b/g,x=>x==="f"?"columnSum f U":"13").replace(/\(13\s*\+\s*1\)/g,"14");
add("complete-root-result-specialized",eq(spec,end.raw),{specialized:spec,actual:end.raw});

add("same-canonical-helpers",s.includes(B.literal_helpers)&&B.parent.source.raw.includes(B.literal_helpers),"All canonical/width helper bodies unchanged.");
add("same-actual-map-block",s.includes(B.canonical_frame)&&B.parent.source.raw.includes(B.canonical_frame),"Actual M→K→J→C→B→F rows and clocks retained verbatim.");
for(const fragment of["t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])add("retention-"+fragment,s.includes(fragment),fragment);
const one=P.afterArrows(P.project(op.right,B.one_path),gs.slice(0,3));
add("older-one-path",one.kind==="and"&&one.right.kind==="and",{path:B.one_path,result_pin:pin(one.raw)});
const older=one.right.left,ports=P.spine(older);
add("older-one-ten-fields",ports.length===10,ports.map(x=>x.raw));
add("M12-both-phases",eq(ports[1].raw,"(columnSum m N) (9+3)=4 ∨ (columnSum m N) (9+3)=13"),ports[1].raw);
for(const [z,expect]of[[4,"carry (columnSum k K) (9+4)=1"],[5,"carry (columnSum j J) (9+4)=0"],[6,"carry (columnSum c C) (9+4)=1"],[7,"carry (columnSum b B) (9+4)=0"],[8,"backCarry (columnSum j J) (N+1) (9+4)=1"]])add("old-inlet-"+z,eq(ports[z].raw,expect),ports[z].raw);
let rows=ports[9],rs=[];while(rows.kind==="or"){rs.push(rows.left);rows=rows.right;}rs.push(rows);
add("all-four-F12-rows",rs.length===4,rs.map(x=>P.spine(x)[0].raw));
add("chosen-four-row",eq(P.spine(rs[1])[0].raw,"(columnSum f U) (9+3)=4"),rs[1].raw);
for(const [z,expect]of[[4,"backCarry (columnSum k K) (N+1) (9+4)=0"],[5,"backCarry (columnSum c C) (N+1) (9+4)=1"],[6,"backCarry (columnSum b B) (N+1) (9+4)=0"]])add("chosen-reflected-"+z,eq(P.spine(rs[1])[z].raw,expect),P.spine(rs[1])[z].raw);
for(const value of[3,12,13])add("other-F12-row-"+value,s.includes("change columnSum f U 12="+value+" at hBad"),"Excluded only by the retained F12four conclusion-side guard.");
add("typed-current-indices",["hM12","hKL13","hJL13","hCL13","hBL13","hJB13"].every(x=>s.includes(" at "+x)),"All old9+3/9+4 atoms receive explicit typed normalization.");
add("root-caller-actual-map-scope",s.includes("(fun r hr => hMK r (by omega)) hKJ hJC hCB hBF")&&P.compact(rd.domain).includes(P.compact("(hMK : ∀ r, r<N → nextColumns m N r=k r)")),"M map uses only r<N; no boundary-extension premise.");
add("root-caller-full-frame",s.includes("hmA hkA hjA hcA hbA (by decide) (by omega)\n      hMGrow hKNG hJNG hCNG hBNG"),"All five admissibility proofs and five clocks are from the same canonical frame.");
add("room-from-existing16",s.includes("have hN : 16≤N := (hExisting.1.1.2 hF17).1")&&13+2<16,"Existing N≥16 internally gives strict i+2<N at13.");
const oldBound=P.afterArrows(P.afterArrows(P.project(op.right,[1,2]),gs.slice(0,1)).right,[gs[1],gs[2],gs[3],"columnSum f U 13=5 ∨ columnSum f U 13=14"]);
add("old-next-four-values",eq(oldBound.raw,"columnSum f U 14=2 ∨ columnSum f U 14=3 ∨ columnSum f U 14=11 ∨ columnSum f U 14=12"),oldBound.raw);
add("old-next-result-application",s.includes("(hExisting.1.2 hF17).2 hF9 hF11One hF12Four hChoice"),"The previous complete actual F14 bound supplies hNextF.");
add("root-thirty-port-join",s.includes("hM12 ⟨hKL13,hJL13,hCL13,hBL13⟩ hBack hChoice hNext"),"Both M phases and all actual low/reflected inlets are retained.");
add("no-public-choice-premise",d.domain===p.domain&&!B.extra.includes("hChoice"),"The internal F13 disjunction is supplied separately by each implication.");
add("both-specializations",s.includes("fun hFive => (hFor (Or.inl hFive)).1 hFive")&&s.includes("fun hFourteen => (hFor (Or.inr hFourteen)).2 hFourteen"),"No branch is silently dropped.");

const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw);
add("metadata-complete24",meta.endpoints.length===1&&meta.endpoints[0].arity===24&&eq(meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result)&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
add("ledger-domain",ledger.domain===d.domain,ledger.domain);
add("ledger-same-witnesses",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);
add("exact-three-imports",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(B.imports.map(x=>"import "+x)),B.imports);
for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("option-"+option,s.includes(option)&&a.includes(option),option);
add("no-admission-or-unsupported-contra",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Ordinary composition source.");
add("both-axiom-suffixes",s.includes("#print axioms "+B.endpoint)&&a.includes("#print axioms "+newfq),"The full imported audit and axiom query remain.");
const rep=JSON.parse(B.root.reproduction.raw);
add("whole-root31-manifest",Object.keys(rep.files).length===31,{pin:B.root.reproduction.pin,file_count:31});
add("root-peer-binding",B.root.independent.checks===843&&B.root.independent.findings===16&&B.root.independent.reproduction==="7fa9c1e604285004ce56afc9f8ae2fed59c7d894",B.root.independent);
add("no-root-proof-replay",!I.executed_root_builder&&!I.executed_root_checker,"The exact reviewed full30 contract is applied; its scalar proof is not rerun.");
add("no-native",B.native===0&&I.build_receipt.native===0,{native:0,host:0,ref_changes:0});
F.push(
 "Whole406c actual24 result and literal audit are retained by exact inverse.",
 "All24 original caller parameters and hypotheses are unchanged.",
 "SAME j/k/m/w, widths and matchedStop are carried through the original constructor.",
 "Both one-arm M12 phases4/13 remain; no M phase is selected.",
 "The existing F12four record supplies lows1010 and reflected0110 at13.",
 "Existing N≥16 gives strict15<N internally.",
 "All five actual transitions use the unchanged canonical frame; M map remains interior.",
 "The old fefaa bound supplies F14 in2/3/11/12 under the internal F13 disjunction.",
 "Reviewed Root30 removes F14three only in F13five, and removes F14eleven/twelve in F13fourteen.",
 "The public conclusion exposes both useful implications without adding an F13 choice caller.",
 "No new future guard, ray, census, or scalar proof is introduced.",
 "The complete31-file Root reproduction manifest is bound; Root peer843 is reused by supplied locator.",
 "This author DATA check is not independent review or native Lean acceptance.");
return{schema:"p196-one-refined-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:F.length,check_results:C,finding_results:F,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),builder:I.builder.pin,build_input:I.build_input_pin,native:0};
}
