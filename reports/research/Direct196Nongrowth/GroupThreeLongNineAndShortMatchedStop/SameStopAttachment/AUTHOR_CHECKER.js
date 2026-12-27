"use strict";
function review(input) {
  const B=input.build_input;
  const P=new Function(B.parser_code+";return {decl,prop,spine,afterArrows,topAt,compact,closeAt,trimComments};")();
  const H=new Function(B.hash_helper_code+";return {utf8,sha256,gitBlob};")();
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const rows=[];
  const check=(id,condition,evidence)=>{rows.push({id,pass:!!condition,evidence});if(!condition)throw Error(id);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const C=P.compact;
  for(const [key,x] of Object.entries(B.dependencies))
    check("dependency-pin-"+key,same(pin(x.raw),x.pin),x.pin);
  for(const [key,x] of Object.entries(input.files))
    check("output-pin-"+key,same(pin(x.raw),x.pin),x.pin);
  const parent=B.dependencies.parentSource.raw,oldAudit=B.dependencies.parentAudit.raw;
  const source=input.files.source.raw,audit=input.files.audit.raw;
  const old=P.decl(parent,"theorem "+B.parent_endpoint),fresh=P.decl(source,"theorem "+B.endpoint);
  const meta=JSON.parse(input.files.endpoints.raw),delta=JSON.parse(input.files.delta.raw);
  const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
  check("full24-original-argument-order",same(old.names,args)&&same(fresh.names,args),args);
  check("literal-domain-inverse",old.domain===fresh.domain,pin(old.domain));
  for(let i=0;i<old.groups.length;i++)
    check("domain-group-"+i,same(old.groups[i],fresh.groups[i]),old.groups[i]);
  function auditType(raw){
    const start=raw.indexOf("example : "),end=raw.lastIndexOf(" := @");
    if(start<0||end<0)throw Error("audit delimiters");
    return {raw:raw.slice(start+"example : ".length,end).trim(),start,end};
  }
  const oa=auditType(oldAudit),na=auditType(audit);
  const oc=P.topAt(oa.raw,","),nc=P.topAt(na.raw,",");
  check("audit-full24-original-domain",C(oa.raw.slice(1,oc))===C(old.domain),pin(oa.raw.slice(1,oc)));
  check("audit-full24-current-domain",oa.raw.slice(0,oc)===na.raw.slice(0,nc),pin(na.raw.slice(0,nc)));
  function inverse(label,oldText,newText,edit){
    check(label+"-old-span",oldText.slice(edit.start,edit.end)===edit.before,{start:edit.start,end:edit.end});
    check(label+"-new-span",newText.slice(edit.start,edit.start+edit.after.length)===edit.after,pin(edit.after));
    check(label+"-prefix-preserved",oldText.slice(0,edit.start)===newText.slice(0,edit.start),pin(oldText.slice(0,edit.start)));
    check(label+"-suffix-preserved",oldText.slice(edit.end)===newText.slice(edit.start+edit.after.length),oldText.slice(edit.end));
    check(label+"-whole-inverse",
      newText.slice(0,edit.start)+edit.before+newText.slice(edit.start+edit.after.length)===oldText,pin(oldText));
    check(label+"-original-pin",same(pin(oldText),edit.original_pin),edit.original_pin);
    check(label+"-successor-pin",same(pin(newText),edit.successor_pin),edit.successor_pin);
    check(label+"-only-appended-conjunction",
      edit.after==="("+edit.before+" ∧\n          (Palindrome (orbit 196 (t+7)) → matchedStop < 13))",
      "Old selected-frame implication is one retained conjunct.");
  }
  inverse("source-type",old.result,fresh.result,delta.source_type_edit);
  inverse("expanded-audit-type",oa.raw,na.raw,delta.audit_type_edit);
  const oldTree=P.prop(old.result),newTree=P.prop(fresh.result);
  check("whole-rich-parent-left",oldTree.kind==="and"&&newTree.kind==="and"&&oldTree.left.raw===newTree.left.raw,pin(oldTree.left.raw));
  const guards=["r=6","columnSum d L 5=14","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"];
  const os=P.afterArrows(oldTree.right,guards),ns=P.afterArrows(newTree.right,guards);
  check("three-outer-guards-retained",os.kind==="exists"&&ns.kind==="exists",guards);
  check("same-eight-row-width-witnesses",os.binders===ns.binders&&ns.binders==="(j k m w : Nat → Nat) (J K N Q : Nat)",ns.binders);
  const of=P.spine(os.body),nf=P.spine(ns.body);
  check("tuple-field-count",of.length===12&&nf.length===12,{original:of.length,current:nf.length});
  for(let i=0;i<11;i++)check("same-tuple-field-"+i,of[i].raw===nf[i].raw,of[i].raw);
  const inner=["columnSum m N 1=11","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"];
  const ost=P.afterArrows(of[11],inner),nst=P.afterArrows(nf[11],inner);
  check("three-inner-guards-retained",ost.kind==="exists"&&nst.kind==="exists",inner);
  check("same-existential-cut",ost.binders==="matchedStop"&&nst.binders===ost.binders,nst.binders);
  const op=P.spine(ost.body),np=P.spine(nst.body);
  check("one-added-stop-field",op.length===7&&np.length===8,{old:op.length,current:np.length});
  for(let i=0;i<7;i++)check("whole-retained-stop-field-"+i,op[i].raw===np[i].raw,{length:op[i].raw.length,pin:pin(op[i].raw),head:op[i].raw.slice(0,220)});
  check("new-palindrome-implication",C(np[7].raw)==="Palindrome(orbit196(t+7))→matchedStop<13",np[7].raw);
  check("admissibility-outside-selected-condition",C(np[2].raw)==="AdmissibleU(columnSumfU)",np[2].raw);
  check("literal-six-prefix-outside-selected-condition",C(np[3].raw)==="[columnSumfU0,columnSumfU1,columnSumfU2,columnSumfU3,columnSumfU4,columnSumfU5]=[18,16,13,5,17,6]",np[3].raw);
  check("whole-nine-interval-outside-selected-condition",C(np[4].raw)==="∀i,6≤i→i<matchedStop→columnSumfUi=9",np[4].raw);
  check("strict-room-outside-selected-condition",C(np[5].raw)==="2*matchedStop<U",np[5].raw);
  check("selected-field-entirely-retained",np[6].kind==="arrow"&&np[6].raw.startsWith("13≤matchedStop"),pin(np[6].raw));
  check("no-added-public-domain-premise",!fresh.domain.includes("Palindrome")&&!fresh.domain.includes("FullProfiledRun")&&!fresh.domain.includes("matchedStop"),pin(fresh.domain));
  const body=fresh.body;
  check("single-complete-parent-application",
    body.split("ActualElevenOlderThirdSelectedExitPorts.actual196_older_third_selected_exit_ports").length===2&&
    C(body).includes("tc b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".replace(/\s/g,"")),
    args);
  check("whole-old-first-conjunct-projection",body.includes("refine ⟨hParent.1, ?_⟩"),"hParent.1");
  check("same-outer-record-projection",body.includes("hParent.2 hr6 hD5 hThird"),guards);
  check("same-row-witness-constructor",body.includes("refine ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw,\n    hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, ?_⟩"),"No canonical replacement for F or cut.");
  check("same-inner-record-projection",body.includes("hExtra hM11 hGroup hF6"),inner);
  check("same-cut-and-all-old-fields-constructor",body.includes("refine ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix,\n    hNine, hRoomF, hSelected, ?_⟩"),"Same matchedStop and all seven old fields.");
  check("palindrome-introduced-only-at-conclusion",body.includes("intro hPal")&&!body.includes("intro hRun")&&!body.includes("intro hLate")&&!body.includes("intro hCut"),"No selected or late guard used by new proof.");
  for(let i=0;i<6;i++){
    const term=i===0?"hPrefixSix":"h"+(i-1)+".2";
    check("six-prefix-projection-"+i,body.includes("have h"+i+" := List.cons.inj "+term),term);
  }
  const core=P.decl(B.dependencies.coreSource.raw,"theorem "+B.core_endpoint);
  const expectedCore=["t","W","cut","f","ht","hf","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"];
  check("supplier-full15",same(core.names,expectedCore),core.names);
  const callArgs=["t","U","matchedStop","f","ht","hf","hRoomF","h0.1","h1.1","h2.1","h3.1","h4.1","h5.1","hNine","hPal"];
  check("supplier-exact15-application",
    C(body).endsWith("exactGroupThreeLongNineExclusion."+B.core_endpoint+callArgs.join("")),
    callArgs);
  check("supplier-result-is-same-bound",C(core.result)==="cut<13",core.result);
  const domainMap=Object.fromEntries(core.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
  check("supplier-time-guard",C(domainMap.ht)==="3≤t",domainMap.ht);
  check("supplier-canonical-same-F",C(domainMap.hf)==="Canonical(orbit196(t-3))fW",domainMap.hf);
  check("supplier-room-is-parent-room",C(domainMap.hRoom)==="2*cut<W",domainMap.hRoom);
  for(const [i,v] of [18,16,13,5,17,6].entries())
    check("supplier-exact-coefficient-"+i,C(domainMap["h"+i])==="columnSumfW"+i+"="+v,domainMap["h"+i]);
  check("supplier-nine-interval",C(domainMap.hNine)==="∀i,6≤i→i<cut→columnSumfWi=9",domainMap.hNine);
  check("supplier-only-future-palindrome",C(domainMap.hPal)==="Palindrome(orbit196(t+7))",domainMap.hPal);
  const foundation=B.dependencies.foundationSource.raw,prefix=B.dependencies.prefixSource.raw;
  check("accepted-width-api-complete",
    foundation.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by"),
    B.dependencies.foundationSource.pin);
  check("accepted-canonical-width-api",
    prefix.includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)\n    (hd : Canonical n d L) (he : Canonical n e W) :\n    L = W ∧"),
    B.dependencies.prefixSource.pin);
  check("width-api-called-on-same-current-time",body.includes("DecimalWidthGrowth.numeric196_width_bounds t"),"t");
  check("canonical-width-join-same-current-D",
    body.includes("(orbit 196 t) d z L Z hd hz).1"),"Current d/L and width witness z/Z represent the same orbit 196 t.");
  check("internal-time-arithmetic",body.includes("have ht : 3 ≤ t := by omega")&&
    C(fresh.domain).includes("(hL:6≤L)"),"2L<=t+7 and L>=6 imply t>=5, hence t>=3.");
  check("no-new-canonical-existence-for-supplied-F",!body.includes("canonical_exists")&&!body.includes("subst f"),"Caller hf is passed literally.");
  const imports=source.split("\n").filter(l=>l.startsWith("import "));
  check("exact-two-source-imports",same(imports,["import "+B.parent_module,"import "+B.core_module]),imports);
  const oldOpen=parent.slice(parent.indexOf("open DecimalDigits"),parent.indexOf("\nnamespace "));
  check("all-inherited-lexical-scopes-and-options",source.includes(oldOpen),pin(oldOpen));
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
    check("unchanged-option-"+opt,source.includes("set_option "+opt)&&audit.includes("set_option "+opt),opt);
  const expectedAuditPrefix=oldAudit.slice(0,oa.start).replace("import "+B.parent_module,"import "+B.module);
  check("whole-expanded-audit-lexical-scope",audit.slice(0,na.start)===expectedAuditPrefix,pin(expectedAuditPrefix));
  check("audit-direct-whole24-term",
    audit.slice(na.end)===" := @"+B.module+"."+B.endpoint+"\n\n#print axioms "+B.module+"."+B.endpoint+"\n",
    "One full expanded example and exact target axiom query.");
  check("single-public-source-endpoint",(source.match(/^theorem /gm)||[]).length===1,B.endpoint);
  check("single-full-imported-example",(audit.match(/^example /gm)||[]).length===1,24);
  check("no-private-proof-dependency",!(source.match(/^private (?:theorem|def)/gm)||[]).length,"All suppliers are public.");
  for(const [key,raw] of [["source",source],["audit",audit]]){
    const clean=P.trimComments(raw);
    check(key+"-no-hole-custom-axiom-or-unsafe",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(clean),"Static token check; native axioms pending.");
    check(key+"-no-native-evaluator-or-resource-bypass",!/\b(?:native_decide|run_tac|implemented_by)\b/.test(clean)&&!clean.includes("set_option warningAsError false"),"Ordinary proof composition only.");
    check(key+"-balanced-full-type",P.topAt(key==="source"?fresh.result:na.raw,"\u0000")===-1,pin(key==="source"?fresh.result:na.raw));
  }
  check("metadata-source-pin",same(meta.source,input.files.source.pin),meta.source);
  check("metadata-audit-pin",same(meta.audit,input.files.audit.pin),meta.audit);
  check("metadata-full24",meta.full_endpoints===1&&same(meta.arguments,[24])&&same(meta.endpoints[0].argument_names,args),meta.arguments);
  check("metadata-complete-source-type",meta.endpoints[0].complete_type==="∀ "+fresh.domain+", "+fresh.result,pin(meta.endpoints[0].complete_type));
  check("metadata-complete-expanded-audit",meta.endpoints[0].complete_imported_audit_type===na.raw,pin(na.raw));
  check("metadata-native-zero",meta.native_stages===0&&meta.status==="SOURCE_ONLY_UNCOMPILED",meta.status);
  check("delta-no-new-premises",same(delta.premise_additions,[]),delta.premise_additions);
  check("delta-same-witnesses",same(delta.same_witnesses,["j","k","m","w","J","K","N","Q","matchedStop"]),delta.same_witnesses);
  check("data-builds-exact",input.two_builds_exact===true,"Two source/audit/metadata/delta/note builds were byte-identical.");
  const findings=[
    "The original 24-argument domain is literal and unchanged.",
    "The entire rich parent is retained as the first conjunction.",
    "The same eight row/width witnesses remain under the same three outer guards.",
    "The same matchedStop remains under the same M1/group3/F5 guards.",
    "All seven old stop fields, including the entire selected-frame conditional, are preserved.",
    "The new palindrome implication is outside that selected-frame conditional.",
    "F admissibility, exact six coefficients, the all-previous-nine interval and strict room come from the existing parent.",
    "The new proof applies the public full15 endpoint to exactly the caller F and retained matchedStop.",
    "The internal time guard follows from accepted current-width bounds and canonical width agreement.",
    "No late-time, FullProfiledRun, center, carry, room or prefix premise was added to the caller domain.",
    "The source and expanded imported audit each have an exact one-span inverse to their parent type.",
    "All lexical opens and resource options are inherited unchanged; no private helper is copied.",
    "This author DATA review neither reruns scalar classifications nor certifies Lean compilation.",
    "Both new research suppliers remain source-only until their separate native verification and admission."
  ];
  return {
    schema:"p196-actual-short-matched-stop-author-review-v1",
    status:"PASS_SOURCE_DATA_AUTHOR_ONLY_NATIVE_PENDING",
    role:"author review; not independent peer review",
    module:B.module,endpoint:B.endpoint,checks:rows.length,findings:findings.length,
    source:input.files.source.pin,audit:input.files.audit.pin,
    original_parent:B.dependencies.parentSource.pin,supplier:B.dependencies.coreSource.pin,
    rows,findings_detail:findings,
    native_stages:0,provider_original_acquisitions:0,ref_mutations:0,
    limitations:"No Lean process or official replay was executed. The complete imported audit is a pending deliverable."
  };
}
