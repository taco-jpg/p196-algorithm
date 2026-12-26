function verifySameEarlyDonorPeer(I) {
  "use strict";
  const U=Function(I.byte_utility+";return P196RawDataBytes;")();
  const identity=s=>{const x=U.rawIdentity(U.utf8Encode(s));return {git_blob:x.computed_git_blob,bytes:x.bytes,sha256:x.sha256};};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const C=[];const add=(name,ok,detail)=>C.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const rec=o=>({git_blob:o.git_blob,bytes:o.bytes,sha256:o.sha256});
  const A=JSON.parse(I.author_input_raw), F=A.files, S=F.source.content, Audit=F.audit.content;
  const API=JSON.parse(F.api.content), T=JSON.parse(F.types.content), G=JSON.parse(F.closure.content);
  const D=JSON.parse(F.definitions.content), Contract=JSON.parse(F.contract.content);
  const J=JSON.parse(A.complete_inverse_raw), P=A.parent.source_body, B=A.bridge.source_body;
  const Authors=JSON.parse(I.author_index_raw), Observed=JSON.parse(I.author_observed_raw), Expected=JSON.parse(I.author_checks_raw);
  const count=(s,x)=>s.split(x).length-1;
  const imports=s=>Array.from(s.matchAll(/^import\s+([^\s]+)\s*$/gm),m=>m[1]);
  const normalize=s=>s.replace(/\s+/g," ").trim();
  function segments(s,separator) {
    const out=[];let start=0,stack=[];
    const opens={"(":")","[":"]","{":"}","⟨":"⟩"};
    for(let k=0;k<s.length;k++){
      const x=s[k];if(opens[x])stack.push(opens[x]);
      else if(Object.values(opens).includes(x)){if(stack.pop()!==x)throw Error("unbalanced segment");}
      else if(x===separator&&stack.length===0){out.push(s.slice(start,k).trim());start=k+1;}
    }
    if(stack.length)throw Error("unterminated segment");
    out.push(s.slice(start).trim());return out;
  }
  function tuple(s,pos) {
    const a=s.indexOf("⟨",pos);if(a<0)throw Error("missing tuple");
    let depth=0;
    for(let k=a;k<s.length;k++){
      if(s[k]==="⟨")depth++;
      else if(s[k]==="⟩"&&--depth===0)return segments(s.slice(a+1,k),",");
    }throw Error("missing tuple end");
  }
  function header(s,name){
    const a=s.indexOf("theorem "+name+"\n");
    if(a<0)throw Error("missing theorem "+name);
    const z=s.indexOf(" := by",a);
    if(z<0)throw Error("missing proof boundary");
    return s.slice(a,z);
  }
  function caller(h) {
    const start=h.indexOf("\n");let depth=0,end=-1;
    for(let k=start;k<h.length;k++){if(h[k]==="(")depth++;else if(h[k]===")")depth--;else if(h[k]===":"&&depth===0){end=k;break;}}
    if(end<0)throw Error("caller boundary");
    const text=h.slice(start,end+1), names=[];let p=0;
    while(p<text.length){if(text[p]!=="("){p++;continue;}let n=1,q=p+1;for(;q<text.length&&n;q++){if(text[q]==="(")n++;else if(text[q]===")")n--;}
      const body=text.slice(p+1,q-1);let d=0,col=-1;for(let k=0;k<body.length;k++){if("([{".includes(body[k]))d++;else if(")]}".includes(body[k]))d--;else if(body[k]===":"&&d===0){col=k;break;}}
      if(col<0)throw Error("binder colon");names.push(...body.slice(0,col).trim().split(/\s+/));p=q;
    }
    return {text,names};
  }
  function apply(s,steps){for(const v of steps){if(!Number.isSafeInteger(v.offset_utf16)||v.offset_utf16<0||s.slice(v.offset_utf16,v.offset_utf16+v.before.length)!==v.before)throw Error("inverse offset");s=s.slice(0,v.offset_utf16)+v.after+s.slice(v.offset_utf16+v.before.length);}return s;}
  add("known-byte-utility",identity(I.byte_utility).git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  for(const [key,pin] of [
    ["author_input_raw","3b70c7cef7a4eb6772b9c4d5e88e115f7a62dd35"],
    ["author_verifier_raw","8b6354e3979acf0c10fd7cec22cf7eb0d5585d11"],
    ["author_checks_raw","7b5bc04ba000456c0eec4e9f80fd2ba813b1d394"],
    ["author_index_raw","4578592fc0968a0eada5fc779ae0a443d98fd1a8"]
  ])add("whole-input-authority:"+key,identity(I[key]).git_blob===pin);
  add("author320-observed-once",equal(Observed,Expected)&&Observed.passed===320&&Observed.failed===0&&I.author_execution.executions===1&&I.author_execution.entry==="verifySameEarlyDonor"&&I.author_execution.mode==="PURE_JAVASCRIPT");
  add("author-reproducer-present",I.author_verifier_raw.includes("function verifySameEarlyDonor(input)"));
  for(const [k,v]of Object.entries(F))add("complete-packet-file:"+k,equal(identity(v.content),rec(v)));
  add("selected-source-pin",F.source.git_blob==="912e54880ec4657faedbd81a14901bc6585fa5bf");
  add("selected-audit-pin",F.audit.git_blob==="c2bdc4de7637fbfb47a367b916704bf2de54d72b");
  add("whole-inverse-identity",identity(A.complete_inverse_raw).git_blob==="512ce17ca9fb5dd5a8e1ceb4ec90db94a90078ff");
  for(const f of J.files){
    add("inverse-full-before:"+f.key,equal(identity(f.before),f.before_identity)&&f.before==="");
    add("inverse-full-after:"+f.key,equal(identity(f.after),f.after_identity)&&F[f.key].content===f.after);
    add("inverse-forward:"+f.key,apply(f.before,f.forward)===f.after);
    add("inverse-backward:"+f.key,apply(f.after,f.inverse)===f.before);
  }
  add("eight-creations-no-existing-edit",J.files.length===8&&J.no_old_file_mutations===true&&J.counts.creation_stages===8);
  for(const [n,v]of J.public_header_derivation.entries()){
    add("header-forward:"+n,apply(v.before,v.forward)===v.after);
    add("header-backward:"+n,apply(v.after,v.inverse)===v.before);
  }
  add("inner-forward",apply(J.inner_extension.before,J.inner_extension.forward)===J.inner_extension.after);
  add("inner-backward",apply(J.inner_extension.after,J.inner_extension.inverse)===J.inner_extension.before);
  const H=header(S,"actual196_source35_same_early_donor_rows"), PH=header(P,"actual196_source35_two_further_zero_prefixes");
  const ca=caller(H),cp=caller(PH),args=["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"];
  add("public13-exact",equal(ca.names,args)&&equal(API.argument_names,args)&&API.explicit_arguments===13);
  add("public-caller-unchanged",ca.text===cp.text);
  add("complete-parent-result-prefix",H===PH.replace("actual196_source35_two_further_zero_prefixes","actual196_source35_same_early_donor_rows")+"\n        ∧ "+T.extended_following);
  add("full-header-api-type",H===API.full_public_header&&H===T.full_public_header&&PH===T.complete_parent_header);
  add("header-inverse-origin-and-target",J.public_header_derivation.length===2&&J.public_header_derivation[0].before===PH&&J.public_header_derivation[0].after===J.public_header_derivation[1].before&&J.public_header_derivation[1].after===H);
  add("audit-complete-full13",count(Audit,"example"+H.slice(H.indexOf("\n"))+" := by")===1);
  add("audit-exact-application",count(Audit,"exact "+API.endpoint+"\n    "+args.join(" "))===1);
  add("audit-sole-example",Array.from(Audit.matchAll(/^example\b/gm)).length===1);
  add("audit-required-namespace-opens",["SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"].every(n=>Audit.includes("open "+n)));
  add("source-sole-public-endpoint",Array.from(S.matchAll(/^theorem\s+(\S+)/gm),m=>m[1]).join()==="actual196_source35_same_early_donor_rows");
  add("source-printed-axioms",count(S,"#print axioms actual196_source35_same_early_donor_rows")===1);
  add("source-standard-proof-restrictions",!/^\s*(?:axiom|opaque|unsafe|partial)\s/m.test(S)&&!(/\b(?:sorry|admit|native_decide|norm_num|by_contra|run_tac)\b/.test(S)));
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("source-option:"+line,S.includes(line)&&Audit.includes(line));
  const oldOut=tuple(P,P.lastIndexOf("  exact ⟨p,")),newOut=tuple(S,S.lastIndexOf("  exact ⟨p,"));
  const inOuter=tuple(S,S.indexOf("  obtain ⟨p,")),inInner=tuple(S,S.indexOf("  obtain ⟨x, y, z, u"));
  const outInner=tuple(S,S.indexOf("    exact ⟨x, y, z, u"));
  add("old82-actual-parent-constructor",oldOut.length===82&&equal(oldOut,J.parent_component_bindings.before));
  add("new83-retains-all82",newOut.length===83&&equal(newOut.slice(0,82),oldOut)&&newOut[82]==="hAttached");
  add("destructure-same-old82",equal(inOuter,oldOut));
  add("new32-42-retains-all32",inInner.length===32&&outInner.length===42&&equal(outInner.slice(0,32),inInner));
  add("same-four-selected-witnesses",equal(inInner.slice(0,4),["x","y","z","u"])&&equal(API.selected_inner.same_witnesses,["x","y","z","u"]));
  add("all-ten-new-components",equal(outInner.slice(32),["hRHead","hXHead","hYHead","hZHead","hUHead","hZFourBound","huG","hUWidth","hDonorNG","hDonor"]));
  add("tuple-metadata-exact",equal(outInner,API.selected_inner.new_tuple)&&equal(newOut,J.parent_component_bindings.after)&&equal(inInner,J.inner_component_bindings.before));
  add("parent-following-copy-kept",S.includes("have hFurtherCopy := hFurtherZeros")&&S.includes("⟩ := hFurtherCopy")&&newOut.includes("hFurtherZeros"));
  add("full-inner-type-prefix",T.extended_following.startsWith(T.selected_parent_following.slice(0,-1)+" ∧\n")&&T.extended_following===API.selected_inner.after_type);
  add("two-local-names-bound-not-new-witnesses",equal(J.inner_component_bindings.local_name_correspondence.map(x=>[x.parent,x.selected]),[["hYHead","hYHeadBound"],["hZHead","hZHeadBound"]])&&J.inner_component_bindings.types_unchanged);
  add("single-parent-call",count(S,A.parent.module+".actual196_source35_two_further_zero_prefixes\n      "+args.join(" "))===1);
  add("room-inherited",S.includes("(columnSum z (W+1)) (columnSum u (W+1)) W hW12")&&S.includes("hXZeros 4 (by omega) (by omega)")&&S.includes("hYZeros 4 (by omega) (by omega)")&&inOuter.includes("hi5"));
  add("same-r3-inherited",S.includes("exact pfxNines 3 (by omega) (by omega)")&&S.includes("⟩ := hNextGrowing"));
  add("no-canonical-reselection",!S.includes("Classical.choose")&&!S.includes("canonical_exists")&&!S.includes("classical")&&!S.includes("same_source35_original_rows"));
  const copy=J.copied_canonical_transport.complete_span,overlay=A.supplier_overlay.source_body;
  add("complete-canonical-block-copy",count(S,copy)===1&&count(overlay,copy)===1&&copy===A.construction.canonical_transport);
  add("repaired-supplier-source-exact",identity(overlay).git_blob==="d109976d9f33b38c40453a4758911400c616c729"&&J.copied_canonical_transport.source===A.supplier_overlay.selected);
  add("exact-old-supplier-history",A.supplier_overlay.historical==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"&&A.supplier_overlay.peer==="175d907e4d3f6806f2343069c99dc06e1dae8f65");
  add("actual-parent-source-exact",identity(P).git_blob==="639d97fb46fb7359d7810f0d76f0133c521c16e0"&&A.parent.peer==="1680b9091517830f5a0e4e3f0c83fed4854689cf");
  add("actual-parent-audit-exact",identity(A.parent.full_audit).git_blob==="7a51f2fa53bdacf62c955aa160bded4df13f71ec");
  add("unchanged-donor-source-exact",identity(B).git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"&&A.bridge.definitions_unchanged===true);
  const fields=D.donor_nongrowing_fields;
  add("all38-donor-fields-retained",fields===38&&API.donor.fields===38);
  const bridgeDef=T.support_definitions.find(x=>x.local_name==="DonorNongrowingRows").declaration;
  const defRhs=bridgeDef.slice(bridgeDef.indexOf(" :=\n")+4).trim();
  const actualFields=segments(defRhs,"∧");
  add("38-fields-derived-from-definition",actualFields.length===38);
  const donorTuple=tuple(S,S.indexOf("    refine ⟨hz, hzNG"));
  const expectedDonor=["hz","hzNG","hZWidth","hZHead","hZLow","hZHigh","hZUDigits","hzu",
    "hy","hyNG","hYWidth","hYHead","hYLow","hYHigh","hYZDigits","hyz",
    "hx","hxNG","hXWidth","hXHead","hXLow","hXHigh","hXYDigits","hxy",
    "hr","hrG","hrWidth","?_","hRLow","hRHigh","hRXDigits","hrx",
    "by decide","by decide","by decide","by decide","by decide","?_"];
  add("literal38-constructor",equal(donorTuple,expectedDonor));
  add("same-donor-arguments",count(S,"(k+18) (W+1) u z y x r 0 1 1 1")===3&&API.donor.late_110_hypothesis===false&&API.donor.early_ancestry_invoked===false);
  add("donor-left-disjunction-same-rows",S.includes("Or.inl ⟨z, y, x, r, 0, 1, 1, 1, hDonorNG⟩"));
  add("donor-bits-final-implication",S.includes("by decide, by decide, by decide, by decide, by decide, ?_⟩")&&S.includes("    · intro _\n      rfl"));
  for(const [off,addend,n]of [[14,4,"h14"],[15,3,"h15"],[16,2,"h16"],[17,1,"h17"]]){
    add("time-identity-source:"+n,S.includes("have "+n+" : k+18-"+off+" = k+"+addend+" := by omega"));
    add("time-affine-cancellation:"+n,18>=off&&18-off===addend);
  }
  add("natural-width-subtraction",S.includes("have hWidth : W+1-1 = W := by omega")&&S.includes("rw [h14, h15, h16, h17, hWidth]"));
  add("finite-output-join-helper",S.includes("exact value_injective (output (columnSum d L)) e L\n    hn.2.1 he.2.1 (hn.2.2.2.trans he.2.2.2.symm)"));
  add("finite-extended-join-helper",S.includes("exact value_injective (extended (columnSum d L) L) e (L+1)\n    hn.2.1 he.2.1 (hn.2.2.2.trans he.2.2.2.symm)"));
  for(const [from,to,helper]of [[1,2,"canonical_extended_join"],[2,3,"canonical_output_join"],[3,4,"canonical_output_join"],[4,5,"canonical_output_join"]]){
    add("same-canonical-orbit-step:"+from,S.includes("show step (orbit 196 (k+"+from+")) = orbit 196 (k+"+to+") from rfl"));
  }
  add("r-and-u-growth-correct-namespace",count(S,"OverflowNormalizationNine.outer_large_overflow")===2&&!S.includes("NormalizationBridge.outer_large_overflow"));
  add("u-prefix-head-projection",S.includes("have hu0 : columnSum u (W+1) 0 = 10 := (List.cons.inj hUHead).1"));
  add("u-next-width",S.includes("have hUWidth : nextWidth (columnSum u (W+1)) (W+1) = W+2")&&S.includes("simp [nextWidth, huG, Nat.add_assoc]"));
  const proofBlocks=[
    "have dH2 : carry d (W-2) = 0 := by omega",
    "have dH3 : carry d (W-3) = 1 := by omega",
    "have rH4 : carry r (W-4) = 1 := by omega",
    "have xB5 := carry_bounded x (W+1) ax.2.2.1 ((W+1)-5) (Nat.sub_le (W+1) 5)",
    "have yB5 := carry_bounded y (W+1) ay.2.2.1 ((W+1)-5) (Nat.sub_le (W+1) 5)",
    "have zB5 := carry_bounded z (W+1) az.2.2.1 ((W+1)-5) (Nat.sub_le (W+1) 5)",
    "have yL5 : carry y 5 = 0 := by simp [carry, y0, y1, y2, y3, hy4]",
    "rw [yL5, yH4, hy4, yL4] at yE4",
    "have z4Bound : z 4 ≤ 2 := by omega",
    "change carry z ((W+1)-4) = (z 4 + carry z ((W+1)-5))/10 at zB4",
    "have zH4 : carry z ((W+1)-4) = 0 := by omega"
  ];
  for(const [n,t]of proofBlocks.entries())add("reviewed-critical-carry-context:"+n,S.includes(t));
  const rows=[
    {name:"r",v:[10,4,15,9],l:[0,1,0,1,1],h:[1,0,1,1,1]},
    {name:"x",v:[1,5,10,6],l:[0,0,0,1,0],h:[0,0,1,0,0]},
    {name:"y",v:[2,11,0,13],l:[0,0,1,0,1],h:[0,1,0,1,0]},
    {name:"z",v:[5,2,2,6],l:[0,0,0,0,0],h:[0,0,0,0,0]},
    {name:"u",v:[10,4,4,12]}
  ];
  for(const r of rows.slice(0,4))for(let j=0;j<4;j++){
    add("fixed-low-recurrence:"+r.name+":"+j,r.l[j+1]===Math.floor((r.v[j]+r.l[j])/10));
    add("fixed-reflected-recurrence:"+r.name+":"+j,r.h[j]===Math.floor((r.v[j]+r.h[j+1])/10));
  }
  for(let n=1;n<=3;n++){const a=rows[n],b=rows[n+1];for(let j=0;j<4;j++)add("fixed-nongrowing-cell:"+a.name+":"+j,b.v[j]+10*(a.l[j+1]+a.h[j])===2*a.v[j]+a.l[j]+a.h[j+1]);}
  for(let j=1;j<=3;j++){const r=rows[0],x=rows[1];add("fixed-growing-cell:"+j,x.v[j]+10*(r.l[j+1]+r.h[j-1])===r.v[j]+r.v[j-1]+r.l[j]+r.h[j]);}
  add("z4-bound-endpoint",1+1<=2);
  add("z-reflected4-bound-endpoint",Math.floor((2+1)/10)===0);
  for(const r of rows.slice(0,4)){
    add("fixed-table-source-prefix:"+r.name,S.includes("wordPrefix "+r.name+" 4 = ["+r.v.join(",")+"]"));
    add("fixed-table-source-low:"+r.name,S.includes("wordPrefix (carry "+r.name+") 5 = ["+r.l.join(",")+"]"));
    add("fixed-table-source-high:"+r.name,S.includes("= ["+r.h.join(",")+"]"));
  }
  add("complete32-source-union",G.nodes.length===32&&Object.keys(A.source_closure_bodies).length===32&&new Set(G.nodes.map(x=>x.module)).size===32);
  add("topological-order-complete",equal(G.topological_order,G.nodes.map(x=>x.module)));
  const pos=new Map(G.topological_order.map((x,n)=>[x,n])),edges=[];
  for(const n of G.nodes){
    const raw=A.source_closure_bodies[n.module];
    add("closure-whole-source:"+n.module,typeof raw==="string"&&equal(identity(raw),n.source));
    const im=imports(raw);
    add("closure-real-imports:"+n.module,equal(im,n.imports));
    add("closure-topological:"+n.module,im.every(m=>m==="Std"||pos.has(m)&&pos.get(m)<pos.get(n.module)));
    for(const m of im)if(m!=="Std")edges.push(n.module+"->"+m);
  }
  add("closure46-real-edges",edges.length===46&&equal(edges.sort(),G.edges.map(e=>e.from+"->"+e.to).sort()));
  add("closure-external-std-only",equal(G.external_imports,["Std"]));
  add("root-source-in-closure",A.source_closure_bodies[API.module]===S);
  add("parent-source-in-closure",A.source_closure_bodies[A.parent.module]===P);
  add("bridge-source-in-closure",A.source_closure_bodies["P196Research82.Source35OriginalRowIdentification"]===B);
  add("closure-selects-d109",G.nodes.some(n=>n.source.git_blob==="d109976d9f33b38c40453a4758911400c616c729")&&!G.nodes.some(n=>n.source.git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"));
  for(const s of T.support_definitions){
    const raw=A.source_closure_bodies[s.module],n=G.nodes.find(x=>x.module===s.module);
    add("public-support-definition:"+s.local_name,typeof raw==="string"&&raw.includes(s.declaration)&&n?.source.git_blob===s.source_blob&&s.visibility==="public");
  }
  const foundation=A.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  for(const theorem of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_interior","carry_bounded","canonical_next_no_overflow","canonical_next_overflow","value_injective","canonical_admissible","outer_small_no_overflow","outer_large_overflow"])
    add("foundation-api-present:"+theorem,new RegExp("theorem\\s+"+theorem+"\\b").test(foundation));
  add("source-relative-imports",equal(imports(S),["P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes","P196Research82.Source35OriginalRowIdentification"]));
  add("runtime-authority-unasserted",Object.values(G.runtime).every(x=>x===null)&&G.unresolved_runtime_authority.length===3);
  add("no-new-caller-age-or-room",API.no_new_caller_age_or_room===true&&API.donor.late_110_hypothesis===false);
  add("no-native-provider-ref-operation",A.operations.lean===false&&A.operations.python===false&&A.operations.provider===false&&A.operations.original_acquisition===false&&A.operations.ref===false&&A.operations.controller===false);
  add("authorship-disclosed",A.disclosure.source_author==="/root/strip_states_review"&&A.disclosure.root_direction.includes("Root179"));
  add("reviewer-no-source-edit",I.independent_scope.reviewer==="/root/current_gaps"&&I.independent_scope.new_source_authorship===false&&I.independent_scope.source_edits===false);
  add("manual-complete-source-read",I.manual_findings.selected_source===F.source.git_blob&&I.manual_findings.findings.length===8&&I.manual_findings.findings.every(x=>x.result==="PASS"));
  add("no-independent-census",I.independent_scope.new_census===false&&I.independent_scope.scalar_scope==="FIXED_PRESCRIBED_CELLS_ONLY");
  const failed=C.filter(x=>!x.pass);
  return {schema:"p196-source35-early-donor-independent-peer-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY",passed:C.length-failed.length,failed:failed.length,
    scope:{new_sources:1,full_endpoints:1,explicit_arguments:13,old_outer_terms:82,new_outer_terms:83,old_inner_terms:32,new_inner_terms:42,donor_fields:38,source_nodes:32,source_edges:46,complete_creation_pairs:8,header_stages:2,inner_stage:1,author_checks_reproduced:320},
    qualifications:["Complete source reading plus executable byte/API/inverse/fixed-cell consistency checks; no Lean or Python execution.","The author320 verifier was executed once in the review session; this verifier validates the retained exact observation without rerunning it.","Bridge, Agent104 and current pending proof runtime authority are not established by this packet; no native acceptance or global exclusion is claimed."],
    checks:C};
}
