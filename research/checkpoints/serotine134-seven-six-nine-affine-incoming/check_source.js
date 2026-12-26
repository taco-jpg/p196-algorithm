function verifySevenSixNinePacket(I,H,P) {
  const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ok(id,pass,detail){checks.push({id,passed:!!pass,detail});}
  const S=I.source.content,A=I.audit.content,D=I.provider_source.content;
  const ds=P.declarations(S),pub=ds.filter(d=>!d.private),pd=P.declarations(D);
  const audit=P.auditExamples(A),peer=JSON.parse(I.provider_peer.content),fqn=I.module+"."+I.endpoint;
  for(const [name,r] of Object.entries({source:I.source,audit:I.audit,provider_source:I.provider_source,provider_audit:I.provider_audit,provider_peer:I.provider_peer}))
    ok("pin:"+name,eq(H(r.content),r.pin),"Complete UTF-8 content independently rehashed.");
  ok("source:assembly",S===I.assembly.header+I.assembly.donors.map(d=>d.text).join("")+I.assembly.scalar+I.assembly.profile+"theorem "+I.endpoint+I.full_raw_type+I.assembly.public_proof+"#print axioms "+fqn+"\n\nend "+I.module+"\n","Exact whole source reconstruction.");
  ok("source:public_count",pub.length===1&&pub[0].name===I.endpoint,"Exactly one new public endpoint.");
  ok("source:declaration_count",ds.length===15&&ds.filter(d=>d.private).length===14,"Twelve copied private declarations and two new private declarations.");
  for(const d of I.assembly.donors){const old=pd.find(x=>x.name===d.name),now=ds.find(x=>x.name===d.name);ok("donor:"+d.name,old?.private&&now?.private&&old.whole===d.text&&now.whole===d.text,"Whole declaration byte identity.");}
  ok("imports:exact",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile"]),"The imported SevenSix provider remains native pending.");
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ok("option:"+opt,S.includes("set_option "+opt)&&A.includes("set_option "+opt),"Source and literal audit options retained.");
  ok("source:no_escape",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b|\bunsafe\s)/.test(S.replace(/^#print axioms.*$/gm,"")),"No proof escape, added axiom, or native_decide.");
  ok("source:print_inside",S.indexOf("#print axioms "+fqn)>0&&S.indexOf("#print axioms "+fqn)<S.lastIndexOf("end "+I.module),"Source print remains inside its namespace.");
  ok("audit:print_inside",A.indexOf("#print axioms "+fqn)>0&&A.indexOf("#print axioms "+fqn)<A.lastIndexOf("end P196.Actual196NongrowthAdjacency.SevenSixNineAffineIncomingAudit"),"Audit print remains inside its namespace.");
  ok("api:full_raw",pub[0].raw_type===I.full_raw_type,"Complete raw type, including every caller hypothesis.");
  ok("audit:single_literal",audit.length===1&&audit[0].raw_type===I.full_raw_type,"Literal full source/audit type byte identity.");
  const args=["k","W","b","d","hk","hcanon","hW","hb","h0","h1","h2"];
  ok("api:eleven_callers",eq(P.explicitArguments(pub[0].raw_type),args),"Eleven explicit callers in source order.");
  ok("audit:direct_application",audit[0].body.trim()==="by\n  exact "+fqn+" "+args.join(" "),"No omitted argument or altered imported conclusion.");
  const upstream="P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile.actual196_three_thirteen_impossible";
  const ud=pd.find(d=>d.name==="actual196_three_thirteen_impossible"),ua=P.auditExamples(I.provider_audit.content)[0];
  ok("provider:review_schema",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING","Actual genuine source/API report, not native acceptance.");
  for(const key of ["source","audit"]){const r=I["provider_"+key];ok("provider:review_"+key,peer[key].commit===r.commit&&peer[key].path===r.path&&peer[key].git_blob===r.pin.git_blob&&peer[key].sha256===r.pin.sha256,"Exact paired provider identity.");}
  ok("provider:full_type",peer.full_public_types[upstream]===ud.raw_type.trim()&&ua.raw_type===ud.raw_type,"Complete imported API authenticated against source, audit and genuine report.");
  ok("provider:public_applied",I.assembly.public_proof.includes("exact "+upstream+"\n      (k-1) L a (by omega) hprev (by omega) hp0 hp1"),"Public exclusion applies to the SAME canonical predecessor.");
  ok("provider:public_not_copied",!ds.some(d=>d.name==="actual196_three_thirteen_impossible"),"Imported public theorem is not duplicated.");
  ok("provider:pending_boundary",peer.native_acceptance===false&&I.dependency_status.native_acceptance===false&&I.dependency_status.object_custody==="NOT_ESTABLISHED_FOR_THIS_CONSUMER","Native and object-custody distinctions remain explicit.");
  const fields=["(hk : 2 ≤ k)","(hW : 5 ≤ W)","(hb : b ≤ 1)","6 ≤ W ∧ (b = 0 → 8 ≤ W)","Canonical (orbit 196 (k-1)) a L","Admissible L (columnSum a L) ∧ 5 ≤ L","nextWidth (columnSum a L) L = W","nextColumns (columnSum a L) L i = columnSum d W i","carry (columnSum a L) L = 1 ∧ L+1 = W","∃ h : Nat, h ≤ 1 ∧ h ≤ b ∧","= [16,9,9-5*b]","= [0,1,1,1-b]","= [1,0,0,h]","(L = 5 → b = 1 ∧ h = 1)","(L = 6 → b = 1 ∧ h = 0)"];
  fields.forEach((v,i)=>ok("api:retained_field:"+i,I.full_raw_type.includes(v),v));
  ok("history:one_predecessor",I.assembly.public_proof.split("actual_predecessor k W d").length===2,"One selected witness and whole-column join.");
  ok("history:no_public_substitution",!/\bsubst\b/.test(I.assembly.public_proof),"The public proof preserves its digit witness and width variables.");
  ok("width:four_same_cut",I.assembly.public_proof.includes("have hi : L-2 = 2 := by omega\n      rw [hi] at hh2"),"At L=4, reflected cut2 meets low2=1.");
  ok("width:five_same_cut",I.assembly.public_proof.includes("have hi : L-3 = 2 := by omega"),"At L=5, reflected cut3 meets low2=1.");
  ok("width:six_same_cut",I.assembly.public_proof.includes("have hi : L-3 = 3 := by omega"),"At L=6, reflected cut3 meets low3=1-b.");
  ok("width:zero_branch",I.assembly.public_proof.includes("have hL7 : 7 ≤ L")&&I.assembly.public_proof.includes("(hfive hLfive).1")&&I.assembly.public_proof.includes("(hsix hLsix).1"),"The b=0 width argument explicitly excludes L=5 and L=6.");
  ok("new_scalar:conjunction",I.assembly.scalar.includes("refine ⟨?_,?_,?_⟩ <;> omega"),"Each novel scalar conclusion is constructed explicitly.");
  ok("new_scalar:saved_diagnostic",I.scalar_result.assignments===152&&I.scalar_result.antecedent_count===3&&I.scalar_result.failures.length===0,"Saved new-only diagnostic; no enumeration in this static verifier.");
  ok("new_scalar:wrap",I.scalar_result.antecedents.some(r=>r.x===9&&r.l===1&&r.h===0&&r.b===0),"The x=9 wrap is retained.");
  ok("new_scalar:two_other_corners",[0,1].every(h=>I.scalar_result.antecedents.some(r=>r.x===4&&r.l===0&&r.h===h&&r.b===1)),"Both b=1 reflected-third choices are retained.");
  ok("occupancy:bounded",I.occupancy.comment_count===144&&I.occupancy.searches.length===3&&I.occupancy.claim_comment_id===8086959716&&I.occupancy.claim_readback_exact===true,"Bounded checks and actual claim, not global novelty.");
  ok("disclosure:assistance",I.assistance.kind.includes("not independent full-source approval"),"Prior complementary hand check is distinct from future source peer review.");
  ok("operations:zero",Object.values(I.operations).every(v=>v===0),"No native/original/binary/intake/validator/ref action.");
  const failed=checks.filter(c=>!c.passed);
  return {schema:"p196-author-static-source-check-v1",status:failed.length?"BLOCKED":"AUTHOR_STATIC_PASS_NATIVE_PENDING",module:I.module,endpoint:I.endpoint,passed:checks.length-failed.length,failed:failed.length,checks,source_pin:H(S),audit_pin:H(A),full_type_pin:H(I.full_raw_type),trimmed_type_pin:H(I.full_raw_type.trim()),explicit_arguments:args,native_acceptance:false,independent_source_approval:false,scalar_census_repeated:false,operations:I.operations};
}
