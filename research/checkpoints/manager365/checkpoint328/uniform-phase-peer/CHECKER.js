function reviewUniformPhase(H,S,P,I,M){
  const checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
  const blocks=s=>P.blocks(s).map(b=>({...b,opens:[...new Set(b.opens||[])]}));
  const bodyAssertion=b=>/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(b.proof.trim())||/^funext\b/.test(b.proof.trim())||(b.type.includes("↔")&&/^constructor\b/.test(b.proof.trim()));
  function unwrap(s){
    s=s.trim();const z=P.mask(s);if(!z.startsWith("("))return s;let depth=0;
    for(let i=0;i<z.length;i++){if(z[i]==="(")depth++;if(z[i]===")")depth--;if(depth===0)return i===z.length-1?unwrap(s.slice(1,-1)):s;}return s;
  }
  function firstAnd(s){
    s=unwrap(s);const z=P.mask(s);let depth=0;
    for(let i=0;i<z.length;i++){if("([{".includes(z[i]))depth++;if(")]}".includes(z[i]))depth--;if(z[i]==="∧"&&depth===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return[];
  }
  function patchCheck(original,selected,patches,label){
    let f=original,r=selected;
    patches.forEach((p,i)=>{const a=f.indexOf(p.before);ck(label+".forward.located."+i,a>=0);if(a>=0)f=f.slice(0,a)+p.after+f.slice(a+p.before.length);});
    [...patches].reverse().forEach((p,i)=>{const a=r.lastIndexOf(p.after);ck(label+".reverse.located."+i,a>=0);if(a>=0)r=r.slice(0,a)+p.before+r.slice(a+p.after.length);});
    ck(label+".forward.literal",f===selected);ck(label+".reverse.literal",r===original);
  }
  for(const[key,id]of Object.entries(M))ck("identity."+key,JSON.stringify(H.ident(I[key]))===JSON.stringify(id));
  const old=S.scan(I.original_child),selected=S.scan(I.child),po=S.scan(I.original_parent),parent=S.scan(I.parent);
  const cs=JSON.parse(I.correction),mi=JSON.parse(I.minimum_inverse),di=JSON.parse(I.donor_correction);
  patchCheck(I.original_parent,I.parent,cs.parent.patches,"parent.classical");
  patchCheck(I.original_child,I.child_classical,cs.child.patches,"child.classical");
  patchCheck(I.child_classical,I.child,mi.patches,"child.minimum");
  patchCheck(I.original_donor,I.donor,[di.span],"donor.classical");
  ck("parent.classical.site_count",cs.parent.patches.length===9);
  ck("child.classical.site_count",cs.child.patches.length===8);
  ck("child.minimum.span_count",mi.patches.length===3);
  for(const[label,a,b]of [["parent",po,parent],["child",old,selected],["donor",S.scan(I.original_donor),S.scan(I.donor)]]){
    for(const d of a){const e=b.find(t=>t.name===d.name);
      ck(label+"."+d.name+".header",e?.header===d.header);
      ck(label+"."+d.name+".type",e?.type===d.type);
      ck(label+"."+d.name+".args",JSON.stringify(e?.args)===JSON.stringify(d.args));
      if(d.kind==="def")ck(label+"."+d.name+".definition",e?.body===d.body);
    }
  }
  ck("child.only_added_declaration",selected.length===old.length+1&&selected.filter(d=>!old.some(o=>o.name===d.name)).every(d=>d.private&&d.name==="least_existing_nat"&&d.kind==="theorem"));
  ck("parent.inventory",po.map(x=>x.name).join("\n")===parent.map(x=>x.name).join("\n"));
  for(const key of ["parent","child","donor"]){
    const prior=I["original_"+key];
    ck(key+".imports_literal",JSON.stringify(prior.match(/^import .+$/gm))===JSON.stringify(I[key].match(/^import .+$/gm)));
    ck(key+".options_literal",JSON.stringify(prior.match(/^set_option .+$/gm))===JSON.stringify(I[key].match(/^set_option .+$/gm)));
    ck(key+".no_by_contra",!/\bby_contra\b/.test(P.mask(I[key])));
    ck(key+".no_Nat_find",!/\bNat\.find/.test(P.mask(I[key])));
    ck(key+".no_admission",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(P.mask(I[key])));
  }
  ck("child.direct_imports",JSON.stringify(I.child.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase","import P196.Direct196Nongrowth.TwoEntryTenContinuationTransportCore"]));
  const pd=selected.filter(d=>!d.private),pub=blocks(I.public),full=blocks(I.full),par=blocks(I.parent_full);
  ck("public.inventory",JSON.stringify(pub.map(b=>b.query))===JSON.stringify(pd.map(d=>d.qualified)));
  ck("public.counts",pub.length===10&&pub.reduce((s,b)=>s+b.args.length,0)===142&&pub.filter(bodyAssertion).length===6);
  ck("full.counts",full.length===301&&full.reduce((s,b)=>s+b.args.length,0)===2484&&full.filter(bodyAssertion).length===167);
  ck("full.query_order",JSON.stringify(full.map(b=>b.query))===JSON.stringify([...par,...pub].map(b=>b.query)));
  ck("full.parent_literal",I.full.includes(I.parent_full));
  ck("full.public_literal",I.full.includes(I.public.replace(/^import [^\n]+\n/gm,"")));
  ck("full.exact_example_count",(P.mask(I.full).match(/^\s*example\b/gm)||[]).length===301);
  ck("full.no_opaque_carry_owner",!/\bFoldedDecimal\.carry\b/.test(P.mask(I.full)));
  for(let i=0;i<par.length;i++)ck("inherited.full_assertion."+i,full[i]?.block===par[i].block&&full[i]?.query===par[i].query);
  for(const d of pd){
    const b=pub.find(b=>b.query===d.qualified),f=full.find(b=>b.query===d.qualified);
    ck("public."+d.name+".args",JSON.stringify(b?.args)===JSON.stringify(d.args));
    ck("public."+d.name+".binders",norm(b?.binders||"")===norm(d.binders));
    ck("public."+d.name+".own_namespace",b?.opens.includes(d.namespace));
    ck("public."+d.name+".full_literal",b?.block===f?.block);
    if(d.kind==="def"){
      ck("public."+d.name+".complete_body",norm(b?.type||"")===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")"));
      ck("public."+d.name+".rfl",b?.proof.trim()==="exact Iff.rfl");
    }else{
      ck("public."+d.name+".complete_type",norm(b?.type||"")===norm(d.type));
      ck("public."+d.name+".complete_application",norm(b?.proof||"")===norm("exact "+d.qualified+" "+d.args.join(" ")));
    }
  }
  const pe=parent.find(d=>d.name==="seventeen_fifteen_long_phase"),ep=selected.find(d=>d.name==="seventeen_fifteen_variable_transport");
  ck("endpoint.17_args",ep.arity===17&&JSON.stringify(ep.args)===JSON.stringify(pe.args));
  ck("endpoint.original_binders",ep.binders===pe.binders);
  ck("endpoint.whole_parent_first",norm(unwrap(firstAnd(ep.type)[0]||""))===norm(unwrap(pe.type)));
  ck("endpoint.parent_call_once",(ep.body.match(/\bseventeen_fifteen_long_phase\b/g)||[]).length===1);
  ck("endpoint.parent_exact_arguments",ep.body.includes("seventeen_fifteen_long_phase L W P J a r u v q h p g b c e f old"));
  ck("endpoint.same_system",ep.body.includes("have system := old.1.1.1"));
  ck("endpoint.start_phase",ep.body.includes("TenCarryPhaseAt W P q h p g u v 7 1 0"));
  ck("endpoint.true_exit",ep.body.includes("ten_phase_to_existing_exit W P q h p g u v 7 (3 + k) 1 0"));
  ck("endpoint.internal_room",ep.body.includes("supplied_exit_center_bound W P q h p g k ctx.1"));
  ck("endpoint.no_new_predecessor",!/\b(?:canonical_exists|previous_columns|actual_two_fourteen_incoming_history)\b/.test(ep.body));
  const least=selected.find(d=>d.name==="least_existing_nat"),te=selected.find(d=>d.name==="ten_phase_to_existing_exit");
  ck("minimum.full_type",norm(least.type)===norm("∃ n, p n ∧ ∀ t, t < n → ¬ p t"));
  ck("minimum.bounded_induction",least.body.includes("induction bound with")&&least.body.includes("by_cases earlier : ∃ n, n ≤ bound ∧ p n")&&least.body.includes("exact earlier ⟨t, by omega, pt⟩"));
  ck("exit.minimum_use",te.body.includes("least_existing_nat")&&te.body.includes("exact minimal t ht candidate"));
  ck("exit.original_low",te.body.includes("have lowExit : g j ≤ 4 := exited.1.1.1"));
  const defs=Object.fromEntries(selected.filter(d=>d.kind==="def").map(d=>[d.name,d]));
  ck("trace.actual_carry_bits",defs.TenCarryPhaseAt.body.includes("carry u (i + 1) = m")&&defs.TenCarryPhaseAt.body.includes("carry v (i + 1) = n"));
  ck("trace.two_toggles",defs.TenPhaseReturnAt.body.includes("((m + n) % 2) n")&&defs.TenPhaseReturnAt.body.includes("j m (1 - n)"));
  ck("trace.stride_two",defs.TenPhaseWalk.body.includes("(i + 2 * t)")&&defs.TenPhaseWalk.body.includes("(i + 2 * t + 1)")&&defs.TenPhaseWalk.body.includes("t + 1 < count"));
  ck("trace.same_exit_retained",defs.TenPhaseExitData.body.includes("GrowingCoupledLowExit W P q h p g j")&&defs.TenPhaseExitData.body.includes("∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s"));
  ck("trace.departure_values",defs.TenPhaseExitData.body.includes("= 1 ∨ q (i + 2 * count) = 6")&&defs.TenPhaseExitData.body.includes("= 9 ∨ q (i + 2 * count) = 15")&&defs.TenPhaseExitData.body.includes("= 18"));
  ck("phase.original_guard",defs.SeventeenFifteenPhaseData.body.includes("∀ k, 6 ≤ k →")&&defs.SeventeenFifteenPhaseData.body.includes("q 7 = 10 →"));
  ck("phase.width_bound",defs.SeventeenFifteenPhaseData.body.includes("3 + k ≤ W / 2"));
  ck("foundation.core_contradiction_uses",(I.foundation.match(/apply Classical\.byContradiction/g)||[]).length===4);
  ck("external.failure_line",I.external_failed_source.split("\n")[28].trim()==="by_contra small"&&I.external_log.includes(":29:3: error: unknown tactic"));
  ck("Mathlib.owner_observed",I.mathlib_nat_find.includes("protected def find :")&&I.mathlib_nat_find.includes("protected theorem find_spec")&&I.mathlib_nat_find.includes("protected theorem find_min'"));
  const wanted=["FlatNineAt","nine_band_step","nine_state_not_at_center","nine_coupled_at","growing_nine_at","SameGrowingCoupledContext","GrowingCoupledNineAt","GrowingCoupledLowExit","SameCoupledContext","EightEntrySystem","EightSeventeenOlderData"];
  for(const key of ["donor","uniform","coupled","growing","system","older"]){
    for(const d of S.scan(I[key]).filter(d=>wanted.includes(d.name))){
      const b=full.find(b=>b.query===d.qualified);
      ck("owner."+d.qualified+".present",!!b);
      ck("owner."+d.qualified+".args",JSON.stringify(b?.args)===JSON.stringify(d.args));
      if(d.kind==="def")ck("owner."+d.qualified+".body",norm(b?.type||"")===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")"));
      else ck("owner."+d.qualified+".type",norm(b?.type||"")===norm(d.type));
    }
  }
  return{schema:"p196.agent295.uniform-phase.independent-source-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"CHECKS_REQUIRE_REVIEW",counts:{pass:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass).length},public:{queries:10,arguments:142,bodies:6},full:{queries:301,arguments:2484,bodies:167},checks,failed:checks.filter(x=>!x.pass),execution:{lean:0,parser:0,native:0,provider_replay:0,host:0,ref:0,enumeration:0},limitation:"Text/API checks do not establish elaboration or compile readiness of separately owned imported sources."};
}

function reviewUniformFull(H,S,P,I,M){
 const out=reviewUniformPhase(H,S,P,I,M),checks=out.checks;
 const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const api=JSON.parse(I.author_api),inv=JSON.parse(I.author_inverse),supply=JSON.parse(I.author_supply),packet=JSON.parse(I.author_complete),receipt=JSON.parse(I.author_receipt),am=JSON.parse(I.author_manifest),repro=JSON.parse(I.author_reproduction);
 const aliases=JSON.parse(I.author_aliases),selected=S.scan(I.child);
 ck("author.packet.selected_child",JSON.stringify(packet.selected.source)===JSON.stringify(H.ident(I.child)));
 ck("author.packet.selected_parent",JSON.stringify(packet.selected.parent)===JSON.stringify(H.ident(I.parent)));
 ck("author.packet.selected_donor",JSON.stringify(packet.selected.direct_transport)===JSON.stringify(H.ident(I.donor)));
 ck("author.receipt.complete",JSON.stringify(receipt.complete)===JSON.stringify(H.ident(I.author_complete)));
 ck("author.member_count",packet.members.length===19&&receipt.member_count===19);
 for(const m of packet.members){
  ck("author.member."+m.key+".identity",JSON.stringify(H.ident(m.body))===JSON.stringify(m.identity));
  const r=receipt.members.find(x=>x.key===m.key);
  ck("author.member."+m.key+".receipt",JSON.stringify(r?.identity)===JSON.stringify(m.identity));
 }
 ck("author.input_count",Object.keys(am.inputs).length===29);
 for(const[key,v]of Object.entries(am.inputs))ck("author.input."+key,JSON.stringify(H.ident(I[aliases[key]]))===JSON.stringify(v.identity));
 for(const d of [...api.public,...api.private]){
  const actual=selected.find(x=>x.name===d.name);
  ck("currentAPI."+d.name+".header",actual?.header===d.header);
  ck("currentAPI."+d.name+".type",actual?.type===d.type);
  ck("currentAPI."+d.name+".args",JSON.stringify(actual?.args)===JSON.stringify(d.args));
  ck("currentAPI."+d.name+".body",norm(actual?.body||"")===norm(d.body));
  ck("currentAPI."+d.name+".whole_source_span",I.child.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 }
 for(const d of api.used_public){
  const body=I[aliases[d.input]],actual=S.scan(body).find(x=>x.name===d.name);
  ck("usedAPI."+d.qualified+".owner",JSON.stringify(H.ident(body))===JSON.stringify(d.source_identity));
  ck("usedAPI."+d.qualified+".header",actual?.header===d.header);
  ck("usedAPI."+d.qualified+".type",actual?.type===d.type);
  ck("usedAPI."+d.qualified+".args",JSON.stringify(actual?.args)===JSON.stringify(d.args));
  ck("usedAPI."+d.qualified+".body",norm(actual?.body||"")===norm(d.body));
  ck("usedAPI."+d.qualified+".whole_source_span",body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 }
 for(const d of api.copied_private){
  const child=selected.find(x=>x.name===d.name),parent=S.scan(I.parent).find(x=>x.name===d.name);
  ck("privateCopy."+d.name+".child",norm(child?.declaration||"")===norm(d.declaration));
  ck("privateCopy."+d.name+".parent",norm(parent?.declaration||"")===norm(d.declaration));
  ck("privateCopy."+d.name+".owner",JSON.stringify(d.owner)===JSON.stringify(H.ident(I.parent)));
 }
 for(const d of api.prior_art){
  const actual=S.scan(I.original_donor).find(x=>x.name===d.name);
  ck("priorArt."+d.name+".header",actual?.header===d.header);
  ck("priorArt."+d.name+".type",actual?.type===d.type);
  ck("priorArt."+d.name+".body",norm(actual?.body||"")===norm(d.body));
  ck("priorArt."+d.name+".source",JSON.stringify(d.source_identity)===JSON.stringify(H.ident(I.original_donor)));
 }
 const parentAPI=JSON.parse(I.parent_api);
 for(const p of api.primitive_requests){
   const old=parentAPI.primitive_requests.find(x=>x.qualified===p.qualified);
   ck("primitive."+p.qualified+".literal_reuse",JSON.stringify(p)===JSON.stringify(old));
 }
 ck("authorInverse.creation",inv.source_creation.before===""&&inv.source_creation.after===I.child);
 ck("authorInverse.public",inv.public_audit_creation.after===I.public);
 ck("authorInverse.full_forward",inv.full_audit.prefix+I.parent_full+inv.full_audit.suffix===I.full);
 ck("authorInverse.full_reverse",I.full.slice(inv.full_audit.prefix.length,I.full.length-inv.full_audit.suffix.length)===I.parent_full);
 ck("authorInverse.parent",JSON.stringify(inv.unchanged_parent_source)===JSON.stringify(H.ident(I.parent)));
 ck("authorInverse.parentAPI",JSON.stringify(inv.unchanged_parent_api)===JSON.stringify(H.ident(I.parent_api)));
 const endpoint=selected.find(x=>x.name==="seventeen_fifteen_variable_transport"),parent=S.scan(I.parent).find(x=>x.name==="seventeen_fifteen_long_phase");
 ck("supply.endpoint_type",supply.endpoint_type===endpoint.type);
 ck("supply.parent_type",supply.parent_type===parent.type);
 ck("supply.17_args",JSON.stringify(supply.public_arguments)===JSON.stringify(parent.args));
 ck("supply.context_route",supply.system_route==="old.1.1.1 : EightEntrySystem L W P a r u v q h p g");
 ck("supply.no_new_premise",supply.no_extra_caller_input===true);
 const donorJoin=JSON.parse(I.author_donor_join);
 ck("donorJoin.selected",JSON.stringify(donorJoin.selected_direct)===JSON.stringify(H.ident(I.donor)));
 ck("donorJoin.original",JSON.stringify(donorJoin.original_interface)===JSON.stringify(H.ident(I.original_donor)));
 ck("donorJoin.amendment",JSON.stringify(donorJoin.root_amendment)===JSON.stringify(H.ident(I.donor_correction)));
 ck("authorReproduction.total",repro.total===1356&&repro.passed===1356&&repro.failed.length===0);
 ck("authorReproduction.byte_exact",repro.byte_exact===true&&JSON.stringify(repro.expected)===JSON.stringify(repro.actual));
 ck("authorReproduction.checker",JSON.stringify(repro.source_checker)===JSON.stringify(H.ident(I.author_checker)));
 ck("authorReproduction.report",JSON.stringify(repro.expected)===JSON.stringify(H.ident(I.author_report)));
 ck("author.public_counts",JSON.stringify(api.counts.public)===JSON.stringify(out.public));
 ck("author.full_counts",JSON.stringify(api.counts.full)===JSON.stringify(out.full));
 out.schema="p196.agent295.uniform-phase.independent-full-source-checks.v2";
 out.status=checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"CHECKS_REQUIRE_REVIEW";
 out.counts={pass:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass).length};
 out.failed=checks.filter(x=>!x.pass);
 return out;
}
