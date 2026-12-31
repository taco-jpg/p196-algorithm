"use strict";
return function review(I) {
 const H=Function(I.HASH)(),S=Function(I.SCANNER)(),P=Function(I.PARSER)();
 const checks=[];
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(String(s)).replace(/\s+/g," ").trim();
 const scan=s=>S.scan(s).map(d=>({...d,declaration:clean(d.declaration),body:clean(d.body)}));
 function check(id,pass,detail){checks.push({id,pass:!!pass,...(!pass&&detail?{detail}:{})});}
 function eq(id,a,b){check(id,JSON.stringify(a)===JSON.stringify(b));}
 const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
 const ds=scan(I.SOURCE),pub=ds.filter(d=>!d.private),pa=P.blocks(I.PUBLIC),fa=P.blocks(I.FULL),old=P.blocks(I.PARENT_FULL);
 const stats=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(d=>/\brfl\b|\bconstructor\b/.test(d.proof)).length];
 eq("counts.source",ds.length,17);eq("counts.private",ds.filter(d=>d.private).length,11);
 eq("counts.public",stats(pa),[6,97,3]);eq("counts.full",stats(fa),[366,3350,206]);eq("counts.parent",stats(old),[360,3253,203]);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighTransport";
 const ownerBySha={};for(const v of Object.values(I))if(typeof v==="string")ownerBySha[H.ident(v).git_blob]=v;
 for(const d of ds) {
  const a=api.declarations.find(x=>x.qualified===d.qualified);check("own."+d.name+".record",!!a);if(!a)continue;
  for(const k of ["name","qualified","namespace","kind","private","header","binders","args","arity","type","body","declaration"])eq("own."+d.name+"."+k,a[k],d[k]);
  eq("own."+d.name+".owner",a.owner,H.ident(I.SOURCE).git_blob);
  eq("own."+d.name+".identity",a.identity,H.ident(I.SOURCE));
  eq("own."+d.name+".offset",a.offset,I.SOURCE.indexOf(d.declaration));
 }
 for(let i=0;i<pub.length;i++){
  const d=pub[i],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type;
  const proof=d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ");
  for(const [label,a]of [["public",pa[i]],["full",fa[old.length+i]]]){
   eq(label+"."+d.name+".query",a.query,d.qualified);eq(label+"."+d.name+".binders",a.binders,d.binders);
   eq(label+"."+d.name+".args",a.args,d.args);eq(label+"."+d.name+".type",a.type,expectedType);eq(label+"."+d.name+".proof",a.proof,proof);
   check(label+"."+d.name+".namespace",a.opens.includes(ns));
  }
 }
 for(let i=0;i<old.length;i++)for(const f of ["query","binders","args","type","proof","block"])eq("inherited."+i+"."+f,fa[i][f],old[i][f]);
 const ownerCache={};
 for(const d of api.used_contracts){
  const source=ownerBySha[d.owner];check("used."+d.qualified+".held",typeof source==="string");if(!source)continue;
  eq("used."+d.qualified+".source_identity",H.ident(source),d.identity);
  eq("used."+d.qualified+".whole_span",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);
  let actual;
  if(d.owner==="8a865176625283648a8a20dd2411ed77670eb0a2")actual=scan("namespace "+d.namespace+"\n"+d.declaration+"\nend "+d.namespace+"\n")[0];
  else {ownerCache[d.owner]||=scan(source);actual=ownerCache[d.owner].find(x=>x.qualified===d.qualified);}
  check("used."+d.qualified+".found",!!actual);if(!actual)continue;
  for(const k of ["header","binders","type","args","arity","body","declaration"])eq("used."+d.qualified+"."+k,d[k],actual[k]);
 }
 eq("used.count",api.used_contracts.length,50);
 for(const c of api.copied_private){
  const donor=scan(ownerBySha[c.owner.git_blob]).find(d=>d.name===c.name),selected=ds.find(d=>d.name===c.name);
  eq("copied."+c.name+".donor",donor.declaration,c.body);eq("copied."+c.name+".selected",selected.declaration,c.body);
  eq("copied."+c.name+".hash",H.ident(c.body),c.declaration_identity);
 }
 eq("copied.count",api.copied_private.length,10);
 const local=scan(I.LOCAL_CHECKPOINT);
 for(const d of local)eq("local_preserved."+d.name,ds.find(x=>x.name===d.name).declaration,d.declaration);
 eq("local.count",local.length,12);
 const sc=iv.source_creation;
 eq("inverse.source_creation",sc.prefix+sc.copied_private.map(x=>x.body).join(sc.helper_separator)+sc.helper_separator+sc.local+sc.extension+sc.end,I.SOURCE);
 const [before,after]=iv.local_to_selected.spans[0];
 eq("inverse.single_span_count",iv.local_to_selected.spans.length,1);
 eq("inverse.unique_before",I.LOCAL_CHECKPOINT.split(before).length-1,1);
 eq("inverse.unique_after",I.SOURCE.split(after).length-1,1);
 eq("inverse.forward",I.LOCAL_CHECKPOINT.replace(before,after),I.SOURCE);
 eq("inverse.reverse",I.SOURCE.replace(after,before),I.LOCAL_CHECKPOINT);
 const pc=iv.public_creation,fc=iv.full_assembly;
 eq("inverse.public_creation",pc.prefix+pc.opens+pc.separator+pc.examples.join(pc.separator),I.PUBLIC);
 eq("inverse.full_creation",fc.prefix+I.PARENT_FULL+fc.separator+fc.ownRest,I.FULL);
 eq("inverse.full_reverse",I.FULL.slice(fc.prefix.length,I.FULL.length-(fc.separator+fc.ownRest).length),I.PARENT_FULL);
 eq("inverse.full_base_hash",fc.base,H.ident(I.PARENT_FULL));
 const parent=scan(I.PARENT_SOURCE),adapter=ds.find(d=>d.name==="direct_flat_high_to_existing_exit");
 const parentAdapter=parent.find(d=>d.name==="direct_flat_uv_return");
 eq("adapter.literal22",adapter.binders,parentAdapter.binders);eq("adapter.ordered22",adapter.args,parentAdapter.args);eq("adapter.arity",adapter.arity,22);
 check("adapter.parent_first",adapter.type.startsWith(parentAdapter.type+" ∧"));
 eq("adapter.parent_once",adapter.body.split("direct_flat_uv_return").length-1,1);
 check("adapter.both_high_cuts_and_ten",adapter.body.includes("intro high ten")&&adapter.body.includes("retained.2.2.2 high ten"));
 check("adapter.no_new_return",adapter.body.includes("retained, ?_")&&adapter.body.includes("returned.2 exited nextBefore"));
 const high=ds.find(d=>d.name==="high_ten_two_step"),transport=ds.find(d=>d.name==="high_ten_to_existing_exit"),ind=ds.find(d=>d.name==="exit_by_distance");
 eq("local_transport.literal22",high.binders,transport.binders);eq("local_transport.ordered22",high.args,transport.args);
 eq("supply.local22",high.args,supply.common_inputs);eq("supply.adapter22",adapter.args,supply.original_adapter_inputs);
 check("first_room",ds.find(d=>d.name==="next_at").body.indexOf("have nextRoom")<ds.find(d=>d.name==="next_at").body.indexOf("have cells := physical_cells"));
 check("local.first_actual_step",high.body.includes("limit room start.2.1 exited before"));
 check("local.true_high_bits",high.body.includes("uInner, vInner")&&high.body.includes("returned.2.2.2 ⟨uInner, vInner⟩ tenAt"));
 check("local.same_middle_partition",high.body.includes("rcases returned.1.2.2 with"));
 check("local.middle_before_second",high.body.indexOf("middleStrict")<high.body.indexOf("followingCells"));
 check("local.second_map_after_middle",high.body.includes("room middleBand exited beforeMiddle"));
 check("local.terminal_kept",high.body.includes("by_cases atExit : i + 2 = j"));
 check("local.non10_terminal",high.body.includes("have strict := (conditional ten).1"));
 check("local.strict_domain_from_before",high.body.includes("have band := before (i + 2) (by omega) strict"));
 check("local.same_source_shift",high.body.includes("i + 2 - 1 = i + 1")&&high.body.includes("i + 1 - 1 = i"));
 check("local.whole_step_fields",high.body.includes("highMiddle, returned, secondCells, conditional"));
 check("induction.actual_recursor",ind.body.includes("induction fuel using Nat.strongRecOn with"));
 check("induction.distance",ind.header.includes("i + fuel = j"));
 check("induction.strict_decrease",ind.body.includes("ih (j - (i + 2)) (by omega) (i + 2) (by omega) nextStep"));
 check("induction.same_exit",ind.body.includes("room returned.2 exited nextBefore"));
 check("induction.walk_complete",ds.find(d=>d.name==="HighDirectFlatWalk").body.includes("HighDirectFlatTwoStepData"));
 check("induction.walk_shift",ind.body.includes("i + 2 + 2 * (t - 1) = i + 2 * t"));
 check("induction.last_shift",ind.body.includes("i + 2 + 2 * (count - 1) = i + 2 * ((count + 1) - 1)"));
 check("induction.endpoint_shift",ind.body.includes("i + 2 + 2 * count = i + 2 * (count + 1)"));
 check("induction.positive_base",ind.body.includes("before, 1, by omega"));
 check("induction.whole_base",ind.body.includes("using kept"));
 const exit=ds.find(d=>d.name==="HighDirectFlatExitData");
 check("exit.first_start_low_before",exit.body.startsWith("HighDirectFlatUVTenAt")&&exit.body.includes("GrowingCoupledLowExit")&&exit.body.includes("∀ t, i ≤ t → t < j"));
 check("exit.positive_count",exit.body.includes("∃ count, 0 < count ∧ i + 2 * count ≤ j"));
 check("exit.no10",exit.body.includes("q (i + 2 * count) ≠ 10"));
 for(const q of [1,6,9,15,18])check("exit.surviving_Q"+q,exit.body.includes("q (i + 2 * count) = "+q));
 check("exit.full_last_step",exit.body.includes("HighDirectFlatTwoStepData W P q h p g u v (i + 2 * (count - 1)) j"));
 const std=api.standard_recursor;
 eq("recursor.owner",H.ident(I.STDLIB_SOURCE),std.owner);
 eq("recursor.interface",norm(I.STDLIB_SOURCE.slice(std.declaration_start_utf16).split("\n\n")[0]),norm(std.interface));
 check("recursor.same_ih_order",std.interface.includes("(∀ m, m < n → motive m)"));
 check("source.no_unsupported_constructs",!/\b(?:by_contra|native_decide|sorry|admit|Nat\.find)\b/.test(P.mask(I.SOURCE)));
 check("source.no_old_phase_cast",!/\bTenCarryPhaseAt\b/.test(P.mask(I.SOURCE)));
 check("source.no_extra_actual_wrapper",!/\b(?:FirstGReturn|PostReturn|Original9|Actual196)\b/.test(P.mask(I.SOURCE)));
 eq("source.one_direct_import",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility"]);
 check("source.exact_options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 check("audits.declared_carry_owner",!P.mask(I.FULL).includes("FoldedDecimal.carry")&&I.FULL.includes("DecimalDigits.carry"));
 const peer=JSON.parse(I.PARENT_PEER_DECISION),disposition=JSON.parse(I.DISPOSITION);
 eq("peer.status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const[k,v]of Object.entries({source:I.PARENT_SOURCE,public_audit:I.PARENT_PUBLIC,full_audit:I.PARENT_FULL,api:I.PARENT_API}))eq("peer."+k,peer.selected[k],H.ident(v));
 eq("peer.additive_pin",disposition.later_peer.decision,H.ident(I.PARENT_PEER_DECISION));
 eq("peer.additive_complete",disposition.later_peer.complete,H.ident(I.PARENT_PEER_COMPLETE));
 eq("peer.additive_receipt",disposition.later_peer.receipt,H.ident(I.PARENT_PEER_RECEIPT));
 eq("peer.construction_pending_preserved",api.direct_imports[0].peer_at_construction,"AGENT392_PENDING_AT_CONSTRUCTION");
 check("peer.trigger_qualified",I.PARENT_TRIGGER_CLARIFICATION.includes("q (i + 1) = 10"));
 for(const [label,text]of [["author",I.AUTHOR_COMPLETE],["parent_peer",I.PARENT_PEER_COMPLETE]]) {
  const c=JSON.parse(text);for(const m of c.members||c.records||[])eq(label+".member."+m.path,H.ident(m.body),m.identity);
 }
 return{schema:"p196.agent295.high-q10.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_FINDINGS",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Independent source/API/inverse/owner/namespace/custody comparisons; mathematical review is recorded separately. No Lean elaboration, native/provider/host/ref/enumeration."};
};