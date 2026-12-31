function reviewSharedRoom(I,H,P,readAudit,readFields){
  const results=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
  const check=(id,ok,detail)=>results.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const identity=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
  for(const [name,r] of Object.entries(I))check("input.identity."+name,identity(H.ident(r.body),r.identity));
  const packet=JSON.parse(I.author_complete.body),receipt=JSON.parse(I.author_receipt.body);
  const members=Object.fromEntries(packet.members.map(m=>[m.path,m]));
  check("author.member_count",packet.members.length===15&&packet.member_count===15);
  check("author.unique_member_paths",new Set(packet.members.map(m=>m.path)).size===15);
  for(const m of packet.members)check("author.member."+m.path,identity(H.ident(m.body),m.identity)&&receipt.members.some(r=>r.path===m.path&&identity(r.identity,m.identity)));
  check("author.receipt_complete",identity(receipt.complete,I.author_complete.identity)&&receipt.whole_readback===true);
  const source=members["P196/Direct196Nongrowth/TwoEntryActualSharedLateRoom.lean"],publicAudit=members["PUBLIC_FULL_3_21.lean"],
    foundationAudit=members["FOUNDATION_FULL_2_5.lean"],full=members["FULL_240_1839_129.lean"],
    api=JSON.parse(members["FULL_API.json"].body),inverse=JSON.parse(members["EXACT_INVERSE.json"].body),
    supply=JSON.parse(members["SAME_ORIGINAL9_SUPPLY.json"].body),reuse=JSON.parse(members["references/FOUNDATION_ACCEPTED_REUSE.json"].body);
  const declarations=P.scan(source.body).map(clean),parentDeclarations=P.scan(I.parent_source.body).map(clean);
  const ownNamespace="Direct196Nongrowth.TwoEntryActualSharedLateRoom";
  check("source.exact_three_public_theorems",declarations.length===3&&declarations.every(d=>d.kind==="theorem"&&!d.private));
  check("source.public_counts",api.public_count===3&&api.public_arguments===21&&declarations.reduce((n,d)=>n+d.args.length,0)===21);
  check("source.only_direct_import",eq([...source.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[api.direct_import.module])&&identity(api.direct_import.source,I.parent_source.identity));
  check("source.strict_options",source.body.includes("set_option autoImplicit false")&&source.body.includes("set_option Elab.async false"));
  check("source.no_new_axioms_or_unsafe_proof_markers",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(source.body))&&!/set_option\s+(?:linter|warningAsError)/.test(P.mask(source.body)));
  check("source.no_reserved_prefix_identifier",!/\b(?:have|let|def|theorem)\s+prefix\b|\(prefix\s*:/.test(P.mask(source.body)));
  check("source.queries_exact",eq([...source.body.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),declarations.map(d=>d.name)));
  for(let i=0;i<declarations.length;i++){
    const d=declarations[i],a=api.public[i];
    check("api.public."+d.name,["name","kind","header","binders","type","body","declaration"].every(k=>d[k]===a[k])&&eq(d.args,a.args)&&a.arity===d.args.length&&a.namespace===ownNamespace&&a.qualified===ownNamespace+"."+d.name);
    check("api.public_owner."+d.name,a.owner===source.identity.git_blob&&source.body.slice(a.offset,a.offset+a.declaration.length)===a.declaration);
  }
  const phase=parentDeclarations.find(d=>d.name==="TenEightAllLowReturnPhaseAt"),
    actual=parentDeclarations.find(d=>d.name==="ActualTenEightAllLowReturnHistory"),
    original=parentDeclarations.find(d=>d.name==="retain_same_ten_eight_all_low_return");
  for(const [label,d,a] of [["phase",phase,api.retained_phase],["actual",actual,api.retained_actual],["original_nine",original,api.unchanged_original_nine]]){
    check("api.parent."+label,["header","binders","type","body","declaration"].every(k=>d[k]===a[k])&&eq(d.args,a.args)&&a.owner===I.parent_source.identity.git_blob);
  }
  const fs=readFields(P.mask(phase.body));
  check("parent.phase_91_fields",fs.length===91&&api.ordered_phase_fields.length===91);
  for(let i=0;i<fs.length;i++){
    const f=fs[i],a=api.ordered_phase_fields[i];
    check("parent.ordered_field."+String(i+1).padStart(2,"0"),(f.kind==="witness"?(a.kind==="exists"&&f.text===a.name):(a.kind==="field"&&norm(f.text)===norm(a.text))));
  }
  const destruct=/rcases supplied with\s*⟨([\s\S]*?)⟩/.exec(declarations[1].body)[1].split(",").map(s=>s.trim());
  check("source.destructure_all_91",destruct.length===91&&eq(destruct,api.destructure_names));
  const used={61:"a",62:"L",63:"hA",68:"age",78:"entryAt"};
  check("source.destructure_only_existing_fields",destruct.every((n,i)=>n===(used[i+1]||"_")));
  check("source.canonical_field63",norm(fs[62].text)==="Canonical (orbit 196 (t - 9)) a L");
  check("source.actual_age_field68",norm(fs[67].text)==="101 ≤ t - 9");
  check("source.q4_eight_field78",norm(fs[77].text).startsWith("(columnSum w W 4 = 8 → EightEntrySystem L W P (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g ∧"));
  check("source.whole_phase_first",declarations[1].type.startsWith("TenEightAllLowReturnPhaseAt t W P w d p g ∧")&&declarations[1].body.includes("refine ⟨old, ?_, ?_⟩"));
  check("source.original_nine_binders_literal",declarations[2].binders===original.binders&&eq(declarations[2].args,original.args)&&declarations[2].args.length===9);
  check("source.whole_actual_first",declarations[2].type.startsWith(original.type+" ∧"));
  check("source.parent_call_once_same_arguments",(declarations[2].body.match(/\bretain_same_ten_eight_all_low_return\b/g)||[]).length===1&&norm(declarations[2].body).includes("retain_same_ten_eight_all_low_return t P d p g ht old fourth start"));
  check("source.enrichment_same_w_W",norm(declarations[2].body).endsWith("intro w W phase exact retain_same_phase_late_room t W P w d p g phase"));
  check("source.no_new_original_witness_selection",!/obtain|choose|rcases/.test(P.mask(declarations[2].body)));
  const foundationNames=[["DecimalWidthGrowth","numeric196_width_bounds"],["DecimalQuantitativeMass","decimalLength_of_canonical"]];
  const foundationDecls=[];
  for(let j=0;j<foundationNames.length;j++){
    const [ns,name]=foundationNames[j],s=I.foundation_source.body;
    const begins=[...s.matchAll(new RegExp("^namespace "+ns+"\\s*$","gm"))],ends=[...s.matchAll(new RegExp("^end "+ns+"\\s*$","gm"))];
    check("foundation.namespace_pair."+ns,begins.length===1&&ends.length===1&&begins[0].index<ends[0].index);
    const start=s.indexOf("theorem "+name,begins[0].index),tail=s.slice(start+("theorem "+name).length,ends[0].index),next=/^(?:private\s+)?(?:theorem|def|abbrev|lemma|structure|instance|inductive|#print|end)\b/m.exec(tail);
    const fragment=s.slice(start,next?start+("theorem "+name).length+next.index:ends[0].index);
    const d=P.scan("namespace "+ns+"\n"+fragment+"\nend "+ns).map(clean).find(d=>d.name===name),a=api.foundation_owners[j];
    foundationDecls.push(d);
    check("foundation.complete_declaration."+name,["header","binders","type","body","declaration"].every(k=>d[k]===a[k])&&eq(d.args,a.args)&&a.namespace===ns&&a.qualified===ns+"."+name);
    check("foundation.owner_offset."+name,a.owner===I.foundation_source.identity.git_blob&&s.slice(a.offset,a.offset+a.declaration.length)===a.declaration);
  }
  check("foundation.numeric_full_contract",norm(foundationDecls[0].type)==="∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"&&eq(foundationDecls[0].args,["K"]));
  check("foundation.decimal_length_full_contract",norm(foundationDecls[1].binders)==="(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L)"&&foundationDecls[1].type==="decimalLength n = L");
  check("source.exact_width_transport",norm(declarations[0].body)==="by obtain ⟨e, K, hE, lower, upper⟩ := DecimalWidthGrowth.numeric196_width_bounds n have sameWidth : K = L := (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 n) e K hE).symm.trans (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 n) a L hA) rw [sameWidth] at lower upper exact ⟨lower, upper⟩");
  check("source.both_bounds_retained",norm(declarations[0].type)==="n + 11 ≤ 4 * L ∧ 2 * L ≤ n + 7"&&norm(declarations[1].type).includes("(t - 9) + 11 ≤ 4 * K ∧ 2 * K ≤ (t - 9) + 7 ∧ 28 ≤ K ∧ 9 < K"));
  check("source.existing_canonical_and_clock_only",norm(declarations[1].body).includes("same_canonical_width_bounds (t - 9) K e hE")&&norm(declarations[1].body).includes("same_canonical_width_bounds (t - 9) L a hA"));
  const system=P.scan(I.system_source.body).map(clean).find(d=>d.name==="EightEntrySystem"),
    growing=P.scan(I.growing_source.body).map(clean).find(d=>d.name==="SameGrowingCoupledContext");
  for(const [name,d,a,r] of [["system",system,api.system_owner,I.system_source],["growing",growing,api.growing_context_owner,I.growing_source]]){
    check("api.width_context."+name,["header","binders","type","body","declaration"].every(k=>d[k]===a[k])&&eq(d.args,a.args)&&a.owner===r.identity.git_blob);
  }
  check("source.true_W_projection",norm(system.body).startsWith("8 < L ∧ W = L + 1 ∧ SameGrowingCoupledContext W P q h p g ∧")&&declarations[1].body.includes("system.2.1"));
  check("source.true_P_projection",norm(growing.body).startsWith("P = W + 1 ∧")&&declarations[1].body.includes("system.2.2.1.1"));
  const pub=readAudit(publicAudit.body,P),found=readAudit(foundationAudit.body,P),
    old=readAudit(I.parent_full.body,P),all=readAudit(full.body,P);
  const counts=a=>({assertions:a.length,args:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(x=>/^(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(x.proof)).length,queries:a.filter(x=>x.query).length});
  check("audit.public_3_21",eq(counts(pub),{assertions:3,args:21,bodies:0,queries:3}));
  check("audit.foundation_2_5",eq(counts(found),{assertions:2,args:5,bodies:0,queries:2}));
  check("audit.parent_235_1813_129",eq(counts(old),{assertions:235,args:1813,bodies:129,queries:235}));
  check("audit.combined_240_1839_129",eq(counts(all),{assertions:240,args:1839,bodies:129,queries:240})&&eq(counts(all),api.full_audit.counts));
  check("audit.pins",identity(api.full_audit.identity,full.identity)&&identity(api.public_audit,publicAudit.identity)&&identity(api.foundation_audit,foundationAudit.identity));
  for(const [set,decls,label] of [[pub,declarations,"public"],[found,foundationDecls,"foundation"]]){
    for(let i=0;i<set.length;i++){
      const a=set[i],d=decls[i];
      check("audit.full_type."+label+"."+d.name,a.binders===d.binders&&a.type===d.type&&eq(a.args,d.args)&&a.query===d.qualified&&a.proof==="exact "+d.qualified+" "+d.args.join(" "));
      check("audit.namespace_before_example."+label+"."+d.name,a.opens.includes(ownNamespace)&&a.opens.includes("DecimalDigits")&&a.opens.includes("FoldedDecimal"));
    }
  }
  const shape=a=>({block:a.block,binders:a.binders,args:a.args,type:a.type,proof:a.proof,query:a.query});
  for(let i=0;i<old.length;i++)check("audit.inherited_literal."+String(i+1).padStart(3,"0"),eq(shape(all[i]),shape(old[i])));
  for(let i=0;i<5;i++)check("audit.new_suffix_literal."+i,eq(shape(all[235+i]),shape([...found,...pub][i])));
  check("audit.api_inventory_length",api.full_audit.assertions.length===240);
  for(let i=0;i<all.length;i++){
    const a=all[i],m=api.full_audit.assertions[i];
    check("audit.api_full_assertion."+String(i+1).padStart(3,"0"),m.index_1===i+1&&m.binders===a.binders&&m.type===a.type&&eq(m.args,a.args)&&m.query===a.query&&m.proof.replace(/^by\s*/,"")===a.proof&&m.full_assertion.slice(7).trim()===a.block);
  }
  function patch(before,ops){
    let out=before;
    for(const o of ops){
      if(out.slice(o.offset,o.offset+o.before.length)!==o.before)throw Error("forward span mismatch");
      out=out.slice(0,o.offset)+o.after+out.slice(o.offset+o.before.length);
    }return out;
  }
  function undo(after,ops){
    let out=after;
    for(const o of [...ops].reverse()){
      if(out.slice(o.offset,o.offset+o.after.length)!==o.after)throw Error("inverse span mismatch");
      out=out.slice(0,o.offset)+o.before+out.slice(o.offset+o.after.length);
    }return out;
  }
  for(const a of inverse.additions){
    const actual=members[a.path];
    check("inverse.addition."+a.path,identity(H.ident(""),a.before)&&identity(actual.identity,a.after)&&patch("",a.operations)===actual.body&&undo(actual.body,a.operations)==="");
  }
  check("inverse.full_audit_two_spans",inverse.full_audit.operations.length===2&&identity(inverse.full_audit.before,I.parent_full.identity)&&identity(inverse.full_audit.after,full.identity)&&patch(I.parent_full.body,inverse.full_audit.operations)===full.body&&undo(full.body,inverse.full_audit.operations)===I.parent_full.body);
  const layout=inverse.prepublication_layout;
  check("inverse.prepublication_layout",identity(H.ident(layout.initial_body),layout.initial_identity)&&identity(source.identity,layout.selected_identity)&&patch(layout.initial_body,[layout.operation])===source.body&&undo(source.body,[layout.operation])===layout.initial_body);
  check("inverse.original_files_unchanged",inverse.old_files_edited===0&&identity(inverse.unchanged.parent_source,I.parent_source.identity)&&identity(inverse.unchanged.parent_full_audit,I.parent_full.identity)&&identity(inverse.unchanged.foundation,I.foundation_source.identity));
  const plan=JSON.parse(I.provider_plan.body),row=plan.providers["P196.Foundations.LychrelDigitSums"],binding=row.evidence.historical_binding;
  check("custody.Foundation_source_join",identity(row.source,I.foundation_source.identity)&&identity(row.local_source,I.foundation_source.identity)&&reuse.source_sha256===I.foundation_source.identity.sha256);
  check("custody.Foundation_original_object_join",row.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&row.object.bytes===13922984&&identity(row.object,row.local_object)&&row.object.sha256===reuse.object_sha256&&binding.object_sha256===reuse.object_sha256);
  check("custody.Foundation_original_key_join",binding.original_stored_kernel_key===reuse.replay_key&&binding.source_sha256===reuse.source_sha256&&binding.new_compilation===false&&binding.new_replay===false);
  check("custody.Foundation_no_recovery_inference",supply.remote_history.some(x=>x.kind==="ORIGINAL_REPORT_PATH_LOOKUP_404")&&receipt.execution.native===0&&receipt.execution.provider===0&&packet.execution.native===0);
  check("custody.author_counts_not_elaboration",JSON.parse(members["checks/RESULTS.json"].body).failed===0&&packet.status==="SOURCE_ONLY_UNCOMPILED");
  return {schema:"p196.390.shared-room.independent-source-data-checks.v1",scope:"Text, UTF-8 identity, full API, exact inverse and existing custody joins only; not Lean parsing or elaboration.",total:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,results,observed:{public:counts(pub),foundation:counts(found),combined:counts(all),old_fields:fs.length,source_identity:source.identity},execution:{lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0}};
}
