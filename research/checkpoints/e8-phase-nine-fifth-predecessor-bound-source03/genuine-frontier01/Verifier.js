function verifyFifthSource03Genuine(x,H,G) {
  const checks=[], eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const ck=(check,ok,detail)=>checks.push({check,result:ok?"PASS":"FAIL",detail});
  const pin=s=>G.textPin(s), J=r=>x[r].json, T=r=>x[r].text;
  for(const [role,v] of Object.entries(x)) ck("ordinary full input "+role,eq(pin(v.text),v.pin),v.pin);
  const p=J("packet"),a=J("API"),oldA=J("baseline_API"),d=J("dependencies"),oldD=J("baseline_dependencies");
  const src=T("source"),old=T("baseline"),inv=J("inverse"),delta=J("root_delta");
  ck("selected current source",eq(p.source,pin(src))&&eq(a.source,p.source)&&eq(d.source,p.source),p.source);
  ck("selected failed source",eq(p.failed_source,pin(old))&&eq(inv.failed_source,p.failed_source)&&eq(delta.before,p.failed_source),p.failed_source);
  ck("current source metadata identities",eq(inv.current_source,p.source)&&eq(delta.after,p.source),inv.current_source);
  ck("one source region",inv.group_count===1&&inv.groups.length===1&&delta.change.occurrences===1,inv.groups.length);
  const g=inv.groups[0],pos=old.indexOf(g.old_text),now=src.indexOf(g.new_text);
  ck("exact change literal",g.old_text==="    exact existingPhaseNineRefinementReverseHead (Q 8) (j+4)\n      (by rw [hlen]; omega)"&&g.new_text==="    exact existingPhaseNineRefinementReverseHead (Q 8) (j+4)\n      (by rw [hlen])",g.label);
  ck("unique old and new region",pos>=0&&now===pos&&old.indexOf(g.old_text,pos+1)<0&&src.indexOf(g.new_text,now+1)<0,{pos,now});
  ck("forward exact whole source",old.replace(g.old_text,g.new_text)===src,p.source);
  ck("reverse exact whole source",src.replace(g.new_text,g.old_text)===old,p.failed_source);
  ck("only seven removed bytes",pin(old).bytes-pin(src).bytes===7&&g.old_text.replace("; omega","")===g.new_text,7);
  ck("outside-region prefix and suffix exact",old.slice(0,pos)===src.slice(0,now)&&old.slice(pos+g.old_text.length)===src.slice(now+g.new_text.length),pos);
  ck("source inverse offsets",eq(g.old_offsets_utf16,[pos])&&eq(g.new_offsets_utf16,[now]),[pos,now]);
  ck("root delta agrees",delta.change.old===g.old_text&&delta.change.replacement===g.new_text&&delta.change.line===392,delta.change.line);
  const oldLine=old.split("\n")[391],newLine=src.split("\n")[391];
  ck("reported line and tactic column",oldLine==="      (by rw [hlen]; omega)"&&oldLine.indexOf("omega")===21&&newLine==="      (by rw [hlen])",{oldLine,newLine});
  const diagnostic=T("diagnostic"),nf=p.native_failure.diagnostic;
  ck("complete exact saved diagnostic",pin(diagnostic).bytes===539&&eq(pin(diagnostic),p.exact_strict_log)&&eq(pin(diagnostic),delta.native_failure.complete_strict_log),pin(diagnostic));
  ck("single observed compiler error",(diagnostic.match(/: error:/g)||[]).length===1&&diagnostic.includes(".lean:392:21: error: no goals to be solved"),"one error, line392:21");
  ck("failure is not native acceptance",nf.exit_code===1&&nf.stage==="strict-build-0"&&nf.stage_status==="failed"&&nf.wall_timeout===false&&nf.seconds<7&&nf.cpu_limit_seconds===1200&&nf.wall_limit_seconds===1210,nf);
  ck("failure source digest exact",nf.source_sha256===pin(old).sha256&&nf.recorded_log_sha256===pin(diagnostic).sha256&&nf.observed_log_bytes===539,nf.source_sha256);
  const raw=T("failure_raw"),rawLines=raw.split("\n").map(l=>l.replace(/^\d{4}-\d\d-\d\dT\S+Z /,""));
  ck("saved ownlog contains every diagnostic line",diagnostic.trimEnd().split("\n").every(l=>rawLines.includes(l)),"saved ordinary RAW only");
  const diagRows=rawLines.filter(l=>l.startsWith("{")).flatMap(l=>{try{return[JSON.parse(l)]}catch{return[]}});
  ck("saved original stage metadata agrees",diagRows.some(r=>r.stage==="strict-build-0"&&r.recorded_log_sha256===pin(diagnostic).sha256&&r.observed_log_bytes===539&&r.exit_code===1&&r.wall_timeout===false),"strict-build metadata");
  const term=J("failure_terminal");
  ck("terminal producer binding",term.run.head_sha===p.native_failure.head&&term.run.id===p.native_failure.run&&term.run.conclusion==="failure"&&term.run.run_attempt===1,{head:term.run.head_sha,run:term.run.id});
  ck("failure history never promoted",p.native.compiled===false&&p.native.accepted===false&&p.native.new_accepted_endpoints===0&&p.current_independent_source_review===null,"author source-only metadata");
  ck("imports/options/prints unchanged",eq(old.match(/^(?:import |set_option |#print ).*$/gm),src.match(/^(?:import |set_option |#print ).*$/gm)),a.imports);
  ck("source forbidden-token gate unchanged",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src),"raw source token scan");
  ck("all eight declarations retained",a.own_declarations.length===8&&oldA.own_declarations.length===8&&a.own_declaration_count===8,8);
  let changed=0;
  for(let i=0;i<a.own_declarations.length;i++) {
    const r=a.own_declarations[i],q=oldA.own_declarations[i],key=r.name;
    ck("declaration identity "+key,r.name===q.name&&r.kind===q.kind&&r.private===q.private,key);
    ck("full current declaration slice "+key,src.slice(r.start_utf16,r.end_utf16)===r.text&&eq(pin(r.text),r.pin),r.pin);
    ck("full prior declaration slice "+key,old.slice(q.start_utf16,q.end_utf16)===q.text&&eq(pin(q.text),q.pin),q.pin);
    ck("exact current header "+key,src.slice(r.header_start_utf16,r.header_end_utf16)===r.header&&eq(pin(r.header),r.header_pin),r.header_pin);
    ck("unchanged complete header "+key,r.header===q.header&&eq(r.header_pin,q.header_pin),r.header_pin);
    const isChanged=r.text!==q.text;if(isChanged)changed++;
    ck("disclosed complete declaration delta "+key,isChanged?(key==="returning_phase_nine_suffix_predecessor"&&q.text.replace(g.old_text,g.new_text)===r.text):r.text===q.text,isChanged);
  }
  ck("exactly one changed complete declaration",changed===1,changed);
  ck("two public types exact",a.public_types.length===2&&eq(a.public_types,oldA.public_types)&&eq(p.public_types,a.public_types),2);
  for(const r of a.public_type_bindings) {
    const own=a.own_declarations.find(t=>r.name.endsWith("."+t.name));
    ck("current public type attachment "+r.name,eq(r.source,p.source)&&src.slice(r.start_utf16,r.end_utf16)===r.header&&eq(pin(r.header),r.header_pin)&&r.header===own.header&&r.declaration_end_utf16===own.end_utf16,r.header_pin);
    ck("same physical return hypotheses "+r.name,r.header.includes("(hk : 0<k)")&&r.header.includes("ReturningRightCaps (304*k) R")&&r.header.includes("(hw : 5≤(R 0).length)")&&r.header.includes("capCell k R 9 4=6")&&r.header.includes("capCell k R 9 1=6"),"same k,R,h; width>=5; exact suffix");
  }
  ck("supplier lists unchanged",eq(a.complete_supplier_source_files,oldA.complete_supplier_source_files)&&eq(a.complete_consumed_supplier_spans,oldA.complete_consumed_supplier_spans),{files:a.complete_supplier_source_files.length,spans:a.complete_consumed_supplier_spans.length});
  ck("13 complete suppliers and 53 full spans",a.complete_supplier_source_files.length===13&&a.complete_consumed_supplier_spans.length===53,{files:13,spans:53});
  const records=d.complete_accepted_records,map=J("accepted_input_map"),byModule={};
  for(const s of a.complete_supplier_source_files) {
    const v=x["supplier_"+s.module];byModule[s.module]=v;
    ck("supplier full original source "+s.module,eq(v.pin,s.pin)&&eq(pin(v.text),s.pin),s.pin);
    ck("supplier accepted record/source/imports "+s.module,records[s.module].source_sha256===s.pin.sha256&&eq(records[s.module].imports,s.imports)&&eq(v.text.match(/^import\s+(.+)$/gm)?.map(l=>l.slice(7).trim())||[],s.imports),s.imports);
  }
  for(const s of a.complete_consumed_supplier_spans) {
    const v=byModule[s.module];
    ck("full supplier span "+s.module+"."+s.name,eq(v.pin,s.source)&&v.text.slice(s.start_utf16,s.end_utf16)===s.text&&eq(pin(s.text),s.pin),s.pin);
    ck("supplier header attachment "+s.module+"."+s.name,s.text.startsWith(s.header),s.header);
  }
  ck("inherited aliases exact",a.inherited_private_alias_count===14&&a.new_private_alias_count===0&&a.complete_consumed_supplier_spans.filter(s=>s.kind==="macro").length===14,{inherited:14,new:0});
  const alias=a.complete_consumed_supplier_spans.find(s=>s.name==="existingPhaseNineRefinementReverseHead");
  const callee=a.complete_consumed_supplier_spans.find(s=>s.name==="reverse_head_at_last");
  ck("exact private alias to accepted Tail supplier",alias.text.includes("`P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction")&&alias.text.includes("`NeutralNineCap.EightBulkPhaseElevenTailRestriction.reverse_head_at_last"),alias.pin);
  ck("callee requires exact last-index length",callee.header==="private theorem reverse_head_at_last (Q : List Nat) (j : Nat)\n    (hlen : Q.length=j+1) :\n    Q.reverse.headD 0=cell Q j :=",callee.pin);
  ck("unchanged actual row length in caller",src.includes("have hlen (u : Nat) : (Q u).length=j+5 := by")&&src.includes("let j := 3+(R 0).length")&&src.includes("let A := fun u i => cell (Q u) (j+i)"),"(j+4)+1 and j+5 are definitionally equal over Nat");
  ck("new caller closes only length argument",src.includes("have last : (Q 8).reverse.headD 0=A 8 4 := by\n"+g.new_text),g.new_text);
  ck("dependent terminal proof retained",src.includes("rw [←lowEnd,last,Nat.add_zero] at ht\n    omega")&&old.includes("rw [←lowEnd,last,Nat.add_zero] at ht\n    omega"),"terminal phase-eight equation unchanged");
  ck("all 104 complete prerequisite records retained",Object.keys(records).length===104&&eq(records,oldD.complete_accepted_records)&&eq(records,J("accepted_required").records),104);
  ck("actual Carry-on-Tail input has624 records",Object.keys(map).length===624&&J("accepted_input_root").actual_input.kind==="ACTUAL_CARRY_ON_TAIL624",624);
  const order=d.topological_accepted_order,seen=new Set(),external=new Set(d.external_toolchain_modules);
  for(const m of order) {
    const r=records[m];
    ck("full accepted input record "+m,eq(r,map[m]),{source_sha256:r.source_sha256,object_sha256:r.object_sha256});
    ck("topological import closure "+m,r.imports.every(v=>seen.has(v)||external.has(v)),r.imports);
    seen.add(m);
  }
  const closure=new Set();function visit(m){if(external.has(m)||closure.has(m))return;if(!records[m])return;closure.add(m);for(const s of records[m].imports)visit(s);}
  for(const m of a.imports)visit(m);
  ck("exact transitive closure from direct Carry import",eq([...closure].sort(),Object.keys(records).sort())&&order.length===104&&new Set(order).size===104,a.imports);
  ck("no pending/provider union or Sixth import",d.pending_provider_count===0&&d.pending_provider_modules.length===0&&d.input_map_union===false&&d.canonical_new_map_created===false&&d.separate_context_only.imported===false&&!a.imports.some(s=>/Sixth/.test(s)),d.separate_context_only);
  ck("accepted input identities",eq(J("accepted_input_root").actual_input.map,x.accepted_input_map.pin)&&eq(J("accepted_input_root").actual_input.receipt,x.accepted_input_receipt.pin)&&eq(J("accepted_input_root").actual_input.plan,x.accepted_input_plan.pin),J("accepted_input_root").actual_input);
  const receipt=J("accepted_input_receipt");
  ck("accepted input receipt unchanged with no proof replay",receipt.pairs===624&&receipt.compilers_invoked===0&&receipt.checkers_invoked===0&&receipt.all_original_bytes_unchanged===true,{pairs:receipt.pairs,compilers_invoked:receipt.compilers_invoked,checkers_invoked:receipt.checkers_invoked});
  const mi=J("metadata_inverse");
  for(const [key,before,current] of [["API","baseline_API","API"],["dependencies","baseline_dependencies","dependencies"]]) {
    const section=mi[key];let out=JSON.parse(T(before)),back=JSON.parse(T(current));
    for(const r of section.groups){
      ck("metadata old field exact "+key+"."+r.key,Object.hasOwn(out,r.key)===r.old_present&&(!r.old_present||eq(out[r.key],r.old_value)),r.old_present);
      ck("metadata new field exact "+key+"."+r.key,Object.hasOwn(back,r.key)===r.new_present&&(!r.new_present||eq(back[r.key],r.new_value)),r.new_present);
      if(r.new_present)out[r.key]=r.new_value;else delete out[r.key];
      if(r.old_present)back[r.key]=r.old_value;else delete back[r.key];
    }
    const ordered=(v,keys)=>Object.fromEntries(keys.map(k=>[k,v[k]]));
    ck("metadata full forward "+key,JSON.stringify(ordered(out,section.new_key_order),null,2)+"\n"===T(current),section.new_pin);
    ck("metadata full reverse "+key,JSON.stringify(ordered(back,section.old_key_order),null,2)+"\n"===T(before),section.old_pin);
  }
  const c=J("root_canonical");
  ck("fixed published ROOT154",c.commit.sha===p.parent.commit&&c.commit.tree.sha===p.parent.tree&&c.commit.parents.length===1&&c.commit.parents[0].sha==="ef0f87bb91743cce48b4d7b63d004c5af29498aa",p.parent);
  for(const [sha,t] of Object.entries(c.trees)) ck("complete canonical node "+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha,t.tree.length);
  const last=c.bindings.at(-1);
  ck("published current source exact path",last.path===p.source_path&&last.entry.sha===p.source.git_blob&&last.entry.mode==="100644"&&last.entry.type==="blob",last);
  const leaf=c.trees[last.parent];
  for(const [path,pin] of [["FifthSource03ExactRepair.json",x.root_delta.pin],["FifthNative02StrictFailureLog.log",x.diagnostic.pin],["FifthNative02OwnlogRAW.log",x.failure_raw.pin],["FifthSource02GenuineRecovered.json",x.baseline_genuine.pin]]) {
    const e=leaf.tree.find(e=>e.path===path);ck("published root adjacent binding "+path,e?.sha===pin.git_blob&&e?.size===pin.bytes&&e?.mode==="100644",pin);
  }
  return {schema:"p196.fifth-source03-genuine-checks.v1",status:checks.every(c=>c.result==="PASS")?"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED":"FAIL",check_count:checks.length,failed:checks.filter(c=>c.result!=="PASS"),checks};
}
