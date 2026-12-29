function reviewFamilyBatch(input, hash, parse) {
  const checks=[],add=(topic,pass,detail={})=>checks.push({topic,pass:!!pass,...detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const idEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const core=new Map(input.core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
  const sourceMap=input.source_map.files,targets=[...input.selection.targets,input.selection.unchanged_facade];
  const source=m=>sourceMap[m.replaceAll(".","/")+".lean"];
  const summaries=[],completeSpans=[];let typed=0,empty=0,totalBodies=0;
  add("fourteen unaccepted targets",targets.length===14&&targets.every(t=>!core.has(t.module)));
  const seen=new Set(core.keys());
  for(const t of targets) {
    const s=source(t.module),a=parse(t.module,s),id=hash.id(s);
    add(t.module+" exact current source",idEq(id,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
    add(t.module+" exact complete audits",eq(a.audits,t.expected_audits)&&a.bodies===t.theorem_body_count);
    add(t.module+" imports and topological dependencies",eq(a.imports,t.direct_imports)&&a.imports.every(m=>!m.startsWith("P196.")||seen.has(m)));
    add(t.module+" unchanged proof/resource policy",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s)&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 4000000"));
    totalBodies+=a.bodies;seen.add(t.module);summaries.push({module:t.module,identity:id,bodies:a.bodies,audits:a.audits});
  }
  add("ninety-one new bodies and audits",totalBodies===91&&targets.reduce((n,t)=>n+t.expected_audits.length,0)===91);
  for(const sub of input.index.subjects) {
    const current=source(sub.module);
    if(!sub.inverse){add(sub.part+" unchanged whole original",idEq(hash.id(current),sub.baseline));continue;}
    const iv=input.inverses[sub.part],old=iv.complete_before_text,now=iv.complete_after_text,spans=iv.ordered_spans;
    add(sub.part+" before/after complete identities",idEq(hash.id(old),sub.baseline)&&idEq(hash.id(now),sub.current.identity)&&now===current);
    const oldParsed=parse(sub.module,old),newParsed=parse(sub.module,now);
    add(sub.part+" all public names imports and proof counts unchanged",eq(oldParsed,newParsed));
    let forward=old,backward=now,oldMasked="",newMasked="",op=0,np=0;
    for(const s of spans) {
      const detail={module:sub.module,theorem:s.theorem};
      add(s.theorem+" exact ordered boundaries",s.old_offset_utf16>=op&&s.new_offset_utf16>=np&&old.slice(s.old_offset_utf16,s.old_offset_utf16+s.old_text.length)===s.old_text&&now.slice(s.new_offset_utf16,s.new_offset_utf16+s.new_text.length)===s.new_text,detail);
      add(s.theorem+" exact UTF8 offsets and span hashes",hash.id(old.slice(0,s.old_offset_utf16)).bytes===s.old_offset_utf8&&hash.id(now.slice(0,s.new_offset_utf16)).bytes===s.new_offset_utf8&&idEq(hash.id(s.old_text),s.old_span_identity)&&idEq(hash.id(s.new_text),s.new_span_identity),detail);
      const marker=" := by\n",split=s.old_text.indexOf(marker),header=s.old_text.slice(0,split+marker.length),body=s.old_text.slice(split+marker.length);
      add(s.theorem+" complete unchanged theorem statement",split>=0&&header===s.header&&s.new_text.startsWith(header)&&s.old_text===s.header+s.old_body&&s.new_text===s.header+s.new_body,detail);
      const h=/PlainNodeCoverage (\(\[([0-9,]+)\]\+\+tail\)) \[\] ([01]) ([01]) ([01]) ([01]) (\d+)\n      \((stemRows_\d+) outputs\) := by\n$/.exec(header);
      add(s.theorem+" exact original input and all five ports",!!h,detail);
      if(!h)continue;
      const cells=h[2].split(","),y=cells.shift(),rest=cells.length?"(["+cells.join(",")+"]++tail)":"tail",oldRest="(["+cells.join(",")+"]++tail)",ports=h.slice(3,8).join(" "),out=h[8],cons="("+y+"::"+rest+")";
      let expected="",evidence,edges;
      if(s.kind==="typed_children_full_application") {
        typed++;
        const lines=body.split("\n"),first="  apply prefix_cons_cover_of_edges "+y+" "+oldRest+" []",secondPrefix="    "+ports+" ";
        const thirdPrefix="    (fun row => row∈"+out+" outputs) ";
        add(s.theorem+" unchanged original cover application",lines[0]===first&&lines[1].startsWith(secondPrefix)&&lines[2].startsWith(thirdPrefix),detail);
        edges=lines[1].slice(secondPrefix.length);evidence=lines[2].slice(thirdPrefix.length);
        const children=lines.slice(3).join("\n");
        add(s.theorem+" complete child proof preservation",children===s.old_children&&children.startsWith("  intro edge hEdge\n"),detail);
        expected="  have hChildren :\n      ∀ edge : PrefixTransition, edge∈"+edges+" →\n        PrefixTransitionCover "+rest+" [] "+h[3]+" "+h[4]+"\n          (fun row => row∈"+out+" outputs) edge := by\n"+children.split("\n").map(l=>"  "+l).join("\n")+"\n";
      } else {
        empty++;
        const e=/^  exact empty_plain_node_coverage (\d+) (\(\[[0-9,]*\]\+\+tail\)) \[\] ([01] [01] [01] [01] \d+) (\S+)$/.exec(body);
        add(s.theorem+" original empty-edge application",s.kind==="empty_full_application"&&!!e&&e[1]===y&&e[2]===oldRest&&e[3]===ports,detail);
        if(!e)continue;evidence=e[4];
      }
      expected+="  intro result hResult\n  have hInput : "+h[1]+"="+cons+" := rfl\n  have hStart : result∈prefixPreimagesWithPorts "+cons+" [] "+ports+" :=\n    Eq.mp (congrArg\n      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] "+ports+")\n      hInput) hResult\n";
      expected+=s.kind==="typed_children_full_application"?
        "  exact prefix_cons_cover_of_edges "+y+" "+rest+" []\n    "+ports+" "+edges+"\n    (fun row => row∈"+out+" outputs) "+evidence+"\n    hChildren result hStart":
        "  exact empty_plain_node_coverage "+y+" "+rest+" [] "+ports+"\n    "+evidence+" result hStart";
      add(s.theorem+" complete introduced proof body exact reviewed normal form",s.new_body===expected,detail);
      const join=input.api.exact_application_joins.find(x=>x.module===sub.module&&x.theorem===s.theorem);
      add(s.theorem+" exact accepted edge supplier",!!join&&join.call.evidence===evidence&&input.api.complete_edge_contracts.some(c=>c.full_name===evidence),detail);
      oldMasked+=old.slice(op,s.old_offset_utf16)+"__DECL_"+s.theorem+"__";
      newMasked+=now.slice(np,s.new_offset_utf16)+"__DECL_"+s.theorem+"__";
      op=s.old_offset_utf16+s.old_text.length;np=s.new_offset_utf16+s.new_text.length;
      completeSpans.push({module:sub.module,...s});
    }
    oldMasked+=old.slice(op);newMasked+=now.slice(np);
    add(sub.part+" every byte outside changed declarations preserved",oldMasked===newMasked);
    for(const s of [...spans].reverse()){
      forward=forward.slice(0,s.old_offset_utf16)+s.new_text+forward.slice(s.old_offset_utf16+s.old_text.length);
      backward=backward.slice(0,s.new_offset_utf16)+s.old_text+backward.slice(s.new_offset_utf16+s.new_text.length);
    }
    add(sub.part+" complete bidirectional reconstruction",forward===now&&backward===old);
  }
  const providers=new Map(input.api.complete_project_sources.map(x=>[x.module,x]));
  for(const p of providers.values()){
    const c=core.get(p.module);
    add(p.module+" complete supplier joins accepted927",idEq(hash.id(p.text),p.identity)&&!!c&&c.source_sha256===p.identity.sha256&&eq(c.imports,p.current_core_pair.imports)&&c.object_sha256===p.current_core_pair.object_sha256);
  }
  for(const c of [...input.api.complete_generic_contracts,...input.api.complete_edge_contracts]){
    const p=providers.get(c.module);
    add(c.module+"."+c.name+" exact full contract",!!p&&idEq(p.identity,c.provider)&&p.text.slice(c.offset,c.offset+c.text.length)===c.text);
  }
  const acceptedTemplate=source(input.source_map.accepted_template_module),template=core.get(input.source_map.accepted_template_module);
  add("accepted Part01 exact reuse with zero new target credit",!!template&&hash.id(acceptedTemplate).sha256===template.source_sha256&&!targets.some(t=>t.module===input.source_map.accepted_template_module));
  add("unchanged original facade exact identity",idEq(hash.id(source(input.selection.unchanged_facade.module)),{bytes:input.selection.unchanged_facade.source_bytes,sha256:input.selection.unchanged_facade.source_sha256,git_blob:input.selection.unchanged_facade.source_git_blob}));
  add("all66 proof repairs partition exactly",typed===50&&empty===16&&completeSpans.length===66);
  return {schema:"p196-family01-root-independent-source-peer/v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"FAIL_NO_ADMISSION",checks,totals:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,targets:targets.length,bodies:totalBodies,changed_bodies:typed+empty,typed_children:typed,empty_full_applications:empty},sources:summaries,complete_reviewed_spans:completeSpans,complete_generic_contracts:input.api.complete_generic_contracts,complete_edge_contracts:input.api.complete_edge_contracts,standard_contracts_adopted:input.api.complete_standard_contracts,actions:{author_transformer_calls:0,predicate_calls:0,inverse_calls:0,transition_calls:0,native_calls:0,accepted_proof_replays:0},qualification:"Independent full literal proof-structure/inverse/API review. The unchanged standard declarations and accepted supplier proofs are adopted; actual new theorem verification remains pending."};
}