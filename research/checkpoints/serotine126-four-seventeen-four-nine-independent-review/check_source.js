function checkFourSeventeenFourNine(I,H) {
  const checks=[];const add=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinOK=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
  const compact=s=>s.replace(/\s+/g," ").trim();
  const ids=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_4","ng_0_0_17","ng_0_1_4","growing_head_four","growing_four_seventeen_impossible","ng_zero_one_nine"];
  const module="P196.Actual196NongrowthAdjacency.FourSeventeenFourNineIncomingProfile";
  const name="actual196_four_seventeen_four_nine_incoming_profile",fqn=module+"."+name;
  function declarations(s){
    const ms=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_']+)\b/gm)];
    return ms.map((m,i)=>{
      let end=i+1<ms.length?ms[i+1].index:s.length;
      const footer=s.indexOf("\n#print axioms",m.index);if(footer>=0&&footer<end)end=footer;
      const whole=s.slice(m.index,end).trimEnd(),as=whole.indexOf(":=");
      return {name:m[3],private:!!m[1],kind:m[2],start:m.index,whole,raw_type:whole.slice(m[0].length,as),body:whole.slice(as+2),prefix:m[0]};
    });
  }
  function balanced(s){
    const stack=[],close={")":"(","]":"[","}":"{"};let ok=true;
    for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)&&stack.pop()!==close[ch]){ok=false;break;}}
    return ok&&stack.length===0;
  }
  function argumentNames(raw){
    const groups=[];let depth=0,start=-1;
    for(let i=0;i<raw.length;i++){
      const ch=raw[i];
      if(ch==="("){if(depth===0)start=i+1;depth++;}
      else if(ch===")"){depth--;if(depth===0)groups.push(raw.slice(start,i));}
      else if(ch===":"&&depth===0)break;
    }
    return groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/).filter(Boolean));
  }
  const source=I.source,audit=I.audit,ds=declarations(source),pub=ds.find(d=>d.name===name);
  const ai=audit.indexOf("\nexample"),astart=ai+"\nexample".length,aend=audit.indexOf(":=",astart);
  const ar=audit.slice(astart,aend),raw=pub?.raw_type,type=raw?.trim(),body=pub?.body.replace(/^\s*by\b/,"")||"";
  const args=argumentNames(raw||"");
  add("complete current source pin",pinOK(source,I.identity.source));
  add("complete current audit pin",pinOK(audit,I.identity.audit));
  add("actual paired source origin",I.pair_metadata.sha===I.identity.pair&&I.pair_path_entries.length===2);
  add("both source paths at actual pair",I.pair_path_entries.every(e=>e.sha===(e.path.endsWith("ImportedAudit.lean.txt")?I.identity.audit.git_blob:I.identity.source.git_blob)));
  add("one Foundation import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  add("audit sole current-module import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  add("complete namespace",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
  add("strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
  add("audit explicit options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
  add("fourteen actual declarations",ds.length===14);
  add("thirteen exact private names",eq(ds.filter(d=>d.private).map(d=>d.name),ids));
  add("sole public endpoint",eq(ds.filter(d=>!d.private).map(d=>d.name),[name]));
  add("one literal audit example",[...audit.matchAll(/^example\b/gm)].length===1);
  add("source simple axiom command resolves in namespace",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]));
  add("audit full axiom command",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]));
  add("no proof placeholder or extra axiom",!/\b(sorry|admit|axiom|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  for(const d of ds)add("balanced declaration header "+d.name,balanced(d.raw_type));
  add("balanced full audit type",balanced(ar));
  add("raw public and audit type identity",raw===ar);
  add("full raw1321 trim1315",H(raw).bytes===1321&&H(type).bytes===1315);
  add("eleven literal caller names",eq(args,["k","W","z","d","hk","hcanon","hW","hz","h0","h1","h2"]));
  add("complete ordered audit application",compact(audit.slice(aend+2,audit.indexOf("\n#print axioms",aend)))==="by exact "+fqn+" "+args.join(" "));
  add("no fourth current-column caller",!raw.includes("columnSum d W 3")&&!args.includes("h3"));
  for(const field of ["full_public_types","full_expanded_types"])add("actual API "+field,I.api[field]?.[fqn]===type);
  for(const field of ["raw_public_types","raw_expanded_types"])add("actual API "+field,I.api[field]?.[fqn]===raw);
  add("API caller count and order",I.api.explicit_argument_counts[fqn]===11&&eq(I.api.argument_order[fqn],args));
  add("API raw full digest",pinOK(raw,I.api.raw_public_type_pins[fqn]));
  add("API trimmed full digest",pinOK(type,I.api.public_type_pins[fqn]));
  for(const role of ["source","audit"])add("API paired origin "+role,I.api[role].commit===I.identity.pair&&pinOK(I[role],I.api[role]));
  add("API equality flags",I.api.full_expanded_audit_matches_public_type_byte_for_byte&&I.api.raw_public_and_audit_byte_identical);
  add("API import and pending status",eq(I.api.direct_imports,["P196.Foundations.LychrelDigitSums"])&&I.api.native_acceptance===false&&I.api.lean_parse_verified===false);
  add("author source and audit are current whole texts",I.author_inputs.source.content===source&&I.author_inputs.audit.content===audit);
  add("author raw type and proof match actual",I.author_inputs.public_type===raw&&I.author_inputs.public_body.trim()===body.trim());
  add("source assembly whole identity",I.assembly.segments.map(s=>s.text).join("")===source&&I.assembly.exact===true);
  for(const s of I.assembly.segments)add("assembly segment "+s.index,pinOK(s.text,s.pin));
  add("thirteen documented donors",I.reuse.private_donor_count===13&&I.reuse.donors.length===13);
  for(const d of I.reuse.donors){
    const cur=ds.find(x=>x.name===d.name),origin=I.donor_sources.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);
    const old=origin&&declarations(origin.content).find(x=>x.name===d.name);
    const originPin=d.origin.source_pin||d.origin;
    add("current literal donor "+d.name,!!cur&&cur.private&&cur.whole===d.whole.trimEnd()&&pinOK(d.whole,d.pin));
    add("exact authenticated donor source "+d.name,!!origin&&pinOK(origin.content,originPin));
    add("donor begins at exact declaration "+d.name,!!old&&origin.content.startsWith(d.whole,old.start));
    const remainder=old?old.whole.slice(d.whole.trimEnd().length).trim():"MISSING";
    add("no extra donor proof tokens "+d.name,remainder===""||(d.name==="growing_four_seventeen_impossible"&&remainder===d.following_declaration_comment.trim()&&/^\/--[\s\S]*-\/$/.test(remainder)));
  }
  add("exact current and both donor NgCell definitions",I.donor_sources.every(s=>declarations(s.content).find(x=>x.name==="NgCell").whole===ds.find(x=>x.name==="NgCell").whole));
  add("actual external source and receipt full reads",I.external_readbacks.length===4&&I.external_readbacks.every(x=>x.complete_text_equal));
  add("actual external text paths are bound",I.external_path_bindings.length===4&&I.external_path_bindings.every(x=>x.entry.type==="blob"));
  for(const r of I.accepted_receipts){
    const saved=JSON.parse(r.content),record=saved[r.record_field].find(x=>x.module===r.module),src=I.donor_sources.find(x=>x.commit===r.source.commit);
    add("saved acceptance text pin "+r.module,pinOK(r.content,r.pin));
    add("actual accepted module record "+r.module,eq(record,r.record));
    add("accepted source full identity "+r.module,record.source_bytes===src.pin.bytes&&record.source_sha256===src.pin.sha256);
    add("accepted status "+r.module,record.status==="STANDALONE_ACCEPTED_MODULE");
    add("three saved accepted stages "+r.module,record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS")&&record.stage_receipts.map(x=>x.name.split("-").at(-1)).join(",")==="compile,replay,audit");
    add("saved object metadata only "+r.module,record.object.bytes>0&&/^[a-f0-9]{64}$/.test(record.object.sha256));
    add("accepted observed axioms allowed "+r.module,Object.values(record.observed_axioms).every(a=>eq([...a].sort(),["Classical.choice","Quot.sound","propext"].sort())));
    add("paired, packet, activation provenance distinct "+r.module,r.source.commit!==record.source_commit&&record.original_source_packet_commit!==record.source_commit);
  }
  for(const oldInterface of I.interface_inspection.interfaces){
    const src=I.donor_sources.find(x=>x.commit===oldInterface.commit),decl=declarations(src.content);
    for(const e of oldInterface.declarations){
      const actual=decl.find(x=>x.name===e.name);
      add("actual older public type "+e.name,actual?.raw_type===e.raw_type);
      add("actual older caller map "+e.name,eq(argumentNames(actual.raw_type),e.arguments));
      add("older public proof not copied "+e.name,!source.includes(actual.body.trim()));
    }
  }
  const oldFour=I.interface_inspection.interfaces[0].declarations;
  add("both old public APIs need their fourth premise",oldFour.length===2&&oldFour.every(x=>x.arguments.includes("h3")&&x.raw_type.includes("9+5*b")));
  add("documentary gap explicit",I.interface_inspection.unjustified_fourth_premise_added===false&&I.interface_inspection.coverage_correction.actual_finding.includes("fourth"));
  for(const g of I.api.caller_guards)add("retained public guard "+g,raw.includes(g));
  const snippets=[
    ["width-four current reflection","columnSum_symmetric d W 1 (by omega)"],
    ["width-four arithmetic overlap","rw [hi,h1,h2] at hs"],
    ["single actual canonical selection","actual_predecessor k W d hk hcanon hW5"],
    ["same output zero","(hcols 0 (by omega)).trans h0"],
    ["same output one","(hcols 1 (by omega)).trans h1"],
    ["same output two","(hcols 2 (by omega)).trans h2"],
    ["both growth possibilities examined","by_cases hzero : carry (columnSum r L) L = 0"],
    ["exact accepted growing exclusion","growing_four_seventeen_impossible (columnSum r L) L ha hL hg ht0 ht1"],
    ["nongrowth gives same width","simpa only [nextWidth,if_pos hng] using hstep"],
    ["same first accepted cell","ng_cell (columnSum r L) L 0 0 0 4 ha (by omega) hng hl0 hh0 ht0"],
    ["same second accepted cell","ng_cell (columnSum r L) L 1 0 0 17 ha (by omega) hng hl1 hh1 ht1"],
    ["same third accepted cell","ng_cell (columnSum r L) L 2 0 1 (4+5*z) ha (by omega) hng hl2 hh2 ht2"],
    ["both z alternatives","rcases hzCases with hz0 | hz1"],
    ["third-four exact supplier","obtain ⟨hp2,hl3,hh3⟩ := ng_0_1_4"],
    ["third-nine exact supplier","obtain ⟨hp2,hh3⟩ := ng_zero_one_nine"],
    ["a names the same actual carry","let a : Nat := carry (columnSum r L) 3"],
    ["a actual bit bound","have ha1 : a ≤ 1 := carry_bounded (columnSum r L) L ha.2.2.1 3 (by omega)"],
    ["z0 W6 typed contradiction","have hfalse : (0 : Nat) = 1 := hbad.symm.trans hl3"],
    ["z1 W5 typed contradiction","have hfalse : (0 : Nat) = 1 := hl2.symm.trans hbad"],
    ["z1 W6 same actual cut","have hW6cut : W = 6 → a = 1 := by"],
    ["z0 exact constructor","refine Or.inl ⟨hz0,hnot6,?_,?_,?_⟩"],
    ["z1 exact constructor","refine Or.inr ⟨hz1,hW6,a,ha1,hW6cut,?_,?_,?_⟩"]
  ];
  for(const [label,s]of snippets)add(label,body.includes(s));
  add("exactly one actual selection",body.split("actual_predecessor k W d hk hcanon hW5").length===2);
  add("new composition avoids width substitution",!/\bsubst\b/.test(body));
  add("both explicit false eliminations",body.split("cases hfalse").length===3);
  for(const t of ["hprev","ha","hng","hstep","hcols"])add("common exact width transport "+t,body.split("simpa only [hwidth] using "+t+"\n").length===2);
  for(const t of ["hprefix","hlow","hhigh"])add("both branch exact width transports "+t,body.split("simpa only [hwidth] using "+t).length===3);
  for(const t of ["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i"])add("SAME common conclusion "+t,raw.includes(t));
  const z0=raw.slice(raw.indexOf("((z = 0"),raw.indexOf("(z = 1"));
  const z1=raw.slice(raw.indexOf("(z = 1"));
  add("z0 exact prefix and all cuts",["[2,8,12]","[0,0,0,1]","[0,0,1,0]"].every(x=>z0.includes(x)));
  add("z0 excludes six and preserves five",z0.includes("W ≠ 6")&&!z0.includes("6 ≤ W")&&!z0.includes("W ≠ 5"));
  add("z1 wrap and all cuts",["[2,8,9+5*a]","[0,0,0,a]","[0,0,1,1]"].every(x=>z1.includes(x)));
  add("z1 exact width and bit correlation",z1.includes("6 ≤ W")&&z1.includes("a ≤ 1")&&z1.includes("(W = 6 → a = 1)"));
  add("new statement is a necessary cover",raw.includes("5 ≤ W ∧ ∃ r")&&!raw.includes(": False"));
  add("no new scalar or public-proof reuse",I.reuse.new_scalar_proofs===0&&I.reuse.new_scalar_diagnostics===0&&I.reuse.public_proof_copy_count===0);
  add("author static result is attributed only",I.author_checks.passed===131&&I.author_checks.failed===0&&I.author_checks.native_acceptance===false);
  add("author prior failed schema checks preserved",I.author_correction.original_result.passed===120&&I.author_correction.original_result.failed===11&&I.author_correction.source_changed===false&&I.author_correction.audit_changed===false&&I.author_correction.input_changed===false);
  add("author schema adapter exact",I.author_correction.before==="pin(src.content,d.origin)"&&I.author_correction.after==="pin(src.content,d.origin.source_pin??d.origin)"&&I.author_correction.inverse_exact===true);
  add("whole current author checker preserved",I.author_correction.after_checker===I.author_checker);
  add("no author runtime operations",Object.values(I.author_inputs.operation_counts).every(x=>x===0)&&I.author_inputs.native_acceptance===false&&I.author_inputs.lean_parse_verified===false);
  add("author documentation is child of pair",I.docs_metadata.parents.length===1&&I.docs_metadata.parents[0].sha===I.identity.pair);
  add("author receipt is sole child of docs",I.final_metadata.parents.length===1&&I.final_metadata.parents[0].sha===I.identity.docs);
  add("all source/doc/receipt paths unchanged",I.publication_deltas.all_exact&&I.publication_deltas.source_count===2&&I.publication_deltas.document_additions===18&&I.publication_deltas.receipt_additions===1);
  add("nineteen complete author-document reads",I.doc_readbacks.length===19&&I.doc_readbacks.every(x=>x.complete_read));
  for(const x of I.external_metadata){
    const b=I.external_path_bindings.find(q=>q.role===x.role);
    add("external immutable commit root "+x.role,x.metadata.sha===x.expected_commit&&b.commit===x.expected_commit&&b.chain[0].tree===x.metadata.tree.sha);
    add("external complete path steps "+x.role,b.chain.every((s,j)=>j+1===b.chain.length||s.entry.type==="tree"&&s.entry.sha===b.chain[j+1].tree));
  }
  for(const role of ["pair","docs","final"]){
    const b=I.current_directory_bindings[role],m=I[role+"_metadata"];
    add("current directory root "+role,b.commit===m.sha&&b.chain[0].tree===m.tree.sha&&b.chain.at(-1).entry.sha===b.entry.sha);
  }
  return {
    schema:"p196-r126-four-seventeen-four-nine-static-review-v1",
    checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,
    checks,failed_checks:checks.filter(x=>x.status==="FAIL"),
    api:{module,endpoint:fqn,raw_public_type:raw,raw_audit_type:ar,full_public_type:type,full_audit_type:ar.trim(),argument_names:args,argument_count:args.length,raw_pin:H(raw),trimmed_pin:H(type),public_proof_pin:H(pub.body),source_axiom_command:name,audit_axiom_command:fqn,imports:["P196.Foundations.LychrelDigitSums"]},
    declarations:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,header_pin:H(d.raw_type),whole_pin:H(d.whole)})),
    operations:{native:0,parser:0,scalar_census:0,accepted_proof_reexecution:0,original:0,binary:0,intake:0,validator:0,ref:0}
  };
}
