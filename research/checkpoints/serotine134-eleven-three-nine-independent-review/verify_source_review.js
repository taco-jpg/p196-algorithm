function reviewElevenThreeNine(I,H,P) {
  const checks=[];
  const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=t=>t.replace(/\s+/g," ").trim();
  const pinOK=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
  const doc=n=>JSON.parse(I.documents[n].content);
  const imports=t=>[...t.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
  function balanced(t){
    const stack=[],pair={")":"(","]":"[","}":"{"};
    for(const x of t){if("([{".includes(x))stack.push(x);else if(")]}".includes(x)&&stack.pop()!==pair[x])return false;}
    return stack.length===0;
  }
  const source=I.source.content,audit=I.audit.content,ds=P.declarations(source),pub=ds.filter(x=>!x.private),ex=P.auditExamples(audit);
  const module="P196.Actual196NongrowthAdjacency.ElevenThreeNineIncomingProfile";
  const localName="actual196_eleven_three_nine_incoming_profile",endpoint=module+"."+localName;
  const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
  const api=doc("API_BINDINGS.json"),reuse=doc("REUSE_AND_DEPENDENCY_BINDINGS.json"),assembly=doc("SOURCE_ASSEMBLY.json");
  ck("paired source origin",I.source.commit===I.reviewed_commit&&I.audit.commit===I.reviewed_commit);
  ck("paired source exact identity",pinOK(source,I.source.pin));
  ck("paired audit exact identity",pinOK(audit,I.audit.pin));
  ck("source fixed published pin",H(source).sha256==="86324e6972523d34c6f97d238cdaab791b986f0e7a9fe077d5cd7474dbb74771"&&H(source).bytes===9027);
  ck("audit fixed published pin",H(audit).sha256==="c19405907cee44f43205e07fb9f2b8bb3db04e0e098077cc83fe9aa46b31219c"&&H(audit).bytes===1176);
  ck("only Foundation direct import",eq(imports(source),["P196.Foundations.LychrelDigitSums"]));
  ck("literal source namespace",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
  ck("one public endpoint",pub.length===1&&pub[0].name===localName);
  ck("eight literal private declarations",ds.filter(x=>x.private).length===8&&ds.length===9);
  ck("one literal audit example",ex.length===1);
  if(pub.length!==1||ex.length!==1)return {schema:"p196-independent-static-source-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
  const raw=pub[0].raw_type,type=raw.trim(),body=pub[0].body,nbody=norm(body);
  ck("exact public-audit raw interval",raw===ex[0].raw_type);
  ck("full public-audit trimmed interval",type===ex[0].raw_type.trim());
  ck("raw type bytes833",H(raw).bytes===833);
  ck("trimmed type bytes827",H(type).bytes===827);
  ck("public type delimiters balanced",balanced(raw));
  ck("audit type delimiters balanced",balanced(ex[0].raw_type));
  ck("all nine explicit callers exact",eq(P.explicitArguments(raw),args));
  ck("audit applies the public theorem to all callers",norm(ex[0].body)===endpoint+" "+args.join(" "));
  ck("source prints current endpoint axioms",source.includes("#print axioms "+localName));
  ck("audit prints current endpoint axioms",audit.includes("#print axioms "+endpoint));
  ck("literal audit imports only new module",eq(imports(audit),[module]));
  for(const field of ["raw_public_types","raw_expanded_types"])ck("API "+field,eq(api[field],{[endpoint]:raw}));
  for(const field of ["full_public_types","full_expanded_types"])ck("API "+field,eq(api[field],{[endpoint]:type}));
  ck("API full1 endpoint",api.full_type_count===1&&eq(api.endpoints,[endpoint]));
  ck("API exact argument order",eq(api.argument_order,{[endpoint]:args}));
  ck("API exact argument count",eq(api.explicit_argument_counts,{[endpoint]:9}));
  ck("API source pair unchanged",api.source.commit===I.reviewed_commit&&api.audit.commit===I.reviewed_commit);
  ck("API source metadata exact",pinOK(source,api.source)&&api.source.path===I.source.path);
  ck("API audit metadata exact",pinOK(audit,api.audit)&&api.audit.path===I.audit.path);
  ck("API raw type pin",pinOK(raw,api.raw_type_pin));
  ck("API trimmed type pin",pinOK(type,api.trimmed_type_pin));
  ck("API native and parsing pending",api.native_acceptance===false&&api.lean_parse_verified===false);
  ck("current clock premise exact",raw.includes("(hk : 0 < k)"));
  ck("supplied SAME canonical current row",raw.includes("(hcanon : Canonical (orbit 196 k) d W)"));
  ck("minimal supplied width4",raw.includes("(hW : 4 ≤ W)"));
  for(const [i,n]of [[0,11],[1,3],[2,9]])ck("current column "+i,raw.includes("(h"+i+" : columnSum d W "+i+" = "+n+")"));
  ck("no fourth or extra history caller",!raw.slice(0,raw.indexOf(" :\n")).includes("h3")&&eq(P.explicitArguments(raw),args));
  const retained=[
    "7 ≤ W ∧ ∃ r : Nat → Nat,",
    "Canonical (orbit 196 (k-1)) r W ∧",
    "Admissible W (columnSum r W) ∧",
    "carry (columnSum r W) W = 0 ∧",
    "nextWidth (columnSum r W) W = W ∧",
    "(∀ i : Nat, i < W → nextColumns (columnSum r W) W i = columnSum d W i) ∧",
    "[columnSum r W 0,columnSum r W 1,columnSum r W 2] = [5,11,14] ∧",
    "[carry (columnSum r W) 0,carry (columnSum r W) 1, carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,1,1] ∧",
    "[carry (columnSum r W) W,carry (columnSum r W) (W-1), carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,1,1,0]"
  ];
  retained.forEach((r,i)=>ck("public retained consequence "+i,norm(raw).includes(norm(r))));
  ck("one actual predecessor selection",(body.match(/\bactual_predecessor k W d hk hcanon hW5\b/g)||[]).length===1);
  ck("width5 proved before selecting predecessor",body.indexOf("have hW5")<body.indexOf("actual_predecessor k W"));
  ck("current width4 reflection instantiated at column1",nbody.includes("columnSum_symmetric d W 1 (by omega)")&&nbody.includes("have hi : W-1-1 = 2 := by omega")&&nbody.includes("rw [hi,h1,h2] at hs"));
  for(const [i,n]of [[0,11],[1,3],[2,9]])ck("full SAME join used for column "+i,nbody.includes("(hcols "+i+" (by omega)).trans h"+i));
  ck("carry exhaustive bit bound",nbody.includes("carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)")&&nbody.includes("by_cases hzero : carry (columnSum r L) L = 0"));
  ck("growing mode excluded through exact accepted helper",nbody.includes("growing_outer_at_most_ten (columnSum r L) L ha hg")&&nbody.includes("rw [ht0] at hsmall"));
  ck("nongrowing width equality derived from nextWidth",nbody.includes("have hwidth : L = W := by simpa only [nextWidth,if_pos hng] using hstep"));
  ck("first NgCell specialization retains exact carry terms",nbody.includes("ng_cell (columnSum r L) L 0 0 0 11 ha (by omega) hng hl0 hh0 ht0"));
  ck("second NgCell specialization retains exact carry terms",nbody.includes("ng_cell (columnSum r L) L 1 0 1 3 ha (by omega) hng hl1 hh1 ht1"));
  ck("third NgCell specialization retains exact carry terms",nbody.includes("ng_cell (columnSum r L) L 2 1 1 9 ha (by omega) hng hl2 hh2 ht2"));
  for(const x of ["change columnSum r L 1 = 11 at hp1","change carry (columnSum r L) (L-2) = 1 at hh2","change columnSum r L 2 = 14 at hp2","change carry (columnSum r L) (L-3) = 0 at hh3"])ck("definitional specialization "+x,nbody.includes(x));
  ck("width5 exact carry2 contradiction",nbody.includes("have hsame : carry (columnSum r L) 2 = 0 := by simpa only [hL5,Nat.reduceSub] using hh3")&&nbody.includes("have hl2n : carry (columnSum r L) 2 = 1 := hl2")&&nbody.includes("hl2n.symm.trans hsame"));
  ck("width6 exact carry3 contradiction",nbody.includes("have hsame : carry (columnSum r L) 3 = 0 := by simpa only [hL6,Nat.reduceSub] using hh3")&&nbody.includes("have hl3n : carry (columnSum r L) 3 = 1 := hl3")&&nbody.includes("hl3n.symm.trans hsame"));
  ck("two explicit impossible equality eliminations",(body.match(/have hbad : \(1 : Nat\) = 0/g)||[]).length===2&&(body.match(/cases hbad/g)||[]).length===2);
  ck("width7 after both exclusions",body.indexOf("have hW7")>body.indexOf("have hnot6")&&body.includes("have hW7 : 7 ≤ W := by omega"));
  for(const field of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])ck("complete final width transport "+field,(body.match(new RegExp("simpa only \\[hwidth\\] using "+field+"\\b","g"))||[]).length===1);
  ck("public proof does not substitute canonical rows or width",!/\bsubst\b/.test(body));
  ck("no current proof diagnostics or automation bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source)&&!/\b(linter|warningAsError|trace\.)/.test(source));
  ck("strict source settings retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  ck("bounded resource options explicit",source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000"));
  ck("all eight donor names exact",eq(reuse.donor_declarations.map(x=>x.name),ds.filter(x=>x.private).map(x=>x.name)));
  for(const d of reuse.donor_declarations){
    const current=ds.find(x=>x.name===d.name),donor=I.donors.find(x=>x.key===d.key),old=P.declarations(donor.source.content).find(x=>x.name===d.name);
    ck("literal accepted donor "+d.name,!!old&&current.whole===old.whole);
    ck("documentary body exact "+d.name,current.whole===d.body);
    ck("body pin exact "+d.name,pinOK(current.whole,d.body_pin));
    ck("donor source pin "+d.name,pinOK(donor.source.content,d.source_origin));
  }
  ck("complete source assembly exact",assembly.preamble+assembly.private_blocks.map(x=>x.text).join("")+assembly.public_header+assembly.public_proof+assembly.postamble===source);
  ck("complete literal audit assembly exact",assembly.audit_text===audit);
  ck("assembly source pin",pinOK(source,assembly.full_source_pin));
  ck("assembly audit pin",pinOK(audit,assembly.full_audit_pin));
  for(const d of I.donors){
    ck(d.key+" full donor source exact",pinOK(d.source.content,d.source.pin));
    ck(d.key+" full genuine source peer exact",pinOK(d.peer.content,d.peer.pin));
    const peer=JSON.parse(d.peer.content),r=d.accepted;
    ck(d.key+" genuine peer binds exact source digest",peer.source?.sha256===d.source.pin.sha256);
    ck(d.key+" native accepted exact module",r.module===d.module&&r.status==="STANDALONE_ACCEPTED_MODULE");
    ck(d.key+" accepted exact source bytes",r.source_bytes===d.source.pin.bytes&&r.source_sha256===d.source.pin.sha256);
    ck(d.key+" three accepted stages",r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS"));
    ck(d.key+" accepted full public API present",r.explicit_imported_types===r.endpoints.length&&r.endpoints.length>0);
    ck(d.key+" only standard observed native axioms",Object.values(r.observed_axioms).every(xs=>eq([...xs].sort(),["Classical.choice","Quot.sound","propext"].sort())));
    ck(d.key+" no accepted proof execution inferred",r.old_module_builds===0&&r.old_module_replays===0);
  }
  for(const [key,r,run,passed]of [["four",I.accepted_four_receipt,52032726183,429],["main",I.accepted_main_receipt,52038479045,327]]){
    const a=JSON.parse(r.content);
    ck(key+" saved acceptance text pin",pinOK(r.content,r.pin));
    ck(key+" exact saved original identity",a.identity.run_id===run&&a.identity.run_attempt===1);
    ck(key+" saved acceptance transcript valid",a.transcript_valid===true&&a.checks_passed===passed&&a.checks_failed===0);
    ck(key+" accepted complete cohort",a.full_cohort_native_acceptance===true);
  }
  ck("historical main pending status remains explicit",reuse.pending_generic_donor.native_pending===true&&doc("SOURCE_STATUS.json").source_reviewed_native_pending_donors===1);
  ck("current main acceptance independently added",I.donors.find(x=>x.key==="main").current_status==="STANDALONE_ACCEPTED_MODULE"&&I.accepted_main_receipt.commit==="eefe07e6ab34c097d440bbf875cad86a4a5f7ec1");
  for(const [name,d]of Object.entries(I.documents)){
    ck("full author file identity "+name,pinOK(d.content,d.pin)&&d.pin.git_blob===d.metadata.sha&&d.pin.bytes===d.metadata.size);
  }
  const p=I.publication;
  ck("pair metadata actual SHA",p.pair_metadata.sha===I.reviewed_commit);
  ck("actual source publication single parent",p.pair_metadata.parents.length===1&&p.pair_metadata.parents[0].sha==="8d249aaa5cab614ed2da5ce180d6692ed4c33f2a");
  ck("actual binding sole pair parent",eq(p.binding_metadata.parents.map(x=>x.sha),[I.reviewed_commit]));
  ck("actual final sole binding parent",eq(p.final_metadata.parents.map(x=>x.sha),[I.author_binding]));
  ck("same exact source subtree across three commits",p.pair_packet_tree.tree.find(x=>x.path==="sources").sha===p.binding_packet_tree.tree.find(x=>x.path==="sources").sha&&p.binding_packet_tree.tree.find(x=>x.path==="sources").sha===p.final_packet_tree.tree.find(x=>x.path==="sources").sha);
  for(const [name,pin]of [["ElevenThreeNineIncomingProfile.lean.txt",I.source.pin],["ImportedAudit.lean.txt",I.audit.pin]]){
    const e=p.source_tree.tree.find(x=>x.path===name);
    ck("actual source tree binds "+name,e?.sha===pin.git_blob&&e?.size===pin.bytes);
  }
  ck("eight documentary binding paths only",p.pair_binding_delta.files.length===8&&p.pair_binding_delta.files.every(x=>x.filename.startsWith(I.prefix+"/")&&!x.filename.includes("/sources/")));
  ck("actual final receipt-only subtree delta",p.final_tree_delta.length===1&&p.final_tree_delta[0].path==="PUBLICATION_READBACK.json"&&p.final_tree_delta[0].before===null);
  ck("all current operations zero",Object.values(I.operations).every(x=>x===0));
  const status=doc("SOURCE_STATUS.json");
  ck("author current candidate native pending",status.native_acceptance===false&&status.lean_parse_verified===false);
  ck("author scalar and proof reexecution zero",status.new_scalar_proofs===0&&status.new_scalar_censuses===0&&status.proof_or_scalar_reexecution===0);
  ck("author125 and publication33 attributed only",doc("AUTHOR_CHECKS.json").checks_passed===125&&doc("AUTHOR_CHECKS.json").checks_failed===0&&doc("PUBLICATION_CHECKS.json").checks_passed===33&&doc("PUBLICATION_CHECKS.json").checks_failed===0);
  ck("Foundation full cached source pin",pinOK(I.foundation.content,I.foundation.pin));
  ck("Foundation public symmetry API present",I.foundation.content.includes("theorem columnSum_symmetric"));
  const blockers=checks.filter(x=>!x.pass);
  return {schema:"p196-independent-static-source-checks-v1",status:blockers.length?"BLOCKED":"SOURCE_API_STATIC_PASS_NATIVE_PENDING",reviewed_commit:I.reviewed_commit,module,endpoints:[endpoint],checks,checks_passed:checks.length-blockers.length,checks_failed:blockers.length,blockers,full_type_count:1,explicit_argument_counts:{[endpoint]:9},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:ex[0].raw_type},full_public_types:{[endpoint]:type},full_expanded_types:{[endpoint]:ex[0].raw_type.trim()},argument_order:{[endpoint]:args},native_acceptance:false,lean_parse_verified:false,scalar_diagnostics:0,accepted_proof_execution:0};
}

