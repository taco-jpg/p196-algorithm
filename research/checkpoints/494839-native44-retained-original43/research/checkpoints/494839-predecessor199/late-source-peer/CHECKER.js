function checkLatePrefix(B) {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=B.sources.find(x=>x.key==="subject"),src=S.text;
 const own=n=>B.api.own.find(x=>x.name===n);
 for(const s of B.sources){ck("source.pin."+s.key,eq(H.pin(s.text),s.pin));ck("source.imports."+s.key,eq([...s.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),s.imports));}
 for(const [group,rs] of [["canonical",[...B.api.own,...B.api.called]],["author",[...B.author.own,...B.author.called]]]){
  for(const r of rs){
   const s=B.sources.find(x=>x.module===r.module),id=group+"."+r.module+"."+r.name;
   ck(id+".source",!!s&&eq(s.pin,r.source));
   ck(id+".reconstruct",r.type+r.separator+r.body===r.full);
   for(const f of ["full","type","body"])ck(id+"."+f+"_pin",eq(H.pin(r[f]),r[f+"_pin"]));
   const a=H.utf8(s.text),b=H.utf8(r.full);
   ck(id+".utf8_interval",r.end_byte-r.start_byte===b.length&&b.every((x,i)=>a[r.start_byte+i]===x));
   if(group==="author"){
    const independent=s.declarations.find(d=>d.name===r.name);
    ck(id+".independent_full",independent?.full===r.full);
    ck(id+".independent_type",independent?.type===r.type || (r.kind==="structure" && independent?.type+independent?.separator===r.type+r.separator && independent?.body===r.body));
    ck(id+".independent_body",independent?.body===r.body);
    ck(id+".independent_name",independent?.qualified_name===r.qualified_name&&independent?.private===r.private);
   }
  }
 }
 ck("author.records.79",B.author.own.length===6&&B.author.called.length===73);
 for(const r of B.author.source_map){
  const s=B.sources.find(x=>x.module===r.module);
  ck("author.map."+r.module,!!s&&r.git_blob===s.pin.git_blob&&r.bytes===s.pin.bytes&&r.sha256===s.pin.sha256);
 }
 ck("subject.direct_import",eq(S.imports,["P196.W20ScalarT240.ActualPrefixForward"]));
 ck("subject.namespace",src.includes("namespace W20ScalarT240.LatePrefixTransport"));
 ck("subject.no_proof_escape",!/\bsorry\b|\badmit\b|\baxiom\b|native_decide|run_tac|unsafe\s+def/.test(src));
 ck("subject.prints",eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),["caps_late_partial_edge","caps_late_guarded_forward_mem","caps_late_head_guard"]));
 const early=B.api.called.find(x=>x.module.endsWith("PrefixWindowCaps")&&x.name==="shifted_checker");
 ck("shifted_checker.reuses_exact_tokens",own("shifted_checker").full.replace(/\s/g,"")===early.full.replace(/\s/g,""));
 for(const n of ["caps_late_partial_edge","caps_late_guarded_forward_mem"]){
  const t=own(n).type;
  ck(n+".phase_range",t.includes("(hs0 : 53≤s) (hs1 : s≤78)"));
  ck(n+".width_range",t.includes("(hk0 : 0<k) (hkw : k≤width)"));
  ck(n+".same_caps",t.includes("(hc : capsB width rows=true)"));
  ck(n+".bases",t.includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
 }
 const fragments={
  "actual_edge":"List.all_eq_true.mp hh.2 (b+s) (List.mem_range.mpr ht)",
  "physical_edge":"edge_partial_prefix width (b+s) (rows.getD (b+s) [])\n    (rows.getD ((b+s+1)%240) []) k he ht hk0 hkw",
  "no_wrap":"have hn : (b+s+1)%240=b+(s+1) := by omega",
  "advance":"have ha : advance (b+s)=advance s := by simp only [advance,hmod]",
  "same_inlet":"(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2",
  "natural_depth":"((rows.getD (b+(s+1)) []).take (k-advance s))",
  "actual_bit":"let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩",
  "same_edge":"have hf := partial_edge_forward s _ _ inward he",
  "same_source":"(List.all_eq_true.mp (hstep c) _ hsrc)",
  "same_target":"rw [hf.2] at he hguard ⊢",
  "both_conditions":"exact certificate he hguard",
  "actual_head":"have hd := caps_head_domain width rows hc (b+s) (by omega)",
  "head_only":"decide (headDigit q∈headDomain s)",
  "offset80":"have h80 : (b+s)%80=s%80 := by omega",
  "offset8":"have h8 : (b+s)%8=s%8 := by omega",
  "offset_cut":"have hcut : cut (b+s)%20=cut s%20 := by\n    unfold cut\n    omega",
  "no_row_period":"simp only [headDomain,h80,leftRow,h8,hcut]",
  "head_take":"cases (rows.getD (b+s) []) <;> rfl"};
 for(const [k,v]of Object.entries(fragments))ck("proof."+k,src.includes(v),v);
 const t=own("caps_late_guarded_forward_mem").type;
 ck("certificate.Fin2",t.includes("(hstep : ∀ c : Fin 2,"));
 ck("certificate.full_edge",t.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →"));
 ck("certificate.target_guard",t.includes("guard ((partialRaw s q c.val).drop (advance s))=true →"));
 ck("certificate.actual_guard",t.includes("(hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s))=true)"));
 ck("head.range",own("caps_late_head_guard").type.includes("(hs0 : 54≤s) (hs1 : s≤79)"));
 ck("head.positive",own("caps_late_head_guard").type.includes("(k : Nat) (hk0 : 0<k)"));
 const reached=new Set(),stack=["P196.W20ScalarT240.ActualPrefixForward"];
 while(stack.length){const n=stack.pop();if(n==="Std"||reached.has(n))continue;reached.add(n);for(const d of B.graph[n]||[])stack.push(d);}
 ck("closure.24",reached.size===24);
 for(const n of ["Spec","ExceptionalPrefix","PrefixPhysical","PrefixTransport","HeadDomains","OuterHead"])ck("visible."+n,reached.has("P196.W20ScalarT240."+n));
 for(const s of B.sources.filter(x=>x.key!=="subject"&&x.key!=="window"))ck("import.header."+s.key,eq(s.imports,B.graph[s.module]));
 ck("qualification.forward",B.qualified.original_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&!B.qualified.official_acceptance&&!B.qualified.canonical_acceptance);
 ck("qualification.no_raw_adoption",B.qualified.raw_decode_and_identity_verification==="REQUIRED_BEFORE_INSTALL");
 return {schema:"p196-late-prefix-independent-comparison-v1",status:checks.every(x=>x.pass)?"STATIC_PASS_SOURCE_ONLY":"STATIC_FAILURE",subject:S.pin,author_api:B.author_pin,checks,
 counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass).length,whole_sources:B.sources.length,own:6,author_called:73,focused_called_or_comparison:25,public_prints:3,retained_import_nodes:reached.size},
 canonical_api:B.api,author_api_records:B.author,imports:B.graph,qualified_forward:B.qualified,
 invocations:{host:0,query:0,predicate:0,Lean:0,fixture:0,controller:0,original_object:0}};
}
