function verifySevenSixElevenSource(I,U,G,declarations,binderNames){
 const checks=[],check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),src=I.source.content,aud=I.audit.content,module=I.config.module;
 const sourceDeclarations=declarations(src),publics=sourceDeclarations.filter(d=>!d.private);
 const examples=[...aud.matchAll(/example([\s\S]*?):= by\n\s+exact ([^\n]+)\n/g)];
 check("source full bytes and hashes",Object.entries(pin(src)).every(([k,v])=>I.source[k]===v));
 check("audit full bytes and hashes",Object.entries(pin(aud)).every(([k,v])=>I.audit[k]===v));
 check("exact two direct imports",eq(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),I.config.direct_dependencies));
 check("audit imports only the current module",eq(aud.split("\n").filter(l=>l.startsWith("import ")),["import "+module]));
 for(const text of [src,aud])for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check((text===src?"source":"audit")+" option "+option,text.includes("set_option "+option));
 check("nineteen declarations and two public endpoints",sourceDeclarations.length===19&&publics.length===2);
 check("no forbidden proof escape",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\bsimp_all\b)/.test(src));
 check("fifteen credited literal private donors",I.donors.length===15);
 for(const [key,f] of Object.entries(I.donor_sources)){
  const p=pin(f.content);check("authenticated donor source "+key,p.git_blob===f.sha&&Object.entries(p).every(([k,v])=>f[k]===v));
 }
 for(const d of I.donors){
  const own=sourceDeclarations.find(x=>x.name===d.name),origin=declarations(I.donor_sources[d.source_key].content).find(x=>x.name===d.name);
  check("complete literal donor "+d.name,!!own&&!!origin&&own.private&&own.text===d.text&&origin.text===d.text&&Object.entries(pin(d.text)).every(([k,v])=>d[k]===v));
 }
 for(const [key,f] of Object.entries(I.acceptance_sources)){
  const a=JSON.parse(f.content),record=a.accepted.find(x=>x.module===f.selected_module),p=pin(f.content),d=I.donor_sources[key];
  check("saved original donor acceptance "+key,Object.entries(p).every(([k,v])=>f[k]===v)&&p.git_blob===f.sha&&a.checks_failed===0&&a.partition.accepted.includes(f.selected_module)&&!!record&&record.status==="STANDALONE_ACCEPTED_MODULE"&&record.source_sha256===d.sha256&&record.source_bytes===d.bytes&&record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 }
 check("pending FiveNine donor status explicit",I.donors.filter(d=>d.source_key==="five").length===4&&I.donors.filter(d=>d.source_key==="five").every(d=>d.status==="GENUINE_SOURCE_REVIEW_NATIVE_PENDING"));
 check("genuine FiveNine source peer kept",I.five_source_review.commit==="2d7fe76047af394e2286841cad9dfe350f43d996"&&I.five_source_review.git_blob==="2c665c5e7e9ea04218feb5519052602148eaa868");
 const gp=pin(I.global_source.content);
 check("actual accepted Global source bytes",gp.git_blob==="6fa560c3a352be635de2120f401c02814e53c0a3"&&gp.sha256==="e66e4e7a630bc1c04b75a97d46e5d2015cda7763109ef114f685743d0bd9a699"&&gp.bytes===3700);
 check("Global original accepted provenance",I.global_original_binding.expected.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"&&I.global_original_binding.original.run_id===51904099539&&I.global_original_binding.original.conclusion==="success"&&I.global_original_binding.source_member.git_blob===gp.git_blob);
 check("accepted public Global call on SAME predecessor",src.includes("(k-1) a L hprev hp0"));
 const names=["actual196_three_thirteen_impossible","actual196_seven_six_eleven_affine_incoming_profile"],args=[8,11];
 check("ordered full2 names",eq(publics.map(d=>d.name),names)&&examples.length===2);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},public_argument_counts:{}};
 for(let i=0;i<2;i++){
  const d=publics[i],ex=examples[i],fqn=module+"."+d.name,binders=binderNames(d.raw_type);
  check("exact source/audit raw type "+d.name,!!ex&&d.raw_type===ex[1]);
  check("exact full application "+d.name,!!ex&&ex[2]===fqn+" "+binders.join(" ")&&binders.length===args[i]);
  for(const [label,text] of [["source",src],["audit",aud]])check(label+" FQN print placement "+d.name,text.split("#print axioms "+fqn).length===2&&text.indexOf("#print axioms "+fqn)<text.lastIndexOf("\nend "));
  maps.full_public_types[fqn]=d.raw_type.trim();maps.full_expanded_types[fqn]=ex[1].trim();maps.raw_public_types[fqn]=d.raw_type;maps.raw_expanded_types[fqn]=ex[1];maps.public_argument_counts[fqn]=binders.length;
 }
 check("wildcard exclusion has no third-column premise",!publics[0].raw_type.includes("W 2")&&publics[0].raw_type.includes("(hk : 0 < k)")&&publics[0].raw_type.includes("(hW : 5 ≤ W)")&&publics[0].raw_type.trim().endsWith(": False"));
 const full=publics[1].raw_type;
 check("exact time width and bit premises",full.includes("(hk : 2 ≤ k)")&&full.includes("(hW : 5 ≤ W) (hb : b ≤ 1)")&&full.includes("11+5*b"));
 check("SAME predecessor and complete forward join",full.includes("Canonical (orbit 196 (k-1)) a L")&&full.includes("nextWidth (columnSum a L) L = W")&&full.includes("∀ i : Nat, i < W →"));
 check("selected prefix and low/high cut arrays",full.includes("[16,9,1+5*b]")&&full.includes("[0,1,1,0]")&&full.includes("[1,0,0,h]"));
 check("all small-width conclusions preserved",full.includes("6 ≤ W ∧ (b = 0 → 7 ≤ W)")&&full.includes("5 ≤ L")&&full.includes("(L = 5 → b = 1 ∧ h = 1)")&&full.includes("(L = 6 → h = 0)"));
 check("actual final high bit chosen",src.includes("carry (columnSum a L) (L-3),hh3"));
 check("only one new scalar diagnostic",I.scalar_diagnostic.assignments===152&&I.scalar_diagnostic.antecedents===4&&I.scalar_diagnostic.failures.length===0&&I.scalar_diagnostic.old_scalar_or_native_invocations===0);
 check("bounded ownership search recorded",I.occupancy.comments_inspected===141&&I.occupancy.exact_prefix_matches.length===0&&I.occupancy.named_searches.length===2&&I.occupancy.named_searches.every(x=>x.results.length===0));
 return{schema:"p196-three-thirteen-seven-six-author-static-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,...maps,source:pin(src),audit:pin(aud),donor_count:I.donors.length,new_scalar_assignments:152,native_acceptance:false,source_review_pending:true,original_endpoint_requests:0,binary_reads:0,native_invocations:0,ref_changes:0};
}
