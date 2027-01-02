function checkThreeCertificateEmission(I,H) {
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);};
 for(const[k,w]of Object.entries(I))if(w?.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 const S=I.source.raw,D=I.driver.raw,C=JSON.parse(I.certificate.raw),E=JSON.parse(I.evidence.raw),W=JSON.parse(I.WORK.raw),M=JSON.parse(I.data_check.raw);
 const ds=H.contractDeclarations(S),old=H.contractDeclarations(I.four_donor.raw),get=n=>ds.find(d=>d.name===n),prior=n=>old.find(d=>d.name===n);
 const pub=ds.filter(d=>!d.private),examples=[...D.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*@([A-Za-z0-9_.]+)/gm)];
 const ns="P196.OriginalMotifScalarSpacedThreeCertificate",norm=s=>s.replace(/\s/g,""),body=d=>d.full_declaration.slice(d.full_declaration.indexOf(" := by"));
 eq("source.imports",[...S.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.OriginalMotifScalarSpacedThreeLanguage"]);
 eq("source.namespace",S.match(/^namespace\s+(\S+)/m)[1],ns);
 eq("source.declarations",ds.length,209);eq("source.public",pub.length,10);eq("driver.examples",examples.length,10);
 eq("source.audits",[...S.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),pub.map(d=>d.name));
 eq("driver.audits",[...D.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),pub.map(d=>ns+"."+d.name));
 eq("source.no_admission",/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(S)),false);
 eq("source.no_evaluation",/^#eval\b/m.test(H.maskLean(S)),false);
 eq("work.source",W.subject.source,I.source.pin);eq("work.driver",W.subject.driver,I.driver.pin);
 eq("work.full_source",W.full_source_utf8,S);eq("work.full_driver",W.full_driver_utf8,D);
 eq("work.certificate",W.exact_finite_certificate,I.certificate.pin);eq("work.evidence",W.exact_computational_evidence,I.evidence.pin);
 eq("local.source",C.source,I.local_source.pin);eq("local.driver",E.driver,I.local_driver.pin);
 eq("evidence.certificate",E.certificate,I.certificate.pin);eq("evidence.local_source",E.source,I.local_source.pin);
 eq("certificate.letters",C.letters.length,96);eq("certificate.pairs",C.previous_pairs.length,768);eq("certificate.ranks",C.rank.length,9600);
 eq("literal.ports",get("ports").full_declaration,"def ports : List Nat := ["+C.letters.join(",")+"]");
 const prevRows=[],rankRows=[];
 for(let i=0;i<C.letters.length;i++){
  const s=C.letters[i],pr="  | "+s+" => ["+C.previous_pairs.filter(p=>p[0]===s).map(p=>p[1]).join(",")+"]",rr="  | "+s+" => ["+C.rank.slice(i*100,(i+1)*100).join(",")+"]";
  prevRows.push(pr);rankRows.push(rr);
  eq("literal.previous_row."+s,get("previousPorts").full_declaration.split("\n").filter(l=>l.startsWith("  | "+s+" =>")), [pr]);
  eq("literal.rank_row."+s,get("rankRow").full_declaration.split("\n").filter(l=>l.startsWith("  | "+s+" =>")), [rr]);
  eq("ordinary_decide.rank."+s,get("rank_"+s).full_declaration,"private theorem rank_"+s+" : RankOK "+s+" := by unfold RankOK; decide");
  eq("ordinary_decide.pair."+s,get("pair_"+s).full_declaration,"private theorem pair_"+s+" : PairOK "+s+" := by unfold PairOK; decide");
 }
 eq("literal.previousPorts",get("previousPorts").full_declaration,"def previousPorts : Nat → List Nat\n"+prevRows.join("\n")+"\n  | _ => []");
 eq("literal.rankRow",get("rankRow").full_declaration,"private def rankRow : Nat → List Nat\n"+rankRows.join("\n")+"\n  | _ => []");
 for(const name of ["rank","seams","RankOK","PairOK","goodWord"])eq("donor.literal."+name,get(name).full_declaration,prior(name).full_declaration);
 eq("donor.cycle_body",body(get("reverse_block_cycle_closed")),body(prior("reverse_block_cycle_closed")));
 eq("donor.cycle_exact_adapter",get("reverse_block_cycle_closed").full_declaration,prior("reverse_block_cycle_closed").full_declaration.replace("∈blockBack (v j) (z j)","∈taggedBlockBack (v j) (z j)"));
 eq("donor.edge_adapter",get("edge_of_block").full_declaration,"private "+prior("edge_of_block").full_declaration.replace("∈blockBack s z","∈taggedBlockBack s z"));
 eq("donor.edge_relation",get("edges").full_declaration,prior("edges").full_declaration.replace("(blockBack s z)","(taggedBlockBack s z)"));
 const checked=kind=>"private theorem checked_"+kind+" (s : Nat) (hs : s∈ports) : "+(kind==="rank"?"RankOK":"PairOK")+" s := by\n  have h : "+C.letters.map(s=>"s="+s).join(" ∨ ")+" := by simpa [ports] using hs\n  rcases h with "+C.letters.map(()=>"h").join("|")+"\n"+C.letters.map(s=>"  · subst s; exact "+kind+"_"+s).join("\n");
 eq("checked_rank.complete_cases",get("checked_rank").full_declaration,checked("rank"));
 eq("checked_pair.complete_cases",get("checked_pair").full_declaration,checked("pair"));
 eq("phase_tagged_transition",get("taggedBlockBack").full_declaration,"def taggedBlockBack (s z : Nat) : List (Nat × Nat) :=\n  (blockBack (s%640) z).map fun r => (r.1,640*(s/640)+r.2)");
 for(let i=0;i<pub.length;i++){
  const d=pub[i],h=d.full_declaration.includes(" := by")?d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")):d.full_header;
  eq("type."+d.name,norm(examples[i][1]),norm(H.typeFromHeader(h)));
  eq("type_constant."+d.name,examples[i][2],ns+"."+d.name);
  eq("work.type."+d.name,W.full_public_types[i].full_header,h);
  eq("work.quantified."+d.name,W.full_public_types[i].full_quantified_type,H.typeFromHeader(h));
 }
 eq("stored_data.certificate",M.certificate,I.certificate.pin);eq("stored_data.evidence",M.evidence,I.evidence.pin);
 eq("stored_data.findings",M.findings,[]);eq("stored_data.edges",M.counts.edges,76800);
 eq("stored_data.equal_edges",M.counts.equal_rank_edges,768);eq("stored_data.equal_pairs",M.counts.equal_rank_consecutive_pairs,6144);
 eq("execution.no_generator",M.graph_enumerations,0);eq("execution.no_native",M.native_invocations,0);
 return {schema:"P196_THREE_CLOCK_CONSUMER_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_SOURCE_AND_CERTIFICATE_FORMAT_ONLY",subject:{module:ns,source:I.source.pin,driver:I.driver.pin},comparisons:checks.length,checks,findings,counts:{source_declarations:209,public_types:10,audits:10,literal_letters:96,literal_directed_pairs:768,literal_ranks:9600},scope:"Exact source emission, full type/audit identity, retained symbolic proof body, and saved-data bindings only. Ordinary Lean decide obligations and physical realization remain unverified by this checker.",native_invocations:0,graph_enumerations:0,source_changes:0};
}
