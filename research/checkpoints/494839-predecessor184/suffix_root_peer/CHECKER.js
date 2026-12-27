function reviewActualPhase36Reuse(H, suffix, lookup, bySha, summary) {
  const checks=[]; const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const norm=s=>s.replace(/\s+/g,"");
  for(const [sha,r] of Object.entries(bySha)){
    ck("whole_source."+sha,typeof r.text==="string"&&same(H.pin(r.text),pin(r.pin)));
  }
  for(const [label,a] of [["suffix",suffix],["lookup",lookup]]){
    for(const d of [...a.own,...a.called]){
      const t=bySha[d.source.git_blob].text, bytes=H.utf8(t);
      ck(label+".source."+d.qualified_name,same(H.pin(t),pin(d.source)));
      ck(label+".span."+d.qualified_name,same(bytes.slice(d.start_byte,d.end_byte),H.utf8(d.full)));
      ck(label+".full."+d.qualified_name,same(H.pin(d.full),pin(d.full_pin)));
      ck(label+".type."+d.qualified_name,same(H.pin(d.type),pin(d.type_pin)));
      ck(label+".body."+d.qualified_name,same(H.pin(d.body),pin(d.body_pin)));
      ck(label+".reconstruction."+d.qualified_name,d.type+d.separator+d.body===d.full);
      ck(label+".named."+d.qualified_name,d.full.startsWith((d.private?"private ":"")+d.kind+" "+d.name));
    }
    for(const d of a.own)ck(label+".safe."+d.qualified_name,!/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe|partial)\b/m.test(d.full));
  }
  const own=n=>suffix.own.find(d=>d.name===n),called=n=>suffix.called.find(d=>d.name===n);
  ck("suffix.exact_own",same(suffix.own.map(x=>x.name),["caps_earlier_one36_excluded","caps_phase36_remaining"]));
  const source=bySha[suffix.own[0].source.git_blob].text;
  ck("suffix.two_prints",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["caps_earlier_one36_excluded","caps_phase36_remaining"]));
  ck("suffix.exact_imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.Terminal22Selected16ResidualThrough36ProviderLookup","P196.W20ScalarT240.Terminal22Preimage171EarlierFinite"]));
  const exclusion=own("caps_earlier_one36_excluded"),remaining=own("caps_phase36_remaining");
  const common="(width:Nat)(rows:List(ListNat))(hc:capsBwidthrows=true)(b:Nat)(hb:b=0∨b=80∨b=160)(hw15:15≤width)(h27:(rows.getD(b+27)[]).take7=[14,13,6,4,6,5,2])(h36:(rows.getD(b+36)[]).getD40=13)";
  ck("exclusion.full_public_type",norm(exclusion.type)==="theoremcaps_earlier_one36_excluded"+common+"(hentry:(rows.getD(b+36)[]).take10∈forestMembersoneTree36):False");
  ck("remaining.full_public_type",norm(remaining.type)==="theoremcaps_phase36_remaining"+common+"(hentry:(rows.getD(b+27)[]).take12=Terminal22Selected16ResidualThrough36.survivingPhase27):(rows.getD(b+36)[]).take10∈Terminal22Selected16ResidualThrough36ProviderLookup.remainingRows");
  ck("exclusion.same_guard_supplier",norm(exclusion.body).includes("haveguards:=Terminal22Selected16ShorterProviders.caps_shorter_guardswidthrowshcbhbhw15h27h36"));
  ck("exclusion.same_entry",norm(exclusion.body).includes("haveat36:(rows.getD(b+36)[]).take10∈oneAt36:=hentry"));
  const depth=s=>13-Math.floor((s-21)/4);
  for(let s=36;s<=52;s++){
    const t=s+1,k=depth(s),next=depth(t),tag=s+"."+t;
    ck("depth."+tag,k>0&&k<=15&&next===k-(s%4===0?1:0));
    ck("step_type."+tag,norm(called("oneStep"+s).type)==="theoremoneStep"+s+":forestStepClaim"+s+"oneAt"+s+"oneTree"+t+"(oneGuard"+t+")");
    ck("source_alias."+tag,norm(called("oneAt"+s).full)==="defoneAt"+s+":List(ListNat):=forestMembersoneTree"+s);
    ck("same_actual_guard."+tag,norm(exclusion.body).includes("havehg"+t+":oneGuard"+t+"((rows.getD(b+"+t+")[]).take"+next+")=true:=guards"+t+"(bydecide)(bydecide)"));
    ck("same_actual_transport."+tag,norm(exclusion.body).includes("haveat"+t+":(rows.getD(b+"+t+")[]).take"+next+"∈oneAt"+t+":=byexactcaps_forest_forward_memwidthrowshcbhb"+s+"(bydecide)"+k+"(bydecide)(byomega)oneAt"+s+"oneTree"+t+"(oneGuard"+t+")at"+s+"hg"+t+"oneStep"+s));
    const record=suffix.same_row_calls[s-36];
    ck("metadata_same_call."+tag,record.source===s&&record.target===t&&record.source_depth===k&&record.target_depth===next&&record.same_caps===true&&record.same_rows===true&&record.same_base===true);
  }
  ck("terminal.empty_type",norm(called("empty_one_53").full)==="theoremempty_one_53:oneAt53=[]:=byrfl");
  ck("terminal.actual_contradiction",norm(exclusion.body).endsWith("haveimpossible:(rows.getD(b+53)[]).take5∈([]:List(ListNat)):=bysimpaonly[empty_one_53]usingat53casesimpossible"));
  ck("remaining.same_partition_call",norm(remaining.body).includes("havealternatives:=Terminal22Selected16ResidualThrough36ProviderLookup.caps_phase36_provider_or_remainingwidthrowshcbhbhw15h27h36hentry"));
  ck("remaining.only_old_branch_eliminated",norm(remaining.body).endsWith("rcasesalternativeswithhprior|hremaining·exactFalse.elim(caps_earlier_one36_excludedwidthrowshcbhbhw15h27h36hprior)·exacthremaining"));
  ck("no_arbitrary_provider",!/\b(ProviderCertificate|witness|Classical\.choose)\b/.test(exclusion.type+exclusion.body+remaining.type+remaining.body));
  const lo=n=>lookup.own.find(d=>d.name===n);
  const reused=JSON.parse(lo("reusedRows").body.trim()),rest=JSON.parse(lo("remainingRows").body.trim());
  ck("lookup.reused_literal_custody",same(reused,summary.bound_rows.map(x=>Array.isArray(x)?x:x.row)));
  ck("lookup.remaining_literal_custody",same(rest,summary.remaining_rows));
  ck("lookup.exact20and22",reused.length===20&&rest.length===22&&[...reused,...rest].every(r=>r.length===10));
  ck("lookup.no_duplicates",new Set([...reused,...rest].map(JSON.stringify)).size===42);
  ck("lookup.actual_seed4",norm(lo("caps_phase36_provider_or_remaining").body).includes("exacthentry.transseed_four_eq.symm"));
  ck("lookup.same_endpoint",norm(lo("caps_phase36_provider_or_remaining").body).includes("haveendpoint:=caps_seed_endpointwidthrowshcbhbhw15h27h36(⟨4,bydecide⟩:Fin6)hseed"));
  ck("lookup.same_endpoint_partition",norm(lo("caps_phase36_provider_or_remaining").body).endsWith("exactterminal_provider_or_remaining_(terminal_mem_all__endpoint)"));
  return {schema:"p196-phase36-reuse-independent-root-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,counts:{checks:checks.length,own:suffix.own.length+lookup.own.length,called_interfaces:suffix.called.length+lookup.called.length,whole_sources:Object.keys(bySha).length,actual_transports:17,reused_rows:20,remaining_rows:22},execution:{old_finite_evaluations:0,new_physical_predicates:0,queries:0,native_invocations:0},qualifications:["All complete original theorem bodies and their existing qualifications are reused; no new kernel credit is claimed.","The same actual rows/caps/base/width and original h27/h36 are retained across every phase.","Only membership in the old oneTree36 branch is contradicted; all22 remaining prefixes stay possible."]};
}
