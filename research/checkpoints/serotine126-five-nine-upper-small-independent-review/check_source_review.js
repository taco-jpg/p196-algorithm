function review(i,parse,pin){
  const checks=[],add=(name,condition)=>checks.push({name,pass:condition===true});
  const s=i.source.content,a=i.audit.content,api=i.api,ds=parse(s);
  const pub=ds.filter(x=>!x.private),byName=Object.fromEntries(ds.map(x=>[x.name,x]));
  const expectedNames=["actual196_five_nine_seven_incoming_profile","actual196_five_nine_eight_incoming_profile"];
  const rawPublic={},rawAudit={},fullPublic={},fullAudit={},argumentCounts={},argumentOrder={};
  function args(type){
    let p=0,out=[];
    while(p<type.length){
      while(/\s/.test(type[p]||"")&&p<type.length)p++;
      if(type[p]!=="(")break;
      const start=++p;let depth=1;
      while(p<type.length&&depth){if(type[p]==="(")depth++;if(type[p]===")")depth--;p++;}
      if(depth)throw Error("Unbalanced binder");
      const frame=type.slice(start,p-1),colon=frame.indexOf(":");
      if(colon<0)throw Error("Missing binder colon");
      out.push(...frame.slice(0,colon).trim().split(/\s+/));
    }
    return out;
  }
  for(const role of ["source","audit"]){
    const rec=i[role],actual=pin(rec.content),claimed=api[role];
    for(const f of ["bytes","sha256","git_blob_sha1"])
      add(role+" complete "+f,actual[f]===rec[f]&&actual[f]===(f==="git_blob_sha1"?claimed.git_blob:claimed[f]));
    add(role+" exact paired origin",rec.commit===i.pair&&claimed.commit===i.pair);
    add(role+" exact path",rec.path===claimed.path);
    add(role+" fetched Git identity",rec.api_git_blob===actual.git_blob_sha1);
  }
  add("exact declaration inventory",ds.length===20&&ds.filter(x=>x.private).length===18);
  add("ordered full2 public names",JSON.stringify(pub.map(x=>x.name))===JSON.stringify(expectedNames));
  add("paired API origin",api.paired_source_commit===i.pair);
  add("Foundation sole source import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
  add("single source namespace",JSON.stringify(s.match(/^namespace .+$/gm))===JSON.stringify(["namespace "+api.module]));
  add("exact namespace end",s.endsWith("end "+api.module+"\n"));
  add("no holes or nonstandard execution",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b|sorryAx|#eval|run_elab/.test(s));
  add("all source options exact",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
  add("all source prints exact",JSON.stringify(s.match(/^#print axioms .+$/gm))===JSON.stringify(api.endpoints.map(n=>"#print axioms "+n)));
  add("prints inside namespace",s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
  add("audit sole import",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+api.module]));
  add("audit full2 prints",JSON.stringify(a.match(/^#print axioms .+$/gm))===JSON.stringify(api.endpoints.map(n=>"#print axioms "+n)));
  add("audit ordinary proof terms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|sorryAx|#eval/.test(a));
  const examples=[...a.matchAll(/^example\b/gm)];
  add("audit exactly two top-level examples",examples.length===2);
  for(let n=0;n<pub.length;n++){
    const d=pub[n],fqn=api.module+"."+d.name;
    const pr=d.header.slice(("theorem "+d.name).length);
    const marker=examples[n],sep=a.indexOf(":=",marker.index);
    const ar=a.slice(marker.index+7,sep);
    const stop=n+1<examples.length?examples[n+1].index:a.indexOf("#print axioms",sep);
    const proof=a.slice(sep+2,stop).trim();
    const order=args(pr);
    rawPublic[fqn]=pr;rawAudit[fqn]=ar;fullPublic[fqn]=pr.trim();fullAudit[fqn]=ar.trim();
    argumentCounts[fqn]=order.length;argumentOrder[fqn]=order;
    add(d.name+" exact FQN order",api.endpoints[n]===fqn);
    add(d.name+" raw source/audit byte equality",pr===ar);
    add(d.name+" API raw public equality",api.raw_public_types[fqn]===pr);
    add(d.name+" API raw expanded equality",api.raw_expanded_types[fqn]===ar);
    add(d.name+" API full public equality",api.full_public_types[fqn]===pr.trim());
    add(d.name+" API full expanded equality",api.full_expanded_types[fqn]===ar.trim());
    add(d.name+" exact nine callers",order.length===9&&api.explicit_argument_counts[fqn]===9);
    add(d.name+" argument order",JSON.stringify(order)===JSON.stringify(api.argument_order));
    add(d.name+" direct FQN audit application",proof===fqn+" "+order.join(" "));
    add(d.name+" SAME original target",pr.includes("(hcanon : Canonical (orbit 196 k) d W)"));
    add(d.name+" explicit positive time and W5",pr.includes("(hk : 0 < k)")&&pr.includes("(hW : 5 ≤ W)"));
    add(d.name+" SAME actual predecessor",pr.includes("Canonical (orbit 196 (k-1)) r L"));
    add(d.name+" predecessor admissibility and L4",pr.includes("Admissible L (columnSum r L) ∧ 4 ≤ L"));
    add(d.name+" exact width transition",pr.includes("nextWidth (columnSum r L) L = W"));
    add(d.name+" complete all-column join",pr.includes("(∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i)"));
    add(d.name+" both clocks and widths",["carry (columnSum r L) L = 0 ∧ L = W","carry (columnSum r L) L = 1 ∧ L+1 = W"].every(q=>pr.includes(q)));
    add(d.name+" same private predecessor application",d.body.includes("actual_predecessor k W d hk hcanon hW"));
    add(d.name+" all three actual emitted columns",["hrcols 0","hrcols 1","hrcols 2"].every(q=>d.body.includes(q)));
    add(d.name+" actual carry bit covers NG/G",d.body.includes("by_cases hng : carry (columnSum r L) L = 0")&&d.body.includes("have hg : carry (columnSum r L) L = 1 := by omega"));
  }
  const p7=pub[0].header,p8=pub[1].header;
  for(const [name,tokens,text]of[
    ["tail7",[":\n    6 ≤ W ∧","[2,9+5*a,13]","[0,0,a,1]","[0,1,1,1-a]","[14,4+9*a,3+9*b]","[0,1,a,b]","[1,a,b,h]","(L = 5 → b = 1 ∧ h = a)"],p7],
    ["tail8",["[2,9+5*a,14-a]","[0,0,a,1]","[0,1,1,a]","(L = 5 → a = 0)","[14,4+9*a,4+9*b]","[0,1,a,b]","[1,a,b,h]","(L = 4 → a = b ∧ h = 1)","(L = 5 → b = 0 ∧ h = a)"],p8]
  ])for(const token of tokens)add(name+" retains "+token,text.includes(token));
  add("tail8 G does not assume L5",p8.includes("carry (columnSum r L) L = 1 ∧ L+1 = W ∧\n        ∃ a b h"));
  add("tail7 actual W5 odd center",pub[0].body.includes("change d 2 + d 2 = 7 at hodd"));
  add("tail7 actual L5 parity and coincident cut",pub[0].body.includes("change r 2 + r 2 = 3+9*b at hp2")&&pub[0].body.includes("change carry (columnSum r 5) 2 = h at hh3"));
  add("tail8 actual NG center",pub[1].body.includes("change r 2 + r 2 = 14-a at hp2"));
  add("tail8 actual G L4 coincident cuts",["change carry (columnSum r 4) 1 = 1 at hl1","change carry (columnSum r 4) 2 = a at hl2","change carry (columnSum r 4) 2 = b at hh2","change carry (columnSum r 4) 1 = h at hh3"].every(q=>pub[1].body.includes(q)));
  add("tail8 actual G L5 parity and cut",pub[1].body.includes("change r 2 + r 2 = 4+9*b at hp2")&&pub[1].body.includes("change carry (columnSum r 5) 2 = h at hh3"));
  const donorMaps={};
  for(const [name,rec]of Object.entries(i.donor_sources)){
    const computed=pin(rec.content);
    add(name+" whole saved donor pin",["bytes","sha256","git_blob_sha1"].every(f=>computed[f]===rec[f]));
    donorMaps[name]=Object.fromEntries(parse(rec.content).map(d=>[d.name,d.raw.trimEnd()]));
  }
  add("twelve exact donor identities",i.donor_bindings.donors.length===12);
  for(const donor of i.donor_bindings.donors){
    const current=byName[donor.name]?.raw.trimEnd();
    add(donor.name+" complete documented donor",current===donor.full_text);
    add(donor.name+" immediate 7e4 copy",current===donorMaps.small[donor.name]);
    add(donor.name+" matching current e4f source",current===donorMaps.five[donor.name]);
    const prior=Object.values(i.donor_sources).find(r=>r.commit===donor.prior_origin.commit);
    add(donor.name+" authenticated original donor",!!prior&&pin(prior.content).git_blob_sha1===(donor.prior_origin.git_blob_sha1||donor.prior_origin.git_blob)&&parse(prior.content).find(q=>q.name===donor.name)?.raw.trimEnd()===current);
  }
  const scalarNames=["ng_five_nine_seven_third","ng_five_nine_eight_third","growing_five_nine_upper_third"];
  const profileNames=["nongrowing_five_nine_seven_profile","nongrowing_five_nine_eight_profile","growing_five_nine_upper_profile"];
  add("new scalar inventory",JSON.stringify(i.donor_bindings.new_scalar_proofs)===JSON.stringify(scalarNames));
  add("new profile inventory",JSON.stringify(i.donor_bindings.new_local_profiles)===JSON.stringify(profileNames));
  add("remaining six private declarations exactly new blocks",JSON.stringify(ds.filter(d=>d.private&&!i.donor_bindings.donors.some(x=>x.name===d.name)).map(x=>x.name))===JSON.stringify([...scalarNames,...profileNames]));
  for(const name of scalarNames){
    add(name+" explicit conjunction construction",byName[name].body.includes("refine ⟨?_,")&&byName[name].body.includes("<;> omega"));
    add(name+" bit case split",byName[name].body.includes("rcases hacase with rfl | rfl"));
  }
  add("growing scalar preserves actual backward carry",byName.growing_five_nine_upper_third.header.includes("(_hback : h = (x+j)/10)")&&byName.growing_five_nine_upper_third.header.includes("(_hlo : l = (x+a)/10)"));
  add("growing scalar simplifies hypothesis only",byName.growing_five_nine_upper_third.body.includes("] at _hout\n    refine")&&!byName.growing_five_nine_upper_third.body.includes("⊢"));
  add("growing profile actual cut witnesses",byName.growing_five_nine_upper_profile.body.includes("refine ⟨carry p 2,carry p 3,carry p (L-3),hl2b,hl3b,hh3b"));
  for(const name of profileNames.slice(0,2))add(name+" actual low2 bit",byName[name].body.includes("refine ⟨carry p 2,ha2"));
  for(const [name,rec]of Object.entries(i.docs)){
    const q=pin(rec.content),entry=i.directory.find(x=>x.name===name);
    add(name+" complete remote read",!!entry&&q.bytes===entry.size&&q.git_blob_sha1===entry.sha&&rec.api_git_blob===entry.sha&&q.sha256===rec.sha256);
  }
  const authorInput=JSON.parse(i.docs["AUTHOR_INPUTS.json"].content);
  add("author exact source bytes retained",authorInput.source===s&&authorInput.audit===a&&authorInput.module===api.module);
  add("author input donor frames exact",authorInput.donors.length===12&&authorInput.donors.every(x=>byName[x.name].raw.trimEnd()===x.source));
  const author=JSON.parse(i.docs["AUTHOR_CHECKS.json"].content),receipt=JSON.parse(i.docs["PUBLICATION_READBACK.json"].content);
  add("author results are separately recorded",author.checks_passed===31&&author.checks_failed===0&&author.native_actions===0);
  add("author result full types exact",author.full_types.every(q=>rawPublic[q.name]===q.raw_type));
  add("candidate raw strict flag truthful",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.native_acceptance===false);
  add("documentation only twelve additions",i.comparisons[0].files.length===12&&i.comparisons[0].files.every(q=>q.status==="added"&&q.filename.startsWith(i.prefix+"/")&&!q.filename.includes("/sources/")));
  add("author final receipt-only child",i.comparisons[1].files.length===1&&i.comparisons[1].files[0].status==="added"&&i.comparisons[1].files[0].filename===i.prefix+"/PUBLICATION_READBACK.json");
  add("candidate fourteen pre-receipt readbacks recorded",receipt.complete_file_reads===14&&receipt.all_complete_exact===true&&receipt.source_pair===i.pair&&receipt.documentation_commit===i.documentation_commit);
  for(const role of ["source","audit"])add(role+" candidate receipt pin",receipt.reads.some(x=>x.path===i[role].path&&x.commit===i.pair&&x.sha256===i[role].sha256));
  const fivePeer=JSON.parse(i.genuine_five_peer.content);
  add("genuine independent Five donor review exact",pin(i.genuine_five_peer.content).git_blob_sha1===i.genuine_five_peer.git_blob_sha1&&fivePeer.schema==="p196-independent-source-api-review-v1"&&fivePeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&fivePeer.reviewed_commit===i.donor_sources.five.commit&&fivePeer.checks_failed===0);
  add("Five donor reviewer distinct",fivePeer.reviewer!==undefined&&JSON.stringify(fivePeer.reviewer).includes("134"));
  add("immediate small donor prior full2 review",i.genuine_small_peer.reviewed_commit===i.donor_sources.small.commit&&i.genuine_small_peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&i.genuine_small_peer.checks_failed===0);
  add("historical donor status retained explicitly",i.donor_bindings.latest_five_nine_donor_acceptance.historical_donor_origin_status_preserved===true);
  add("latest donor native observation owner-only",i.newest_five_native_observation.reported_by==="Root /root"&&i.newest_five_native_observation.independently_reacquired===false);
  add("Foundation source exact",pin(i.foundation.content).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  for(const n of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","value_injective","canonical_exists"])
    add("actual Foundation API "+n,new RegExp("(?:theorem|def) "+n+"\\b").test(i.foundation.content));
  return {schema:"p196-r126-five-nine-upper-current-source-checks-v1",checks,
    checks_passed:checks.filter(q=>q.pass).length,checks_failed:checks.filter(q=>!q.pass).length,
    full_public_types:fullPublic,full_expanded_types:fullAudit,raw_public_types:rawPublic,raw_expanded_types:rawAudit,
    explicit_argument_counts:argumentCounts,argument_order:argumentOrder,
    native_actions:0,scalar_census_invocations:0,original_endpoint_actions:0};
}
