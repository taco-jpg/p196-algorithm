// Pure JavaScript source review; immutable inputs and hash adapter are specified in INPUT_MANIFEST.json.
function reviewSSelector(I,H) {
  const checks=[];
  const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinOk=(record,pin=record.pin)=>{
    const h=H(record.content);
    return h.bytes===pin.bytes && h.sha256===pin.sha256 &&
      h.git_blob===(pin.git_blob??pin.git_blob_sha1);
  };
  const declarations=s=>{
    const ms=[...s.matchAll(/^(private )?(def|theorem|abbrev|lemma)\s+([A-Za-z0-9_']+)/gm)];
    return ms.map((m,i)=>{
      let block=s.slice(m.index,ms[i+1]?.index??s.length);
      const end=block.search(/\n(?:#print|#check|end )/);
      if(end>=0)block=block.slice(0,end);
      return {name:m[3],kind:m[2],private:!!m[1],block:block.trim()+"\n"};
    });
  };
  const rawType=(s,name)=>{
    const label="theorem "+name,start=s.indexOf(label)+label.length;
    if(start<label.length)throw Error("Missing theorem "+name);
    const end=s.indexOf(" :=",start);
    if(end<0)throw Error("Missing theorem assignment "+name);
    return s.slice(start,end);
  };
  const examples=s=>[...s.matchAll(/^example\b/gm)].map(m=>{
    const start=m.index+"example".length, end=s.indexOf(" :=",start);
    const next=s.indexOf("\n\n",end);
    return {raw:s.slice(start,end),term:s.slice(end+3,next<0?s.length:next).trim()};
  });
  const binders=raw=>{
    const names=[]; let i=0;
    while(i<raw.length){
      while(/\s/.test(raw[i]??"") && i<raw.length)i++;
      if(raw[i]!== "(")break;
      let j=i+1,level=1;
      for(;j<raw.length&&level;j++){
        if(raw[j]==="(")level++;
        else if(raw[j]===")")level--;
      }
      const group=raw.slice(i+1,j-1),colon=group.indexOf(":");
      if(colon<0)throw Error("Untyped caller group");
      names.push(...group.slice(0,colon).trim().split(/\s+/)); i=j;
    }
    return names;
  };
  const s=I.source.content,a=I.audit.content,ds=declarations(s);
  const byName=Object.fromEntries(ds.map(d=>[d.name,d.block]));
  const api=JSON.parse(I.docs["API_BINDINGS.json"].content);
  const reuse=JSON.parse(I.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
  const author=JSON.parse(I.docs["AUTHOR_CHECKS.json"].content);
  const diag=JSON.parse(I.docs["SCALAR_DIAGNOSTICS.json"].content);
  const receipt=JSON.parse(I.docs["PUBLICATION_READBACK.json"].content);
  const provider=JSON.parse(I.dependencies.nine_eighteen_review.content);
  const module="P196.Actual196NongrowthAdjacency.TenEightSeventeenAffineIncomingProfile";
  const short="actual196_ten_eight_seventeen_affine_incoming_profile",endpoint=module+"."+short;
  const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile"];
  const args=["k","W","a","b","f","d","hk","hcanon","hW","ha","hb","hf","h0","h1","h2"];
  const actualImports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("Exact paired source origin",I.source.commit==="95757edab68e271f171e92c32f5c5ffd28271e67"&&I.source.path===I.identity.prefix+"/sources/TenEightSeventeenAffineIncomingProfile.lean.txt");
  ck("Exact paired audit origin",I.audit.commit===I.source.commit&&I.audit.path===I.identity.prefix+"/sources/ImportedAudit.lean.txt");
  ck("Pinned source bytes/Git/SHA",pinOk(I.source,{bytes:31142,git_blob:"70305d8e35775b34dcae71cf206e4897cf488fee",sha256:"761195bc2e3ae8dc3a1d3541d7062832ee40c64c704fd9ea61da2472a077425f"}));
  ck("Pinned full audit bytes/Git/SHA",pinOk(I.audit,{bytes:3886,git_blob:"ef035ac3eff06adfbb92b72b1c8e0c0b561a7e2d",sha256:"d75d021ebd7c4b1df62531ce13dd0ee7ab2d060de4b08d9e0b1139a768946c27"}));
  for(const [name,r] of Object.entries(I.docs))ck("Document full-byte authentication: "+name,pinOk(r));
  for(const [name,r] of Object.entries(I.dependencies))ck("Retained dependency full-byte authentication: "+name,pinOk(r));
  ck("Exact three direct imports",eq(actualImports,expectedImports));
  ck("Audit imports only current module",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  ck("One exact source namespace",eq([...s.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[module])&&eq([...s.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[module]));
  ck("Exact source resource/options",eq([...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
  ck("Exact audit options",eq([...a.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
  ck("Exactly one public theorem",eq(ds.filter(d=>!d.private).map(d=>[d.kind,d.name]),[["theorem",short]]));
  ck("Thirty-six private declarations",ds.filter(d=>d.private).length===36&&ds.length===37);
  const lean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("No holes or new axioms",!/\b(sorry|admit|axiom|sorryAx)\b/.test(lean));
  ck("No unsafe/native shortcut",!/\b(native_decide|unsafe|implemented_by|extern)\b/.test(lean));
  ck("No linter/quotient-trust suppression",!/\bset_option\s+(linter|debug\.skip|compiler\.ignore)/.test(lean));
  ck("No unsupported by_contra spelling",!/\bby_contra\b/.test(lean));
  ck("No split-line simp-at hypothesis-list pattern",!/\bsimp(?:[^\n]*?)\bat[ \t]*\n/.test(lean));
  ck("No failed growing_outer_at_most_ten helper",!s.includes("growing_outer_at_most_ten"));
  const sourceCommands=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
  const auditCommands=[...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
  ck("Exact source axiom command",eq(sourceCommands,["#print axioms "+endpoint]));
  ck("Exact audit axiom command",eq(auditCommands,sourceCommands));
  ck("Source command inside namespace",s.indexOf(sourceCommands[0])>s.indexOf("theorem "+short)&&s.indexOf(sourceCommands[0])<s.lastIndexOf("end "+module));
  const raw=rawType(s,short),ex=examples(a);
  ck("One complete imported example",ex.length===1);
  ck("Complete raw public/audit equality",raw===ex[0].raw);
  ck("Trimmed full type size",H(raw.trim()).bytes===3376&&H(raw.trim()).sha256==="fc494659c79e0c29200dda9ade2c24f9405fff11dd81ca9914e956df1ed1e443");
  ck("Raw full type size",H(raw).bytes===3381&&H(raw).sha256==="f6a9ef7495402a25c41a1cebd38e182d34d960e8b406400e7fdf0d297a08d47d");
  ck("Exact 15 caller names/order",eq(binders(raw),args));
  ck("Audit applies same full 15 arguments",ex[0].term===endpoint+" "+args.join(" "));
  ck("API endpoint identity",api.module===module&&eq(api.endpoints,[endpoint])&&api.source_pair===I.source.commit);
  for(const [key,value] of [["full_public_types",raw.trim()],["full_expanded_types",ex[0].raw.trim()],["raw_public_types",raw],["raw_expanded_types",ex[0].raw]])ck("Complete documented map: "+key,eq(Object.keys(api[key]),[endpoint])&&api[key][endpoint]===value);
  ck("Documented full/raw equality flag truthful",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&raw===ex[0].raw);
  ck("Documented caller map",eq(api.argument_order[endpoint],args)&&api.explicit_argument_counts[endpoint]===15);
  ck("Documented source and audit pins/origins",api.source.commit===I.source.commit&&api.audit.commit===I.audit.commit&&api.source.path===I.source.path&&api.audit.path===I.audit.path&&pinOk(I.source,api.source)&&pinOk(I.audit,api.audit));
  ck("Documented imports/commands",eq(api.imports,expectedImports)&&eq(api.source_print_commands,sourceCommands)&&eq(api.audit_print_commands,auditCommands));
  ck("Source API native-pending status",api.native_acceptance===false&&api.status==="SOURCE_ONLY_NATIVE_PENDING");
  ck("Thirteen exact reuse records",reuse.private_reuse_count===13&&reuse.exact_private_donors.length===13);
  for(const x of reuse.exact_private_donors){
    const donor=Object.values(I.dependencies).find(r=>r.commit===x.commit&&r.path===x.path);
    const original=donor?declarations(donor.content).find(d=>d.name===x.name):null;
    ck("Actual donor/current complete body: "+x.name,!!original&&byName[x.name]===original.block);
    ck("Documented complete body: "+x.name,byName[x.name]===x.body);
    ck("Body bytes/Git/SHA: "+x.name,pinOk({content:byName[x.name]},x));
  }
  const reused=new Set(reuse.exact_private_donors.map(x=>x.name));
  ck("Exactly 23 new private declarations",ds.filter(d=>d.private&&!reused.has(d.name)).length===23&&reuse.new_private_count===23);
  const scalarNames=["ng_0_0_five","ng_0_0_two","ng_s_second","ng_s_third","ng_t_second","ng_t_third","ng_u_second","ng_u_third","growing_s_second","growing_s_third","growing_t_second_four","growing_t_zero_a_third_impossible","growing_t_second_eight","growing_t_one_a_third","growing_u_second_impossible"];
  ck("Fifteen local scalar proof boundaries",scalarNames.every(n=>byName[n]?.includes(":= by"))&&scalarNames.length===15);
  for(const n of scalarNames)ck("Ordinary omega proof present: "+n,/\bomega\b/.test(byName[n])&&!/\b(native_decide|sorry|admit)\b/.test(byName[n]));
  const providerName=reuse.new_nine_eighteen_provider.used_endpoint.split(".").pop();
  const providerType=rawType(I.dependencies.nine_eighteen_source.content,providerName).trim();
  ck("NineEighteen direct public signature",providerType===reuse.new_nine_eighteen_provider.full_used_type);
  ck("NineEighteen genuine source peer identity",provider.schema==="p196-independent-source-api-review-v1"&&provider.status==="SOURCE_API_PASS_NATIVE_PENDING"&&provider.reviewed_commit===I.dependencies.nine_eighteen_source.commit&&provider.checks_failed===0&&provider.blockers.length===0);
  ck("NineEighteen genuine source/audit origin and pins",provider.source.commit===I.dependencies.nine_eighteen_source.commit&&provider.audit.commit===I.dependencies.nine_eighteen_audit.commit&&pinOk(I.dependencies.nine_eighteen_source,provider.source)&&pinOk(I.dependencies.nine_eighteen_audit,provider.audit));
  ck("NineEighteen native status not promoted",provider.native_acceptance===false&&reuse.new_nine_eighteen_provider.native_acceptance===false&&reuse.transitive_new_provider_native_acceptance===false);
  ck("NineEighteen used full type matches genuine peer",provider.full_public_types[reuse.new_nine_eighteen_provider.used_endpoint]===providerType&&provider.full_expanded_types[reuse.new_nine_eighteen_provider.used_endpoint]===providerType);
  const pex=examples(I.dependencies.nine_eighteen_audit.content);
  ck("NineEighteen used full audit type retained",pex.some(x=>x.raw.trim()===providerType));
  ck("NineEighteen donor report bytes pinned",pinOk(I.dependencies.nine_eighteen_review,reuse.new_nine_eighteen_provider.genuine_peer));
  const globalType=rawType(I.dependencies.global_source.content,"actual196_outer_one_tail").trim();
  ck("Accepted Global exact called signature",globalType===reuse.accepted_global.full_used_type);
  ck("Global caller requires SAME canonical row",globalType.includes("(hc : Canonical (orbit 196 t) d W)")&&globalType.includes("(hzero : columnSum d W 0 = 1)"));
  ck("Global has no extra time/width premise",eq(binders(rawType(I.dependencies.global_source.content,"actual196_outer_one_tail")),["t","d","W","hc","hzero"]));
  ck("Foundation identity unchanged",pinOk(I.dependencies.foundation,reuse.foundation.source));
  for(const n of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","columnSum_symmetric","decimalLength_of_canonical","value_injective","canonical_exists"])
    ck("Foundation referenced API present: "+n,new RegExp("(?:theorem|def)\\s+"+n+"\\b").test(I.dependencies.foundation.content));
  const expectFragments={
    same_canonical_columns:["value_injective","columnSum, reflected","heq (L - 1 - i) hm"],
    actual_predecessor:["decimalLength_of_canonical","representation_next","same_canonical_columns","Canonical (orbit 196 (k-1))","nextWidth","∀ i"],
    actual_nongrowing_pullback:["actual_predecessor","nextWidth","if_pos","subst"],
    s_width_at_least_five:["by_cases hfour : W = 4","columnSum_symmetric d W 1","have hi : W-1-1 = 2","rw [hi,h1,h2] at hs"],
    actual_t_growing_predecessor:["actual_predecessor k W d","nongrowing_t_profile","actual_nongrowing_pullback (k-1) W p","incoming_u_profile","((k-1)-1) q W hq hq0","(hglobal.2.2.2 hpositive).1","carry_bounded","growing_t_profile","have hLW : L = W-1"],
    [short]:["s_width_at_least_five W a b f d","have htime : (k-1)-1 = k-2","actual_predecessor k W d","by_cases hng : carry (columnSum p L) L = 0","actual_t_growing_predecessor (k-1) W a b f p","(k-1) (W-1) f e p (by omega) hprev hL hf he hp0 hp1 hp2","have hMW : M = W-2","hwidth,hcols,hqwidth,hqcols","Or.inr","Or.inl"]
  };
  for(const [name,fragments] of Object.entries(expectFragments))ck("Actual proof retains canonical/carry interface: "+name,fragments.every(x=>byName[name].includes(x)));
  const conclusion=raw.slice(raw.indexOf("a+b = 1"));
  ck("Bit sum/width derived in conclusion",conclusion.startsWith("a+b = 1 ∧ 5 ≤ W ∧"));
  ck("Caller width remains four",raw.includes("(hW : 4 ≤ W)")&&!raw.slice(0,raw.indexOf("a+b = 1")).includes("(hW : 5 ≤ W)"));
  ck("Two distinct exact bit arms",conclusion.includes("(a = 0 ∧ b = 1 ∧")&&conclusion.includes("(a = 1 ∧ b = 0 ∧"));
  for(const literal of ["[9,18,11+f]","[0,0,1,1]","[1,1,1,h]","[18,18,2+f+9*v]","[0,1,1,v]","[1,1,v,w]","[5,8,11]","[0,0,0,1]","[0,0,1,f]","[14,3+9*z,8+9*t]","[0,1,z,t]","[1,z,t,h]"])ck("Complete output/cut array: "+literal,raw.includes(literal));
  ck("Four SAME canonical witnesses", (raw.match(/Canonical \(orbit 196/g)||[]).length===5);
  ck("Both arms retain two whole joins", (conclusion.match(/\(∀ i : Nat, i </g)||[]).length===4&&(conclusion.match(/nextWidth /g)||[]).length===4);
  ck("Exact branch widths",conclusion.includes("4 ≤ W-1 ∧ 4 ≤ W-2")&&conclusion.includes("Admissible W (columnSum p W)")&&conclusion.includes("Admissible (W-1) (columnSum q (W-1))"));
  ck("Saved author static checks distinguished",author.checks_passed===41&&author.checks_failed===0&&author.native_acceptance===false);
  ck("Saved scalar diagnostics not a native result",diag.total_assignments===3268&&diag.total_antecedents===57&&diag.tests.length===12&&diag.failures.length===0&&diag.native_acceptance===false);
  ck("Saved scalar totals internally consistent",diag.tests.reduce((n,x)=>n+x.assignments,0)===diag.total_assignments&&diag.tests.reduce((n,x)=>n+x.antecedents,0)===diag.total_antecedents&&diag.tests.every(x=>x.failures.length===0));
  ck("Publication receipt source binding",receipt.source_pair===I.source.commit&&receipt.documentation===I.identity.docs_commit&&receipt.checks_failed===0);
  ck("Publication receipt remains source-only",receipt.native_acceptance===false&&receipt.original_endpoint_reads===0&&receipt.ref_mutations===0);
  for(const entry of [...receipt.source_readbacks,...receipt.document_readbacks]){
    const record=[I.source,I.audit,...Object.values(I.docs)].find(r=>r.path===entry.path);
    ck("Actual read validates author readback pin: "+entry.path.split("/").pop(),!!record&&pinOk(record,entry)&&entry.complete_equal===true);
  }
  const docNames=Object.keys(I.docs).filter(n=>n!=="PUBLICATION_READBACK.json").map(n=>I.identity.prefix+"/"+n).sort();
  ck("Actual pair-to-docs exact eight added files",I.comparisons[0].too_large!==true&&eq(I.comparisons[0].files.map(f=>f.filename).sort(),docNames)&&I.comparisons[0].files.every(f=>f.status==="added"));
  ck("Actual final sole readback addition",I.comparisons[1].too_large!==true&&I.comparisons[1].files.length===1&&I.comparisons[1].files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json"&&I.comparisons[1].files[0].status==="added");
  return {schema:"p196-independent-static-source-review-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,
    extracted:{module,endpoints:[endpoint],raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:ex[0].raw},full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:ex[0].raw.trim()},argument_order:{[endpoint]:args},argument_counts:{[endpoint]:args.length},imports:actualImports,source_commands:sourceCommands,audit_commands:auditCommands},
    independent_scalar_enumerations:0,author_scalar_program_executed:false,native_runs:0,original_endpoint_requests:0};
}
