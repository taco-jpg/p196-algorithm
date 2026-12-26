function checkSourcePacket(input, hash, parser) {
  const checks=[];
  function check(name, ok, detail) { checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}); }
  function compact(s) { return s.replace(/\s+/g,""); }
  function samePin(actual, expected) { return actual.bytes===expected.bytes && actual.sha256===expected.sha256 && actual.git_blob===expected.git_blob; }
  function splitTop(s) {
    let depth=0,start=0,out=[];
    for(let i=0;i<s.length;i++){
      if("([{".includes(s[i]))depth++;
      else if(")]}".includes(s[i]))depth--;
      else if(s[i]==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}
      if(depth<0)throw Error("Unbalanced conclusion");
    }
    if(depth!==0)throw Error("Unbalanced conclusion");
    out.push(s.slice(start).trim());return out.filter(Boolean);
  }
  function projection(term,index) {
    let e="(List.cons.inj "+term+")";
    for(let i=0;i<index;i++)e="(List.cons.inj "+e+".2)";
    return e+".1";
  }
  const decs=parser.declarations(input.source),pub=decs.find(x=>x.name===input.endpoint),ex=parser.auditExamples(input.audit);
  check("source content pin",samePin(hash(input.source),input.pins.source));
  check("audit content pin",samePin(hash(input.audit),input.pins.audit));
  check("one public theorem and no private declarations",decs.length===1&&!!pub&&!pub.private&&pub.kind==="theorem");
  if(!pub)throw Error("Missing public declaration");
  const raw=pub.raw_type,fq=input.module+"."+input.endpoint;
  check("single literal imported audit",ex.length===1);
  check("raw source and audit type equality",ex.length===1&&ex[0].raw_type===raw);
  check("raw type hash",samePin(hash(raw),input.pins.raw_type));
  check("trimmed type hash",samePin(hash(raw.trim()),input.pins.trimmed_type));
  const args=parser.explicitArguments(raw);
  check("exact twelve callers",JSON.stringify(args)===JSON.stringify(["v","q","V","Q","hv","hq","hVQ","hvq","hW","h0","h1","h2"]));
  check("full public type map",input.api.full_public_types[fq]===raw.trim());
  check("full expanded type map",input.api.full_expanded_types[fq]===raw.trim());
  check("raw public type map",input.api.raw_public_types[fq]===raw);
  check("raw expanded type map",input.api.raw_expanded_types[fq]===raw);
  check("argument order map",JSON.stringify(input.api.argument_order[fq])===JSON.stringify(args));
  check("argument count map",input.api.explicit_argument_counts[fq]===12);
  check("paired current source and audit origins",input.api.source.commit===input.api.audit.commit&&/^[0-9a-f]{40}$/.test(input.api.source.commit));
  check("source and audit Git aliases",input.api.source.git_blob===input.api.source.git_blob_sha1&&input.api.audit.git_blob===input.api.audit.git_blob_sha1);
  check("source metadata exact",samePin(input.api.source,input.pins.source));
  check("audit metadata exact",samePin(input.api.audit,input.pins.audit));
  const imports=[...input.source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
  check("exact two public provider imports",JSON.stringify(imports)===JSON.stringify(input.providers.map(x=>x.module)));
  check("API imports exact",JSON.stringify(imports)===JSON.stringify(input.api.direct_imports));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("same strict option "+option,input.source.includes("set_option "+option)&&input.audit.includes("set_option "+option));
  check("single source axiom print inside namespace",input.source.includes("#print axioms "+input.endpoint+"\n\nend "+input.module));
  check("single audit FQN axiom print",input.audit.includes("#print axioms "+fq+"\n"));
  check("audit exact direct application",ex.length===1&&ex[0].body.trim()==="by\n  exact "+fq+" "+args.join(" "));
  check("no sorry/admit/axiom/native_decide/by_contra/subst",!/\b(sorry|admit|axiom|native_decide|by_contra|subst)\b/.test(input.source));
  check("no private copied proof or helper",!/^private |^def /m.test(input.source));
  check("source assembly complete",input.assembly.segments.map(x=>x.text).join("")===input.source);
  check("audit assembly complete",input.assembly.audit_text===input.audit);
  const rp=input.providers.find(x=>x.key==="refinement"),wp=input.providers.find(x=>x.key==="wrap");
  if(!rp||!wp)throw Error("Missing two exact providers");
  for(const provider of input.providers){
    const pd=parser.declarations(provider.source_text).find(x=>provider.endpoint===provider.module+"."+x.name);
    const pa=parser.auditExamples(provider.audit_text),review=JSON.parse(provider.current_genuine_review.text);
    check(provider.key+" full source authenticated",samePin(hash(provider.source_text),provider.source));
    check(provider.key+" full audit authenticated",samePin(hash(provider.audit_text),provider.audit));
    check(provider.key+" source/audit origin paired",provider.source.commit===provider.audit.commit);
    check(provider.key+" actual public type exact",!!pd&&pd.raw_type===provider.raw_public_type&&pd.raw_type.trim()===provider.full_public_type);
    check(provider.key+" literal audit type exact",pa.some(x=>x.raw_type===provider.raw_public_type));
    check(provider.key+" complete genuine report hash",samePin(hash(provider.current_genuine_review.text),provider.current_genuine_review));
    check(provider.key+" genuine current report schema/status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0);
    check(provider.key+" current reviewed pair",review.reviewed_commit===provider.source.commit&&review.source.commit===provider.source.commit&&review.audit.commit===provider.audit.commit);
    check(provider.key+" genuine source/audit content pins",samePin(review.source,provider.source)&&samePin(review.audit,provider.audit));
    check(provider.key+" genuine raw public/API mapping",review.raw_public_types[provider.endpoint]===provider.raw_public_type&&review.full_public_types[provider.endpoint]===provider.full_public_type);
    check(provider.key+" genuine caller ordering",JSON.stringify(review.argument_order[provider.endpoint])===JSON.stringify(provider.caller_order));
    check(provider.key+" native-pending explicit",review.native_acceptance===false&&provider.native_acceptance===false);
    check(provider.key+" no public proof body copied",!!pd&&!input.source.includes(pd.body.trim()));
  }
  const callerPrefix=s=>s.slice(0,s.indexOf(" :\n"));
  check("whole caller/hypothesis prefix unchanged",callerPrefix(raw)===callerPrefix(rp.raw_public_type));
  check("no caller width strengthening",raw.includes("(hW : 4 ≤ nextWidth q Q)")&&!callerPrefix(raw).includes("6 ≤ V")&&!callerPrefix(raw).includes("7 ≤ Q"));
  check("refinement directly receives all original callers",compact(input.source).includes(compact(rp.endpoint+" "+input.applications.refinement.arguments.join(" "))));
  check("refinement called once",input.source.split(rp.endpoint).length-1===1);
  check("wrap directly receives all thirteen derived premises",compact(input.source).includes(compact(wp.endpoint+" "+input.applications.wrap.arguments.join(" "))));
  check("wrap called once",input.source.split(wp.endpoint).length-1===1);
  check("wrap uses derived additive width and complete same join",input.applications.wrap.arguments[7]==="hwidth"&&input.applications.wrap.arguments[8]==="hjoin");
  check("both complete logical branches handled",input.source.includes("rcases hcases with hzero | hone")&&input.source.includes("rcases hzero with")&&input.source.includes("rcases hone with"));
  check("contradiction confined to one-bit branch",input.source.indexOf("exact False.elim")>input.source.indexOf("rcases hone with"));
  check("source uses original rows without predecessor selection",!/\b(actual_predecessor|columnSum|ofNatLE|Nat\.digits|actual196_)\b/.test(input.source));
  const conclusion=raw.slice(raw.indexOf(" :\n")+4).trim(),em="∃ a c h : Nat,",ei=conclusion.indexOf(em);
  check("three existing zero-bit witnesses retained",ei>=0);
  const outer=splitTop(conclusion.slice(0,ei)),inner=splitTop(conclusion.slice(ei+em.length)),fields=outer.concat(inner);
  check("nineteen complete output predicates",outer.length===12&&inner.length===7&&fields.length===19);
  check("field transport map exact order/completeness",JSON.stringify(fields.map(compact))===JSON.stringify(input.field_transport.map(x=>compact(x.output))));
  for(const field of input.field_transport){
    check("provider field "+field.id+" is actually present",compact(rp.raw_public_type).includes(compact(field.provider_expression)));
    check("output field "+field.id+" is actually present",fields.some(x=>compact(x)===compact(field.output)));
  }
  for(const pr of input.projections){
    const m=pr.equality.match(/^\[([\s\S]*)\] = \[([\s\S]*)\]$/);
    if(!m)throw Error("Invalid list equality map");
    const left=m[1].split(","),right=m[2].split(","),derived=left[pr.index].trim()+" = "+right[pr.index].trim();
    check("projection "+pr.name+" exact coordinate",compact(derived)===compact(pr.result)&&left.length===right.length);
    check("projection "+pr.name+" actual provider array",compact(rp.raw_public_type).includes(compact(pr.equality)));
    check("projection "+pr.name+" exact typed proof",compact(input.source).includes(compact("have "+pr.name+" : "+pr.result+" := "+projection(pr.source,pr.index))));
  }
  check("actual q carry zero derived by transitivity",input.source.includes("hq3b.trans hbzero"));
  check("q prefix rewrites only b=0 arithmetic",input.source.includes("simpa only [hbzero,Nat.mul_zero,Nat.add_zero] using hqp"));
  check("q low array retains all four coordinates",input.source.includes("simpa only [hbzero] using hql"));
  check("full zero-bit v arrays/bits/corner returned",compact(input.source).includes(compact("hqh,a,c,h,ha,hc,hh,hvp,hvl,hvh,hcorner")));
  const old=rp.raw_public_type,bs=old.indexOf("∃ a c h : Nat,"),be=old.indexOf(" ∨",bs),oldZeroTail=old.slice(bs,be).trim().slice(0,-1);
  check("entire old zero-bit existential profile preserved",compact(oldZeroTail)===compact(conclusion.slice(ei)));
  const delta=input.type_selection.replacement;
  check("exact old type for selection delta",input.type_selection.before_full_raw_type===rp.raw_public_type);
  check("exact new type for selection delta",input.type_selection.after_full_raw_type===raw);
  check("type selection complete forward",rp.raw_public_type.replace(delta.before,delta.after)===raw);
  check("type selection complete inverse",raw.replace(delta.after,delta.before)===rp.raw_public_type);
  check("unchanged common eight-field prefix",raw.startsWith(input.type_selection.common_eight_field_prefix)&&rp.raw_public_type.startsWith(input.type_selection.common_eight_field_prefix));
  check("original cover remains unedited",input.type_selection.original_b1_cover_edited===false);
  check("actual ownership claim read back",input.ownership.claim.exact===true&&input.ownership.claim.readback.body===input.ownership.claim.body);
  check("candidate pending independent and native review",input.api.independent_source_approval===false&&input.api.native_acceptance===false);
  check("direct provider native status not inflated",input.dependency_status.direct_providers.every(x=>x.native_acceptance===false&&x.source_review==="PASS"));
  check("clock custody remains unresolved",input.dependency_status.clock.portable_original_object_custody==="UNRESOLVED"&&input.dependency_status.clock.new_acquisition_requested===false);
  check("accepted boundary reused without new intake",input.dependency_status.boundary.already_in_current_old6_closure===true&&input.dependency_status.boundary.new_intake_required===false);
  check("current native six scope unchanged",input.dependency_status.native_scope.selected_in_current_six_full10===false&&input.dependency_status.native_scope.scope_changed===false);
  check("actual-history adapter ownership retained",input.dependency_status.actual_history_adapter.imported_or_reselected_here===false);
  check("author/provider authorship disclosed",input.participation.provider_source_author.includes("same author")&&input.participation.current_independent_review.includes("PENDING"));
  check("no new scalar or copied provider proof",input.participation.new_scalar_proofs===0&&input.participation.new_scalar_enumerations===0&&input.participation.copied_provider_proof_bodies===0);
  check("native/original/binary/intake/ref counters zero",["native_commands","scalar_enumerations","accepted_proof_reexecutions","original_endpoint_requests","binary_reads","intake_or_validator_invocations","ref_actions"].every(k=>input.dependency_status[k]===0));
  return {schema:"p196-selected-third-author-static-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,blockers:checks.filter(x=>!x.pass).map(x=>x.name),new_scalar_enumerations:0,native_execution:false,intake_or_validator_execution:false};
}
