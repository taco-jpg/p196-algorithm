function validateUpperProjectionSourcePacket(p, hash) {
  "use strict";
  const checks=[];
  const ok=(label,value)=>{checks.push({label,pass:value===true});if(value!==true)throw Error(label);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const shape=x=>x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256);
  const source=p.source_text,contract=JSON.parse(p.contract_text),binding=JSON.parse(p.binding_text),api=JSON.parse(p.api_text),fixed=api.fixed_inputs;
  for(const [name,text] of [["source",source],["contract",p.contract_text],["binding",p.binding_text],["api",p.api_text]]){
    ok(name+" complete identity",sameId(hash.id(text),p.identities[name]));
    ok(name+" actual full readback",p.readbacks[name].full_text_equal===true&&sameId(p.readbacks[name].identity,p.identities[name]));
  }
  ok("API source identity",sameId(api.subject,p.identities.source));
  ok("Contract source identity",sameId(contract.subject.identity,p.identities.source));
  ok("Pending binding source identity",sameId(binding.program,p.identities.source));
  ok("Complete contract text",api.complete_contract.text===p.contract_text&&sameId(api.complete_contract.identity,p.identities.contract));
  ok("Complete pending binding text",api.pending_binding.text===p.binding_text&&sameId(api.pending_binding.identity,p.identities.binding));
  ok("No source terminal newline",!source.endsWith("\n"));
  ok("Named subject header",source.startsWith("function projectSavedUpperContextFactors(input, hash) {"));
  ok("Subject is uninvoked",api.actions.subject_body_invocations===0&&contract.execution_boundary.projector_body_invocations===0&&binding.readiness.source_body_invocations===0);
  ok("Only parse constructor was used",api.actions.parse_only.status==="JavaScript parse-only PASS"&&api.actions.parse_only.constructor_calls===1&&api.actions.parse_only.constructor_body_calls===0&&api.actions.parse_only.projector_body_calls===0&&sameId(api.actions.parse_only.source,p.identities.source));
  ok("Pending binding is not executable",binding.status==="SOURCE_ONLY_PENDING_INDEPENDENT_PEER_NOT_READY"&&binding.projector_independent_peer===null&&binding.readiness.independent_peer_complete===false&&binding.readiness.root_invocation_intent_created===false);
  ok("Runtime requires ready binding",source.includes('binding.status==="FROZEN_ROOT_INVOCATION"')&&source.includes('idShape(binding.projector_independent_peer,"Completed projector peer required")'));
  ok("Input graph and result whole blobs not invented",binding.graph_whole_blob_created===false&&binding.upper_result_whole_blob_created===false&&contract.authority.graph_whole_git_blob_created===false&&contract.authority.upper_whole_git_blob_created===false);
  for(const name of ["graph","graph_transport","upper_result","upper_result_transport","upper_factor_program","saved13","saved35","saved57","base_graph","origin_graph","structural_reference","hash_helper"]){
    ok("Fixed pending binding "+name,sameId(binding[name],fixed[name])&&shape(fixed[name]));
    ok("Source literal fixed pin "+name,source.includes('"'+name+'":'+JSON.stringify(fixed[name])));
  }
  ok("All operational sources complete",api.full_operational_sources.length===4);
  const owners=new Map();
  for(const s of api.full_operational_sources){ok("Full source "+s.name,sameId(hash.id(s.text),s.identity));owners.set(s.identity.git_blob,s);}
  ok("Exact new full source",owners.get(api.subject.git_blob).text===source);
  ok("Original upper producer held",owners.has(fixed.upper_factor_program.git_blob));
  ok("Old projector held only as reference",owners.has(fixed.structural_reference.git_blob));
  for(const c of api.contract_captures){
    const owner=owners.get(c.owner.git_blob);
    ok("Capture owner "+c.label,!!owner&&sameId(owner.identity,c.owner));
    ok("Literal source span "+c.label,owner.text.slice(c.start_offset,c.end_offset)===c.text);
  }
  ok("Complete24 declared source captures",api.contract_captures.length===24);
  const functions=[...source.matchAll(/\bfunction\s+([A-Za-z0-9_]+)\s*\(([^)]*)\)/g)].map(m=>({name:m[1],header:m[0],start_offset:m.index}));
  ok("All23 named functions captured",functions.length===23&&api.body_functions.length===23);
  functions.forEach((f,i)=>ok("Function exact header "+f.name,f.name===api.body_functions[i].name&&f.header===api.body_functions[i].header&&f.start_offset===api.body_functions[i].start_offset&&api.body_functions[i].invocations===0));
  ok("No supplied subject code execution",!/\b(?:eval|Function|fetch|require|setTimeout|setInterval)\s*\(/.test(source)&&!/\b(?:tools|process|globalThis|console)\s*\./.test(source));
  ok("No scalar or inverse implementation",!/\b(?:digits|aligned|exitCarry|prefixSeamPad|inverse|terminal16ExactPrefixPossible|inspectSource|factorUpperOriginalOccurrences|projectSavedFiveSevenJointOrigins)\s*\(/.test(source));
  ok("No scalar modulo/floor",!source.includes("Math.floor")&&!/\s%\s/.test(source));
  const fragments=[
    ['Exact input schema','graph.schema==="p196-q7-q5-q3-q1-saved-factor-graph-projection/v1"'],
    ['Exact upper schema','upper.schema==="p196-v-q9-q11-q13-original-occurrence-factors/v1"'],
    ['All original upper coordinates','same(saved.C_positions,at(cm,ci))&&same(saved.D_positions,at(dm,di))&&same(saved.Z_positions,at(zm,zi))'],
    ['Complete pair references','pairRefs(p79,vs,ns,saved.factor79_pair_indices,saved.id);pairRefs(p911,ns,es,saved.factor911_pair_indices,saved.id);pairRefs(p1113,es,cs,saved.factor1113_pair_indices,saved.id);'],
    ['Saved Boolean forward path','rn=ns.filter(n=>vs.some(v=>allow(p79,v,n))),re=es.filter(e=>rn.some(n=>allow(p911,n,e))),rc=cs.filter(t=>re.some(e=>allow(p1113,e,t)))'],
    ['Saved Boolean backward path','se=re.filter(e=>rc.some(t=>allow(p1113,e,t))),sn=rn.filter(n=>se.some(e=>allow(p911,n,e))),sv=vs.filter(v=>sn.some(n=>allow(p79,v,n)))'],
    ['Literal saved supported V list','same(saved.supported_v_keys,sv)'],
    ['Same V lower child selection','for(const s of liveV){const r=low57.get(s);'],
    ['Same Q5 lower child selection','for(const s of liveF){const r=low35.get(s);'],
    ['Q1 exact whole record retention','if(retainedQ1.has(q.index))output1.set(q.index,q)'],
    ['Q1 identity assertion','q===Q1.get(q.index)'],
    ['Contextual canonical-position mapping','canonicalZPosition.get(key([d.q9_query,oldPosition]))'],
    ['Complete original context retained','original_context:ctx'],
    ['Exact context-specific V keys','contextual_V_original_keys:ctx.supported_v_keys'],
    ['Explicit contextual version','schema:"p196-contextual-D-Z-to-canonical-Q9/v1"'],
    ['No legacy cache claim','old_complete_cache_invariant:false'],
    ['No legacy consumer compatibility','compatible_with_legacy_complete_cache_consumer:false'],
    ['New graph schema','schema:"p196-six-factor-contextual-necessary-graph/v1"'],
    ['Contextual root reachability','for(const z of d.Z)reachable.Q7.add(z.q7_query)'],
    ['All root-reachable sets checked','"Exact root-reachable query projection "+name'],
    ['Current position retained','position_in_graph64710:v.output_link_position'],
    ['Separate Q9 kept coordinate','n.original_kept_position===n.key[1]&&n.original_raw_ordinal===null'],
    ['Separate Q11 raw coordinate','e.original_raw_ordinal===e.key[1]&&nat(e.retained_position)'],
    ['Separate Q13 raw coordinate','c.original_raw_ordinal===c.key[1]&&nat(c.retained_position)'],
    ['Same original Q3 history','q.retained_endpoint_indices[i]===old.retained_endpoint_indices[p.retained_endpoint_positions[i]]'],
    ['Full pre-projection graph required','pre_projection_graph:{identity:PIN.graph,transport:PIN.graph_transport,whole_git_blob_created:false,complete_unmodified:true,required:true}'],
    ['All pair decisions remain required','includes_all_allowed_and_rejected_pairs:true'],
    ['No marginal substitution','no_marginal_substitution:true,no_cross_level_endpoint_equality:true'],
    ['No orphan global impossibility','Q1_orphan_removal_is_not_global_impossibility:true']
  ];
  for(const [name,text]of fragments)ok(name,source.includes(text));
  for(const field of ["existing_one_three","existing_three_five_one","existing_five_seven","upper_seven_nine","upper_nine_eleven","upper_eleven_thirteen"])ok("Mandatory factor field "+field,source.includes("      "+field+":"));
  ok("All six factors in contract",contract.output_contract.six_factors.length===6&&contract.output_contract.six_factors.every(x=>x.required===true&&x.complete_unmodified===true));
  ok("No hardcoded diagnostic count premise",!/(?:===|!==|<=|>=)\s*(?:2189|22408|2132)\b/.test(source));
  ok("Input record shape captures remain full",api.literal_context_sample.text.length>0&&sameId(hash.id(api.literal_context_sample.text),api.literal_context_sample.identity));
  for(const m of api.input_transport_manifests){
    ok("Manifest full text "+m.role,sameId(hash.id(m.text),m.identity));
    const obj=JSON.parse(m.text),isGraph=m.role==="graph64710",expected=isGraph?fixed.graph:fixed.upper_result,parts=isGraph?obj.ordered_parts:obj.parts;
    ok("Manifest whole identity "+m.role,sameId(obj.complete,expected));
    ok("Manifest uncreated whole "+m.role,(isGraph?obj.complete_blob_created:obj.whole_blob_created)===false);
    let end=0;
    parts.forEach((part,i)=>{ok("Manifest ordered part "+m.role+"/"+i,part.index===i&&part.start===end&&part.end===part.start+part.bytes&&shape(part));end=part.end;});
    ok("Manifest full byte interval "+m.role,end===expected.bytes);
    ok("Manifest exact part count "+m.role,parts.length===(isGraph?11:53));
  }
  ok("Source route count",api.source_routes.length===5);
  ok("Ordinary runtime contracts complete",api.standard_runtime_contracts.length===14);
  ok("Accepted upper predicate joins adopted",api.adopted_factor_authority.accepted_predicate_joins.length===3);
  ok("Previous upper peer adopted",api.adopted_factor_authority.peer.checks===299&&api.adopted_factor_authority.peer.source_unchanged===true);
  return {schema:"p196-saved-upper-context-projector-static-validation/v1",status:"PASS_STATIC_SOURCE_API_CUSTODY_ONLY",subject:p.identities.source,contract:p.identities.contract,binding:p.identities.binding,api:p.identities.api,checks,passed:checks.length,total:checks.length,actions:{static_validator_calls:1,new_projector_calls:0,old_projector_calls:0,factor_calls:0,predicate_calls:0,inverse_checker_calls:0,synthetic_tests:0,Lean_native_calls:0},qualification:"Static text, metadata, exact identity and source/API joins only. This validator does not invoke any subject function, reconstruct either large input, or establish empirical output counts."};
}