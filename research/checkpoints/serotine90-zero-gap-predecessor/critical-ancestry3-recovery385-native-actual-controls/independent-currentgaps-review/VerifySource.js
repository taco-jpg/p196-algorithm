/* Independent source-only review. This checker never invokes any selected actual reader,
   decoder, source builder, native process or historical gate. Complete frozen bodies are data. */
function reviewRecovery385NativeActualSource(I,U) {
  const checks=[];
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const ok=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?
    Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const eq=(a,b,m)=>ok(JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),m);
  const pin=r=>{
    if(!r||!Number.isSafeInteger(r.bytes)||r.bytes<0||!/^[0-9a-f]{64}$/.test(r.sha256))throw Error("Invalid source record");
    const g=r.computed_git_blob||r.git_blob;
    if(!/^[0-9a-f]{40}$/.test(g)||(r.computed_git_blob&&r.git_blob&&r.computed_git_blob!==r.git_blob))throw Error("Invalid source Git aliases");
    return {bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};
  };
  const pinned=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
  const seen=new Map();
  function body(w,label,expected) {
    ok(w&&typeof w.body==="string"&&w.record,label+" complete body");
    const p=pin(w.record);
    if(expected)ok(p.computed_git_blob===expected,label+" exact selected Git");
    const old=seen.get(p.computed_git_blob);
    if(old!==undefined)ok(old===w.body,label+" duplicate body exact");
    else {
      U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),p,label);
      checks.push(label+" UTF-8/bytes/Git/SHA exact");seen.set(p.computed_git_blob,w.body);
    }
    return w.body;
  }
  const json=(w,label,expected)=>JSON.parse(body(w,label,expected));
  function wrappers(value,label) {
    if(!value||typeof value!=="object")return;
    if(typeof value.body==="string"&&value.record) {body(value,label);return;}
    for(const[k,v]of Object.entries(value))wrappers(v,label+"/"+k);
  }
  function cut(s,a,b,label) {
    const x=s.indexOf(a),y=b?s.indexOf(b,x+a.length):s.length;
    ok(x>=0&&y>x,label+" exact source boundaries");
    return s.slice(x,y);
  }
  const has=(s,t,m)=>ok(s.includes(t),m);
  const E=I.expected;
  ok(I.schema==="p196-currentgaps-recovery385-native-actual-independent-source-input-v1","Independent source input schema");
  eq(E.selected,{verifier:"effccb8c08c099b07098a923531e3070ae9e0e5b",template:"7baabd80ed7cef6b4b970cef42b3cfacd9d93b2a",contract:"27c0341f4052f9046911d9b0683fd88a8989e132",recipe:"592fd3d628b45d98b7c1bc524e366a10891f28f9"},"Review exact four selected source pins");
  eq(E.current,{native_controller:"376eda641705c9bbc5036f77544311f4a6c11a68",native_scope:"a52234ceac304b6dfc28ec571af82e3aad8d379b",native_inactive:"4e60750cb4f79e913748699daa80479d6efc93b2",host_source:"c9a8b6cac8558a1b8db63ea93bd0ee7b9808f591",host_spec:"f106f1009d1858429f966a94dc1cfb92195ca54f",authority385:"2185c8c4624c0083b922b849e1c0d425774fa139"},"Review exact six producer/authority pins");
  const A=json(I.author_input,"Complete author input","cfd867e45d85ab03842a20334b9b780a1d4b045d");
  const index=json(I.author_index,"Sole author index","503bcff46180e6f6f7b80383ca84384e4df6cb39");
  const author=json(I.author_review,"Existing author review","498e094154f144b481dd86098900f48b2b6dd86a");
  const authorChecks=json(I.author_checks,"Existing author results","e27dd1903be6997a42cef16f268031cab8ba63cb");
  wrappers(A,"Author supplied source/authority");
  ok(pin(A.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact established byte utility");
  const V=body(A.selected.verifier,"Selected native actual reader",E.selected.verifier);
  const T=json(A.selected.template,"Selected NULL template",E.selected.template);
  const C=json(A.selected.contract,"Selected interface contract",E.selected.contract);
  const recipe=json(A.selected.recipe,"Selected input recipe",E.selected.recipe);
  const oldV=body(A.donor.verifier,"Complete donor reader","92400fc6039ab48719b88249a80676694a5c2c09");
  const oldT=json(A.donor.template,"Complete donor template","17ee5ee65895259c1e61bf220f4b5ca355e9bded");
  const oldC=json(A.donor.contract,"Complete donor contract","33d76b49aa348351ccc88529dddfd0f209a26322");
  const priorPeer=json(A.donor_source_peer,"Existing independent289 source peer","daf015a05e1f234971c40c0ef5888b6d9cca966b");
  ok(priorPeer.status==="PASS_INDEPENDENT289_SOURCE_ONLY_NO_CORRECTION","Prior independent source evidence retained without rerun");
  for(const[k,v]of Object.entries(A.current))body(v,"Current "+k,E.current[k]);
  const P=A.current.native_controller.body,H=A.current.host_source.body,S=JSON.parse(A.current.native_scope.body),HS=JSON.parse(A.current.host_spec.body);
  const authority=JSON.parse(A.current.authority385.body);
  const oldScope=json(oldT.fixed_scope,"Literal old378 component scope","2954c40d8094ef00e4cf3baa2aaef87c3f2f3039");
  for(const[k,g]of Object.entries(E.source_authorities))body(A.source_authorities[k],"Existing "+k,g);
  const inv=json(A.inverse,"Whole reversible inverse","77c7bd2221a0dfe52f5bc4957b423db3225a041f");
  eq(inv.pairs.map(p=>p.name),["verifier","template","contract","recipe"],"Four exact source pairs");
  ok(inv.pair_count===4&&inv.stage_count===31&&inv.all_before_after_bodies===true&&inv.forward_and_inverse_exact===true,"Inverse declared4/31 full bodies");
  eq(inv.pairs.map(p=>p.stages.length),[28,1,1,1],"Reader28 and three complete metadata substitutions");
  let spans=0;
  for(const pair of inv.pairs) {
    body(pair.before,"Inverse "+pair.name+" before");body(pair.after,"Inverse "+pair.name+" after");
    ok(pair.before.body===A.donor[pair.name].body,"Inverse literal donor "+pair.name);
    ok(pair.after.body===A.selected[pair.name].body,"Inverse literal selected "+pair.name);
    let f=pair.before.body;
    for(const[i,s]of pair.stages.entries()){
      ok(Number.isSafeInteger(s.position)&&s.position>=0&&s.position<=f.length,"Forward position "+pair.name+"/"+i);
      ok(typeof s.old_text==="string"&&typeof s.new_text==="string"&&f.slice(s.position,s.position+s.old_text.length)===s.old_text,"Forward exact old span "+pair.name+"/"+i);
      f=f.slice(0,s.position)+s.new_text+f.slice(s.position+s.old_text.length);spans++;
    }
    ok(f===pair.after.body,"Complete forward reconstruction "+pair.name);
    for(const[i,s]of [...pair.stages].reverse().entries()){
      ok(f.slice(s.position,s.position+s.new_text.length)===s.new_text,"Reverse exact new span "+pair.name+"/"+i);
      f=f.slice(0,s.position)+s.old_text+f.slice(s.position+s.new_text.length);
    }
    ok(f===pair.before.body,"Complete reverse reconstruction "+pair.name);
  }
  ok(spans===31,"All31 actual reversible positioned spans");
  for(const[k,g]of Object.entries(E.selected)){
    pinned(index.selected[k],A.selected[k].record,"Author index selected "+k);
    pinned(author.selected[k],A.selected[k].record,"Author review selected "+k);
    pinned(authorChecks.selected[k],A.selected[k].record,"Author recorded394 selected "+k);
    ok(index.publication.files.some(r=>pin(r.record).computed_git_blob===g),"Exact publication row "+k);
  }
  pinned(index.source_gate.input,I.author_input.record,"Complete author input selected by index");
  pinned(index.source_gate.checks,I.author_checks.record,"Existing author checks selected by index");
  pinned(index.author_review,I.author_review.record,"Author review selected by index");
  ok(authorChecks.status==="PASS_SOURCE_ONLY_NO_ACTUAL_INVOCATION"&&authorChecks.check_count===394&&authorChecks.checks.length===394,"Recorded author394 evidence, not re-executed");
  ok(index.source_gate.selected_invocations===1,"Recorded author selected invocation count");
  eq(Object.values(author.operations),Object.values(author.operations).map(()=>0),"Author report operations all zero");
  eq(Object.values(A.operations),Object.values(A.operations).map(()=>0),"Complete author input actual operations all zero");
  eq(Object.values(I.operations),Object.values(I.operations).map(()=>0),"Independent review forbidden operations all zero");
  ok(T.schema==="p196-critical-ancestry3-recovery385-actual-input-v1"&&T.status==="SOURCE_ONLY_CURRENT_EXECUTION_NULL","Exact future actual template schema/status");
  eq(Object.keys(T.external_expected),E.external_fields,"Exact22 external field names/order");
  ok(E.external_fields.length===22&&Object.values(T.external_expected).every(v=>v===null),"All22 current external values remain NULL");
  eq(T.raw_files,{},"No current raw file or fixture supplied");
  pinned(T.source_verifier,A.selected.verifier.record,"Template selects whole exact reader");
  ok(T.source_entry==="verifyCriticalAncestry3Recovery385Actual","Exact actual entry name");
  pinned(C.verifier,A.selected.verifier.record,"Contract selects reader");
  pinned(C.input_template,A.selected.template.record,"Contract selects template");
  pinned(recipe.verifier,A.selected.verifier.record,"Recipe selects reader");
  pinned(recipe.input_template,A.selected.template.record,"Recipe selects template");
  ok(C.entry===recipe.entry&&C.entry==="verifyCriticalAncestry3Recovery385Actual(input,U)","Contract/recipe entry joins");
  eq(C.future_fields,E.external_fields,"Contract exact future field list");
  ok(C.future_field_count===22&&C.future_fields_all_null===true&&C.raw_files_empty===true,"Contract future absence truthfully recorded");
  for(const[k,v]of Object.entries(T).filter(([k])=>k.startsWith("fixed_")))body(v,"Template "+k);
  const fixedJoins={fixed_scope:"native_scope",fixed_binding_template:"native_inactive",fixed_recovery385_host_spec:"host_spec",fixed_recovery385_authority:"authority385"};
  for(const[k,role]of Object.entries(fixedJoins)){
    pinned(T[k].record,A.current[role].record,"Template exact fixed role "+k);
    ok(T[k].body===A.current[role].body,"Template whole exact fixed body "+k);
  }
  for(const k of Object.keys(oldT).filter(k=>k.startsWith("fixed_")&&!own(fixedJoins,k))){
    ok(T[k].body===oldT[k].body,"Historical wrapper remains literal "+k);
    pinned(T[k].record,oldT[k].record,"Historical wrapper byte identity "+k);
  }
  const counts={fresh_modules:3,new_full_endpoints:6,explicit_arguments:27,source_compiles:3,same_object_replays:3,full_audit_files:3,native_stages:9,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:6,initial_context_objects:1,initial_context_files:8,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:27,supplemental_explicit_arguments:0,full_audit_examples:6};
  eq(S.counts,counts,"Exact strict three/six/27/nine context counts");
  eq(HS.component.native_counts,S.counts,"Outer producer exact same native counts");
  eq(S.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[6,6],[5,5,0],[5]],"All full6/6/5/5/0/5 interfaces");
  eq(S.targets.map(t=>t.prior_native_attempts),[2,0,0],"Logical module prior attempts2/0/0");
  eq(S.targets.map(t=>t.selected_source_native_attempts??0),[0,0,0],"Selected source bytes have no accepted native attempt");
  ok(S.targets.every(t=>t.source_native_acceptance===null),"No selected source acceptance invented");
  const exactSources=["70753793a21b5387db94a3e9893a549d782b6ec3","9cee5f34b621bf38ed279e395b10b9eaa441e5e6","3f403e842587902872ffb61583aad0b5845b1b0e"];
  const exactAudits=["6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0","0fcd49d085605f731d8e74ec02538bedc2262489","7bce6088a565365d6685945c2973455cf070bc16"];
  for(const[i,t]of S.targets.entries()){
    ok(pin(t.source).computed_git_blob===exactSources[i]&&pin(t.audit).computed_git_blob===exactAudits[i],"Exact source/audit selection "+i);
    for(const k of ["module","endpoints","full_statements","supplemental_statements","source_axiom_endpoints","audit_axiom_endpoints","imports","audit_examples","audit_example_arities","primary_explicit_arguments"])eq(t[k],oldScope.targets[i][k],"Unchanged whole public interface "+i+"/"+k);
    eq(t.full_statements.map(s=>s.endpoint),t.endpoints,"Complete endpoint/header order "+i);
    for(const [j,s]of t.full_statements.entries()){
      ok(s.argument_names.length===s.explicit_arguments&&s.arguments.length===s.explicit_arguments,"Full binder/argument count "+i+"/"+j);
      ok(typeof s.public_header==="string"&&typeof s.full_block==="string"&&s.full_block.includes(s.full_call),"Complete public and imported-audit caller "+i+"/"+j);
      ok(s.audit_git_blob===exactAudits[i],"Full interface binds exact imported audit "+i+"/"+j);
    }
    eq(t.supplemental_statements,[],"No supplemental target "+i);
  }
  eq(S.foundation_context,oldScope.foundation_context,"Only same accepted Foundation pair");
  eq(Object.keys(S.foundation_context).sort(),["P196/Foundations/LychrelDigitSums.lean","P196/Foundations/LychrelDigitSums.olean"],"Strict two old project files");
  ok(pin(S.foundation.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2","Exact accepted Foundation source");
  ok(pin(S.foundation.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Exact accepted R95 Foundation object");
  eq(S.runtime,oldScope.runtime,"Exact R95 runtime unchanged");
  eq(S.allowed_axioms,oldScope.allowed_axioms,"Allowed standard axioms unchanged");
  eq(S.limits,oldScope.limits,"Original1800/8GiB/oneCPU/native stream bounds unchanged");
  eq(S.native_group_caps,E.caps,"Same1200 cumulative group cap");
  eq(S.prior_native_costs,E.prior,"Cumulative attempts2/wall171/CPU144");
  eq(S.retry_history,oldScope.retry_history,"Whole historical378 scope history remains literal");
  eq(S.retry_history385.previous_history,S.retry_history,"New history retains exact previous history");
  eq(S.retry_history385.previous_charged_native_costs,E.previous_prior,"Separate historical1/154/141 charge");
  eq(S.retry_history385.current_charged_native_costs,E.current_charge,"Separate385 ceiling1/17/3 charge");
  eq(S.retry_history385.charged_prior_native_costs,E.prior,"Additive history exact cumulative debit");
  eq(S.retry_history385.remaining_native_budget,E.remaining,"Remaining1029/1056 before current native");
  eq({attempts:E.previous_prior.attempts+E.current_charge.attempts,wall_seconds:E.previous_prior.wall_seconds+E.current_charge.wall_seconds,cpu_seconds:E.previous_prior.cpu_seconds+E.current_charge.cpu_seconds},E.prior,"No retry count or resource reset");
  eq({wall_seconds:E.caps.wall_seconds-E.prior.wall_seconds,cpu_seconds:E.caps.cpu_seconds-E.prior.cpu_seconds},E.remaining,"Exact cumulative remaining arithmetic");
  eq(C.charged_prior,E.prior,"Contract same cumulative debit");
  eq(C.cumulative_caps,E.caps,"Contract same cumulative caps");
  eq(C.remaining_caps,E.remaining,"Contract exact remaining allowance");
  ok(C.charged_integers_are_measurements===false,"Charges are not represented as measurements");
  ok(authority.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&authority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Exact final385 historical authority schema/state");
  eq(authority.charged_prior_native_costs,E.prior,"Root authority cumulative charge");
  eq(authority.previous_charged_native_costs,E.previous_prior,"Root authority previous charge");
  eq(authority.current_charged_native_costs,E.current_charge,"Root authority current charge");
  eq(authority.remaining_native_budget,E.remaining,"Root authority remaining resources");
  eq(authority.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"Exact385 measured decimal strings");
  wrappers(authority.originals,"Whole genuine historical385 original");
  const root385=json(authority.originals.root_failure_review,"Pinned authored Root385","6714be867da4263c300831265cbe31e0eeba480c");
  const peer385=json(authority.originals.independent_failure_review,"Pinned authored peer385","56ffbc814138899d6b5ffed90c0c5030bbaca62d");
  eq(root385.execution,authority.execution,"Historical Root same genuine385 execution");
  eq(peer385.execution,authority.execution,"Historical peer same genuine385 execution");
  ok(root385.status==="GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"&&peer385.status==="INDEPENDENT_VALIDATED_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NEW_ADMISSION","Both historical reports grant no native admission");
  const genuine=U.parseLosslessJSON(authority.originals.attempt_result.body).value;
  const token=x=>typeof x==="number"?String(x):x.source;
  eq([token(genuine.native_costs.current_wall_seconds),token(genuine.native_costs.current_measured_child_cpu_seconds)],["16.754325733","2.8510519999999997"],"Historical actual-native numeric lexemes remain lossless");
  const ceil=s=>{const m=/^(\d+)\.(\d+)$/.exec(s);if(!m)throw Error("Exact decimal expected");return Number(BigInt(m[1])+(BigInt(m[2])>0n?1n:0n));};
  eq([ceil(authority.measured_cost_lexemes.wall_seconds),ceil(authority.measured_cost_lexemes.measured_child_cpu_seconds)],[17,3],"Exact positive decimal ceiling derivation");
  eq(genuine.prior_native_costs,E.previous_prior,"Actual385 attempt inherited old378 charge once");
  eq(genuine.accepted_fresh_modules,{},"Historical385 admitted no fresh module");
  eq(genuine.present_fresh_objects,{},"Historical385 supplied no fresh object");
  eq(HS.parent.artifact,E.physical385_artifact,"Frozen sole current physical385 artifact descriptor");
  eq(HS.parent.artifact,{id:authority.artifact.id,bytes:authority.artifact.bytes,sha256:authority.artifact.sha256},"Host descriptor equals genuine Root385 authority");
  eq(C.current_carrier.artifact,E.physical385_artifact,"Actual-reader contract physical385 descriptor");
  eq(C.current_carrier.virtual_ancestors,[382,378,376],"Virtual historical ancestry stays separate");
  pinned(HS.parent.root_recovery_authority_record,A.current.authority385.record,"Parent Root authority join");
  pinned(HS.parent.primary_binding_record,authority.primary_binding_record,"Original385 whole primary binding join");
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt"])eq(HS.parent[key],authority.execution[key],"Parent genuine past execution "+key);
  pinned(HS.component.controller,A.current.native_controller.record,"Host exact native controller");
  pinned(HS.component.scope,A.current.native_scope.record,"Host exact native scope");
  pinned(HS.component.inactive_binding,A.current.native_inactive.record,"Host exact inactive native template");
  const copySource=cut(H,'copy = {"schema":','\n        raw = h.json_bytes(copy)',"Literal current copy constructor");
  const producerCopyFields=[...copySource.matchAll(/"([A-Za-z_][A-Za-z0-9_]*)"\s*:/g)].map(m=>m[1]).concat(["source_commit","base_commit","run_id","job_id","attempt"]).sort();
  ok(new Set(producerCopyFields).size===43&&producerCopyFields.length===43,"Literal producer emits exact43 distinct copy keys");
  const cm=/keys\(copy,(\[[^\n]*\]),"Literal recovery385 Foundation-copy fields"\);/.exec(V);
  ok(cm,"Reader explicit exact copy-key guard");
  const readerCopyFields=JSON.parse(cm[1]).sort();
  eq(readerCopyFields,producerCopyFields,"Whole producer43 equals reader43");
  eq([...C.copy_original_fields].sort(),producerCopyFields,"Contract43 equals producer and reader");
  ok(C.copy_original_field_count===43,"Contract copy field count43");
  eq(readerCopyFields.filter(k=>!oldC.copy_original_fields.includes(k)).sort(),["retained382_primary_binding_record","retained382_record","retained382_recovery_authority_record","retained382_virtual"],"Only four new virtual382 copy fields");
  has(copySource,'"current_carrier_record":native_pin(self.archive_record)',"Copy identifies physical385 file");
  has(copySource,'"current_native_prior_attempts":2',"Copy current logical attempts2");
  has(H,'whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])',"Native binding names current physical archive file");
  eq(HS.paths.archive,"original/current385-primary.zip","Producer exact physical385 custody member");
  has(V,'e.runner_temp+"/"+recoverySpec.paths.output_directory+"/"+recoverySpec.paths.archive',"Reader exact current385 physical custody path");
  has(V,'pinned(binding.current_carrier_record,e.current_carrier_expected',"Binding joins external whole physical carrier");
  has(V,'pinned(copy.current_carrier_record,binding.current_carrier_record',"Copy joins same physical current binding");
  has(V,'pinned(copy.retained382_record,recoveryAuthority.retained382_record',"Virtual382 copy joins actual past authority");
  has(V,'pinned(copy.retained382_primary_binding_record,virtual382.primary_binding_record',"Virtual382 primary binding distinct");
  has(V,'pinned(copy.retained382_recovery_authority_record,input.fixed_recovery382_authority.record',"Virtual382 Root authority distinct");
  has(V,'copy.retained382_virtual===true',"Virtual382 is not substituted for actual carrier file");
  for(const old of ["retained378_record","retained378_primary_binding_record","retained378_recovery_authority_record","retained_companion_record","companion_manifest_record"])has(V,"copy."+old,"Preserved older copy field "+old);
  eq(HS.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two separate genuine binding/copy filenames");
  ok(HS.host_binding_export.prefix==="ANCESTRY3_HOST_BINDING"&&HS.host_binding_export.first_transfer_id===9100000000&&HS.host_binding_export.maximum_files===2,"Literal separate export prefix/two transfer IDs");
  ok(HS.host_binding_export.native_raw_members_added===0,"Separate exporter does not widen native67");
  eq(C.separate_export.members,HS.host_binding_export.members,"Contract separate-original filename join");
  eq(C.separate_export.transfer_ids,[9100000000,9100000001],"Contract transfer IDs exact");
  const compilerNames=["compiler-before-native","compiler-after-native"],stages=[];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)stages.push(String(3*i+j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]);
  eq(stages,S.output_contract.native_stage_prefixes,"Exact serial native01..09 compile/replay/audit schedule");
  const members=[];
  for(const n of [compilerNames[0],...stages,compilerNames[1]]){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  members.push(...S.output_contract.extra_native_members);
  ok(members.length===67&&new Set(members).size===67&&S.output_contract.success_raw_members===67,"Derived67 exact native original names, without constructing an actual fixture");
  eq(S.output_contract.extra_native_members,["critical-ancestry3-foundation-validation.json","critical-ancestry3-acceptance.json","attempt-result.json"],"Exact three native extras");
  eq(S.output_contract,oldScope.output_contract,"Native67 protocol remains literal");
  const unchangedCore=cut(V,"const stageRows=[]","  const common={","Selected native raw/process/context core");
  const oldCore=cut(oldV,"const stageRows=[]","  const common={","Donor native raw/process/context core");
  ok(unchangedCore===oldCore,"Native raw67/commands/process/axioms/serial epochs/two compilers byte-literal");
  const tail=cut(V,"  require(obj(attempt.accepted_fresh_modules)",null,"Selected admission tail");
  const oldTail=cut(oldV,"  require(obj(attempt.accepted_fresh_modules)",null,"Donor admission tail");
  ok(tail===oldTail,"Partial diagnostics and complete six-endpoint admission body byte-literal");
  const helpers=cut(V,"  const require =","  require(obj(input)","Selected primitive helpers");
  ok(helpers===cut(oldV,"  const require =","  require(obj(input)","Donor primitive helpers"),"Byte/numeric/epoch primitives remain literal");
  for(const literal of [
    'return U.parseLosslessJSON(body);','U.equalLosslessValues(a, b)',
    'Number.isSafeInteger(x) && !Object.is(x, -0)','BigInt(m[2] + (m[3] || ""))',
    '["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"]',
    'same(prior,{attempts:2,wall_seconds:171,cpu_seconds:144}',
    'const prior378={attempts:1,wall_seconds:154,cpu_seconds:141}',
    'same(r.prior_native_history,scope.retry_history',
    'same(r.current_retry_native_history,scope.retry_history385',
    'r.prior_wall_seconds===171&&r.prior_cpu_seconds===144',
    'copy.current_native_prior_attempts===2',
    'binding.current_native_prior_attempts===2'
  ])has(V,literal,"Exact reader primitive/history guard "+literal);
  for(const literal of ['"prior_native_history": self.scope["retry_history"]','"current_retry_native_history": self.scope["retry_history385"]','"prior_wall_seconds": self.scope["prior_native_costs"]["wall_seconds"]','"prior_cpu_seconds": self.scope["prior_native_costs"]["cpu_seconds"]','"wall_cap_seconds": 1200, "cpu_cap_seconds": 1200'])has(P,literal,"Producer history/cost field "+literal);
  for(const literal of [
    'checkCosts(a.native_costs,"Acceptance",true)',
    'keys(observedCompilers,["before-native","after-native"]',
    'attempted.length===9&&Object.values(stages).every(r=>r.status==="PASS")',
    'full_component_admission:false',
    'full_host_or_archive_admission:false',
    'native_processes_executed_by_verifier:0',
    'host_custody_or_archive_authenticated_by_this_verifier:false',
    'binary_payloads_acquired_or_authenticated_by_this_verifier:false'
  ])has(V,literal,"Admission boundary "+literal);
  ok(!/\b(?:fetch|require\.resolve|spawn|execFile|eval)\s*\(/.test(V),"Actual reader has no network/native/eval execution path");
  ok(I.authorship_disclosure.reviewer_authored_recovery385_outer_host===true&&I.authorship_disclosure.reviewer_did_not_author_this_native_reader_delta===true,"Producer authorship and reader-review independence disclosed");
  return {
    schema:"p196-currentgaps-recovery385-native-actual-independent-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NO_SELECTED_SOURCE_CORRECTION",
    check_count:checks.length,checks,
    selected:Object.fromEntries(Object.entries(A.selected).map(([k,w])=>[k,pin(w.record)])),
    selected_producer:Object.fromEntries(Object.entries(A.current).map(([k,w])=>[k,pin(w.record)])),
    complete_author_input:pin(I.author_input.record),author_index:pin(I.author_index.record),
    inverse:pin(A.inverse.record),inverse_shape:{pairs:4,spans:31,reader_spans:28,forward_and_reverse_exact:true},
    reused_author394_without_rerun:true,reused_donor289_without_rerun:true,
    native_scope:{modules:3,full_endpoints:6,arguments:27,arities:[6,6,5,5,0,5],native_stages:9,compiler_observations:2,native_originals:67,separate_originals:2,parent_context:[1,2],initial_context:[1,8],final_context:[4,11]},
    native_success_member_names:members,copy_fields:producerCopyFields,
    charged_prior:E.prior,old378_charge:E.previous_prior,current385_charge:E.current_charge,remaining:E.remaining,
    current_external_count:22,current_external_all_null:true,raw_files_empty:true,
    complete_unique_authenticated_bodies:seen.size,
    source_semantics_only:true,source_correction:null,current_native_admission:false,
    operations:I.operations,authorship_disclosure:I.authorship_disclosure
  };
}
