function checkFinite196Native38AdopterPacket(input,H){
  const checks=[],add=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error("Native38 static packet: "+name);},eq=(name,a,b)=>add(name,H.equal(a,b));
  const D=input.documents,whole=(name,w)=>{add(name+" wrapper",w&&typeof w.raw==="string"&&w.pin);eq(name+" whole identity",H.textPin(w.raw),w.pin);return w;};
  for(const [k,w] of Object.entries(D))whole(k,w);
  const B=JSON.parse(D.bindings.raw),iv=JSON.parse(D.inverse.raw),map=JSON.parse(D.input_map.raw),expected=JSON.parse(D.validation_checks.raw);
  eq("source binding",iv.after,D.source.pin);eq("prior source binding",iv.before,D.prior_source.pin);eq("retained prefix binding",iv.retained_validation_prefix,D.retained_prefix.pin);eq("binding identity",iv.bindings,D.bindings.pin);
  const pos=D.prior_source.raw.indexOf(iv.retained_rule.declaration_before);
  eq("original main boundary",pos,iv.old_main_utf16_offset);eq("whole original main",D.prior_source.raw.slice(pos),iv.old_main);
  const retained=D.prior_source.raw.slice(0,pos)+iv.old_main.slice(0,iv.old_main.indexOf(iv.retained_rule.old_validation_stop)).replace(iv.retained_rule.declaration_before,iv.retained_rule.declaration_after)+iv.retained_rule.tail;
  eq("whole retained validation extraction",retained,D.retained_prefix.raw);
  const rebuilt=retained+iv.current_binding_separator_before+JSON.stringify(B)+iv.current_binding_separator_after+iv.new_main;
  eq("complete source forward reconstruction",rebuilt,D.source.raw);
  eq("complete source reverse reconstruction",D.source.raw.slice(0,pos)+iv.old_main,D.prior_source.raw);
  add("actual builder name exact",iv.new_main.startsWith("function buildFinite196Native38Adoption(input){"));
  add("no actual builder call expression in prepared source",!/(?:await\s+)?buildFinite196Native38Adoption\s*\(/.test(iv.new_main.slice(iv.new_main.indexOf("{")+1)));
  const oldNormalized=iv.old_main.replace(/Native37(?!\d)/g,"Native38").replace(/NATIVE37(?!\d)/g,"NATIVE38").replace(/native37(?!\d)/g,"native38").replace(/195/g,"198").replace(/1130/g,"1137").replace(/105690600/g,"109550152");
  const segment=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<0)throw Error("segment boundary");return s.slice(i,j);};
  eq("all generic member/partial/source/type/object/axiom/admission gates literal",segment(iv.new_main,"  const members=new Map()","  const heldSourceStates="),segment(oldNormalized,"  const members=new Map()","  const origin=copy(B.origin);"));
  eq("all historical helper bytes before old main literal",D.source.raw.slice(0,pos),D.prior_source.raw.slice(0,pos));
  add("no output constructors in retained validation",!D.retained_prefix.raw.slice(pos).includes("  const adoption={")&&!D.retained_prefix.raw.slice(pos).includes("const adoptionDoc="));
  let verify=iv.new_main.slice(0,iv.new_main.indexOf("  const adoption={")).replace("function buildFinite196Native38Adoption(input)","function checkFinite196Native38AdopterInputs(input)");
  verify=verify.replace('const require=(ok,label)=>{if(!ok)throw Error("Native38 adoption input: "+label);};','const inputChecks=[];const require=(ok,label)=>{inputChecks.push({name:label,pass:!!ok});if(!ok)throw Error("Native38 input verification: "+label);};');
  verify+='  return{schema:"P196_NATIVE38_ADOPTER_VALIDATION_ONLY_RESULT_V1",comparisons:inputChecks.length,checks:inputChecks,findings:[],actual_partition:B.actual_summary,held_source_objects:heldSourceObjects.map(r=>({index:r.index,source:r.source,object:r.object,admitted:r.admitted,source_replay_authorized:r.source_replay_authorized})),execution:{adopter_invocations:0,observer_invocations:0,native_invocations:0,source_type_invocations:0,original_endpoint_requests:0,output_documents_built:0}};\n}\n';
  eq("complete validation-only source exact extraction",D.validation_only.raw,retained+iv.current_binding_separator_before+JSON.stringify(B)+iv.current_binding_separator_after+verify);
  add("validation-only source has no current output constructors",!verify.includes("const adoption={")&&!verify.includes("const adoptionDoc=")&&!verify.includes("const currentDoc="));
  eq("input map schema",map.schema,"P196_NATIVE38_ADOPTER_INPUT_MAP_V1");eq("input map subject",[map.source,map.bindings],[D.source.pin,D.bindings.pin]);
  eq("current input schema",input.adopter_input.schema,map.input_schema);
  for(const group of ["documents","retained_native37_documents"]){
    eq(group+" exact role set",Object.keys(input.adopter_input[group]).sort(),Object.keys(map[group]).sort());
    for(const [k,pin] of Object.entries(map[group])){const w=whole(group+"/"+k,input.adopter_input[group][k]);eq(group+"/"+k+" immutable pin",w.pin,pin);}
  }
  eq("complete prior37 map identity",map.retained_input_map,B.historical_native37_input_map);
  eq("separate original37 serialized input/readback pins",[map.original_historical_input,map.original_historical_input_ranged_readback],[B.historical_native37_input,B.historical_native37_input_readback]);
  eq("whole prior37 source and binding identities",[B.historical_native37_source,B.historical_native37_bindings],[D.prior_source.pin,JSON.parse(input.adopter_input.documents.historical_native37_input_map.raw).bindings]);
  eq("actual measured partition",B.actual_summary,{admitted:5,consumed:9,rejected:4,source_rejected:2,held_source_objects:2,uninvoked:3,unresolved:0,no_source_entry:0,public_types:17,ordered_audits:17,new_object_bytes:3997984});
  eq("actual observer one valid completed result",B.observer_execution,{actual_observer_invocations:1,complete_results:1,valid_results:1,original_job_log_requests:1});
  add("held objects not providers",iv.new_main.includes('require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index)'));
  add("held source replay prohibited",iv.new_main.includes("source_replay_authorized:false")&&iv.new_main.includes("held_source_recompilation_authorized:false"));
  add("original standard axiom gate literal",iv.new_main.includes('!r.axioms.includes("sorryAx")'));
  add("source/result fields distinct",iv.new_main.includes("observerReceipt.observation")&&iv.new_main.includes("observerReceipt.source"));
  add("five plus separate custody pin",iv.new_main.includes('exact(obs.documents.custody,refs.custody,"separate exact custody-record identity")'));
  add("exact complete current whole-byte cardinalities",iv.new_main.includes("[inv.file_count,inv.total_bytes,109,12]")&&iv.new_main.includes("rawReadback.binary_checks.length===12"));
  add("first198 exact complete rows preserved",iv.new_main.includes('exact(providers.slice(0,198),prior.providers,"first198 complete rows remain literal")'));
  add("only actual nine consumed identities appended",iv.new_main.includes('exact(ids.length,1137+consumed.length,"only actually consumed fresh identities added")'));
  add("outer prior198/native38 binary custody explicit",iv.new_main.includes("binary_full_readback:{prior198:copy(prior.binary_full_readback),native38:D.member_readback.pin}"));
  new Function(D.source.raw);add("complete prepared source parses without invocation",true);
  const validation=Function(D.validation_only.raw+";return checkFinite196Native38AdopterInputs;")()(input.adopter_input);
  eq("validation-only complete result byte-semantic exact",validation,expected);
  add("all validation-only comparisons pass",validation.comparisons===2306&&validation.checks.length===2306&&validation.checks.every(r=>r.pass===true)&&validation.findings.length===0);
  eq("validation-only zero actual operations",validation.execution,{adopter_invocations:0,observer_invocations:0,native_invocations:0,source_type_invocations:0,original_endpoint_requests:0,output_documents_built:0});
  return{schema:"P196_NATIVE38_ADOPTER_STATIC_CHECKS_V1",status:"CLOSED_EXACT_DATA_ADOPTER_PREPARATION_PENDING_ROOT_INVOCATION",subject:{source:D.source.pin,bindings:D.bindings.pin,inverse:D.inverse.pin,input_map:D.input_map.pin},comparisons:checks.length+validation.comparisons,static_comparisons:checks.length,validation_comparisons:validation.comparisons,checks,validation_checks:validation.checks,findings:[],execution:{actual_adopter:0,actual_observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0,adoption_documents_built:0}};
}
