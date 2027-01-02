function prepareData47Catalog(prior, extras, current) {
  const map = new Map();
  function add(pin, roles) {
    if (!pin || !/^[0-9a-f]{40}$/.test(pin.git_blob) ||
        !Number.isSafeInteger(pin.bytes) || pin.bytes < 0 ||
        !/^[0-9a-f]{64}$/.test(pin.sha256)) throw Error("invalid complete pin");
    const old = map.get(pin.git_blob);
    if (old && (old.pin.bytes !== pin.bytes || old.pin.sha256 !== pin.sha256))
      throw Error("conflicting immutable identity");
    if (!old) map.set(pin.git_blob, {pin: {git_blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256},roles:[...roles]});
    else for (const role of roles) if (!old.roles.includes(role)) old.roles.push(role);
  }
  for (const row of prior.documents) add(row.pin, row.roles);
  for (const row of extras) add(row.pin, row.roles);
  const documents = [...map.values()].sort((a,b)=>a.pin.git_blob.localeCompare(b.pin.git_blob));
  return {
    schema:prior.schema,mode:prior.mode,
    qualification:"Complete Native47 validation of the exact ten fresh sources under actual229/current1183. Retain every closed historical predicate and immutable data document. The unchanged offline evaluator installs only the approved exact function closure. No source, type, runtime, provider restore, observer or adopter invocation.",
    documents,document_count:documents.length,
    document_bytes:documents.reduce((s,r)=>s+r.pin.bytes,0),
    cases:[{name:"fresh_native47_full_validation",controller:current.controller,manifest:current.manifest,expected_counts:current.counts,expected_consumed_count:1183,expected:{outcome:"RETURNED"}}],
    relations:[],historical_catalog_input:current.prior_input,
    historical_actual_complete_validation_receipt:current.prior_receipt,
    historical_actual_complete_validation_result:current.prior_result,
    whole_controller_inverse:current.controller_inverse,
    current_authority_component:current.authority_component,
    current_supplier_qualification:current.supplier_qualification,
    current_source_metadata_companions:current.metadata_companions,
    actual_execution_owner:"Root only; prepared and uninvoked.",
    automatic_retry:false,expected_actual_helper_invocations:1,
    expected_extracted_validation_calls:1,
    large_input_policy:prior.large_input_policy,
    current_authority:current.authority,
    fresh_gate_route:".github/workflows/research-494839-native47-data-validation-once.yml",
    original_closed_routes_reentered:false
  };
}
function prepareData47Workflow(priorRaw,priorInput,nextInput,priorSpec,nextSpec) {
  let raw = priorRaw;
  const edits=[];
  function replaceExact(before,after,label) {
    const count=raw.split(before).length-1;
    if(count!==1)throw Error(label+" occurrence "+count);
    const offset=raw.indexOf(before);raw=raw.slice(0,offset)+after+raw.slice(offset+before.length);
    edits.push({label,offset,before,after});
  }
  for(const [before,after] of [["Native46","Native47"],["native46","native47"],["NATIVE46","NATIVE47"]]) {
    const offsets=[];let offset=raw.indexOf(before);
    while(offset!==-1){offsets.push(offset);offset=raw.indexOf(before,offset+before.length);}
    raw=raw.split(before).join(after);edits.push({label:"routing",before,after,occurrences:offsets.length});
  }
  replaceExact("INPUT_PIN = "+JSON.stringify(priorInput),"INPUT_PIN = "+JSON.stringify(nextInput),"input pin");
  replaceExact('spec["document_count"] <= '+priorSpec.document_count,'spec["document_count"] <= '+nextSpec.document_count,"exact document bound");
  replaceExact('spec["document_bytes"] <= '+priorSpec.document_bytes,'spec["document_bytes"] <= '+nextSpec.document_bytes,"exact byte bound");
  return {raw,edits,checker_unchanged:true,child_timeout_unchanged:300,parallel_acquisition_unchanged:4,actual_invocations:0};
}
