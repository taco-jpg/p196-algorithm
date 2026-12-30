function buildOlderHighRootDocumentDelivery(input,U) {
  const identity = body => U.rawIdentity(U.utf8Encode(body,33554432));
  const pool = {};
  const pairs = [];
  const selected = {};
  function remember(body) {
    const record=identity(body);
    pool[record.computed_git_blob]={body,record};
    return record;
  }
  function change(role,old,edits) {
    U.assertIdentity(identity(old.body),old.record,"before "+role);
    let body=old.body;
    const before=remember(body),steps=[];
    for(const edit of edits) {
      const offset=body.indexOf(edit.removed);
      if(offset<0 || body.indexOf(edit.removed,offset+edit.removed.length)>=0)
        throw Error("Replacement must be unique: "+role+" / "+edit.label);
      const before_record=remember(body);
      const after=body.slice(0,offset)+edit.inserted+body.slice(offset+edit.removed.length);
      steps.push({label:edit.label,offset,utf8_offset:U.utf8Encode(body.slice(0,offset),33554432).length,
        removed:edit.removed,inserted:edit.inserted,before_record,after_record:remember(after)});
      body=after;
    }
    const record=remember(body);
    pairs.push({role,before_record:before,after_record:record,steps});
    selected[role]={body,record};
    return selected[role];
  }
  function jsonChange(role,old,value,label) {
    const after=JSON.stringify(value,null,2)+"\n";
    let p=0;while(p<old.body.length && p<after.length && old.body[p]===after[p])p++;
    let q=0;while(q<old.body.length-p && q<after.length-p &&
      old.body[old.body.length-1-q]===after[after.length-1-q])q++;
    if(p===old.body.length && p===after.length)throw Error("Expected metadata change: "+role);
    return change(role,old,[{label,removed:old.body.slice(p,old.body.length-q),
      inserted:after.slice(p,after.length-q)}]);
  }
  const oldRoot='def root_document(workspace,pin,label):\n'+
    '    require(type(pin) is str and re.fullmatch("[0-9a-f]{40}",pin),"Unbound Root "+label)\n'+
    '    raw = h.git(workspace,["cat-file","blob",pin],1024*1024)\n'+
    '    record = identity(raw)\n'+
    '    require(record["computed_git_blob"] == pin,"Wrong exact Root "+label+" bytes")\n'+
    '    return original_json(raw,label),record\n';
  const newRoot='def root_document(pin,label,encoded):\n'+
    '    require(type(pin) is str and re.fullmatch("[0-9a-f]{40}",pin),"Unbound Root "+label)\n'+
    '    require(type(encoded) is str and 0 < len(encoded) <= 21848 and encoded.isascii(),\n'+
    '            "Unbound or oversized inline Root "+label)\n'+
    '    try:\n'+
    '        raw = base64.b64decode(encoded,validate=True)\n'+
    '    except Exception:\n'+
    '        raise RuntimeError("Malformed inline Root "+label) from None\n'+
    '    require(0 < len(raw) <= 16384 and base64.b64encode(raw).decode("ascii") == encoded,\n'+
    '            "Noncanonical or oversized inline Root "+label)\n'+
    '    record = identity(raw)\n'+
    '    require(record["computed_git_blob"] == pin,"Wrong exact Root "+label+" bytes")\n'+
    '    return original_json(raw,label),record\n';
  const controller=change("controller",input.controller,[
    {label:"Import canonical base64 codec",removed:"import ast\n",inserted:"import ast\nimport base64\n"},
    {label:"Authenticate inline originals instead of unavailable loose Git blobs",removed:oldRoot,inserted:newRoot},
    {label:"One exact activation delivery-map field",
      removed:'              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}',
      inserted:'              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance",\n'+
        '              "root_document_bodies"}'},
    {label:"Require exactly the two original document roles",
      removed:'                "Unbound exact clean base, source review or first-intake clearance")\n',
      inserted:'                "Unbound exact clean base, source review or first-intake clearance")\n'+
        '    delivery = activation["root_document_bodies"]\n'+
        '    require(type(delivery) is dict and set(delivery) == {"root_host_review","fresh_carrier_clearance"},\n'+
        '            "Exactly two inline Root document bodies are required")\n'},
    {label:"Normalize only the new inactive delivery map",
      removed:'    inactive_value.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)\n',
      inserted:'    inactive_value.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,\n'+
        '                          fresh_carrier_clearance=None,root_document_bodies=None)\n'},
    {label:"Supply the two complete canonical original encodings",
      removed:'    review,review_record = root_document(workspace,activation["root_host_review"],"DATA-only source review")\n'+
        '    clearance,clearance_record = root_document(workspace,activation["fresh_carrier_clearance"],"separate DATA first intake")\n',
      inserted:'    review,review_record = root_document(activation["root_host_review"],"DATA-only source review",\n'+
        '                                         delivery["root_host_review"])\n'+
        '    clearance,clearance_record = root_document(activation["fresh_carrier_clearance"],"separate DATA first intake",\n'+
        '                                               delivery["fresh_carrier_clearance"])\n'}
  ]);
  const workflow=change("workflow",input.workflow,[{label:"Controller identity only",
    removed:input.controller.record.computed_git_blob,inserted:controller.record.computed_git_blob}]);
  const av=JSON.parse(input.inactive.body);
  av.controller_git_blob=controller.record.computed_git_blob;
  av.workflow_git_blob=workflow.record.computed_git_blob;
  av.root_document_bodies=null;
  const inactive=jsonChange("inactive",input.inactive,av,"Dependent pins plus inactive NULL delivery map");
  const ap=JSON.parse(input.approval_template.body);
  ap.selected.controller=controller.record;ap.selected.workflow=workflow.record;
  const approval=jsonChange("approval_template",input.approval_template,ap,"Only selected controller/workflow records");
  const contract=JSON.parse(input.contract.body);
  contract.selected.controller=controller.record;contract.selected.workflow=workflow.record;
  contract.selected.inactive=inactive.record;
  contract.activation.original_approval_and_clearance_bodies_must_be_published_in_clean_base=false;
  contract.activation.root_document_delivery={
    activation_field:"root_document_bodies",inactive_value:null,
    exact_roles:["root_host_review","fresh_carrier_clearance"],
    encoding:"CANONICAL_BASE64_OF_COMPLETE_ORIGINAL_UTF8_BYTES",
    maximum_decoded_bytes_per_document:16384,maximum_base64_characters_per_document:21848,
    unchanged_activation_maximum_bytes:65536,
    identity_before_original_json:"EXACT_EXISTING_ACTIVATION_GIT_BLOB_PIN",
    metadata_http_requests:0,local_git_object_database_required:false,
    qualification:"Root creates the whole original approval/clearance after the clean base is known, then supplies their complete encodings in the existing activation JSON. Existing source, base, target and first-DATA predicates remain mandatory. No original body is reconstructed from fields."
  };
  jsonChange("contract",input.contract,contract,"Correct source pins and impossible clean-base delivery premise");
  const recipe=JSON.parse(input.recipe.body);
  recipe.root_only_activation.approval_template=approval.record;
  recipe.source_review.note="Historical author280 evidence only; it did not establish availability of the newly generated Root documents. The separate bounded inline-delivery source gate and its independent Root review must close before activation. Do not rerun the historical gate.";
  recipe.construction.note="The original complete source construction remains historical and reversible. The separate root-document-delivery FullInverse preserves each old/new body and exact positioned metadata/source edits. No runtime or original request is part of construction.";
  recipe.root_only_activation.steps=[
    "Publish the complete reviewed inactive source in one clean base, with root_document_bodies NULL.",
    "Create the complete genuine Root approval and first-DATA-intake clearance originals, each no more than 16384 UTF-8 bytes. The clearance names that exact immediate activation parent.",
    "Preserve each whole original body and its Git blob identity. Canonically base64-encode those exact bytes without reserialization; each encoding is at most 21848 characters.",
    "Use exactly the reviewed inactive workflow bytes at the single new active workflow path; modify only the activation JSON from the exact inactive base.",
    "Fill the clean base and the two genuine Root document hashes, plus root_document_bodies with exactly root_host_review and fresh_carrier_clearance encodings. All historical source/object/compact pins remain literal; the full activation JSON stays within 65536 bytes.",
    "Launch at most once. Source preflight authenticates both complete inline originals before their existing semantic predicates. Root document delivery performs no HTTP metadata request or local Git blob fetch; the one wrapper request and current-job metadata accounting remain unchanged."
  ];
  jsonChange("recipe",input.recipe,recipe,"Explicit bounded delivery after clean base without new activation paths");
  const full_inverse={schema:"p196-older-high-root-document-delivery-full-inverse-v1",pairs,pool,
    selected:Object.fromEntries(Object.entries(selected).map(([k,v])=>[k,v.record])),
    unchanged:{spec:input.spec.record,transport:input.transport.record,gate:input.gate.record,
      exporter:input.exporter.record,clearance_template:input.clearance_template.record},
    operations:{python_invocations:0,native_invocations:0,actual_reader_invocations:0,
      decoder_invocations:0,original_requests:0,activation_or_ref_changes:0}};
  return {schema:"p196-older-high-root-document-delivery-source-construction-v1",selected,full_inverse,
    qualification:"SOURCE ONLY; fresh-checkout availability correction. No genuine Root documents, current activation or current execution are supplied."};
}