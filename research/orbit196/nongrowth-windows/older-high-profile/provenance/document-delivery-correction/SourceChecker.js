function checkOlderHighRootDocumentDeliverySource(I,U) {
  const checks=[];
  function ok(v,label){checks.push({label,pass:!!v});if(!v)throw Error(label);}
  const id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function auth(w,label){ok(w&&typeof w.body==="string"&&w.record,"wrapper "+label);U.assertIdentity(id(w.body),w.record,label);ok(true,"whole byte identity "+label);}
  function contains(s,x,label){ok(s.includes(x),label);}
  function count(s,x){return s.split(x).length-1;}
  auth(I.builder,"builder");auth(I.construction_input,"whole construction input");
  auth(I.full_inverse,"whole reversible inverse");
  const B=JSON.parse(I.construction_input.body),F=JSON.parse(I.full_inverse.body);
  for(const key of ["controller","workflow","inactive","spec","transport","gate","exporter","approval_template","clearance_template","contract","recipe","prior_author_index","prior_peer_review","utility"])auth(B[key],"before "+key);
  for(const [key,w] of Object.entries(I.selected))auth(w,"selected "+key);
  ok(F.pairs.length===6,"exact six whole old/new pairs");
  ok(F.pairs.reduce((n,p)=>n+p.steps.length,0)===11,"exact eleven source/metadata stages");
  ok(Object.keys(F.pool).length===17,"seventeen whole source bodies");
  for(const [git,w]of Object.entries(F.pool)){auth(w,"pooled "+git);ok(w.record.computed_git_blob===git,"pooled Git key");}
  for(const p of F.pairs) {
    const old=F.pool[p.before_record.computed_git_blob],cur=F.pool[p.after_record.computed_git_blob];
    auth(old,"pair before "+p.role);auth(cur,"pair after "+p.role);
    ok(eq(p.before_record,B[p.role].record),"literal before role "+p.role);
    ok(eq(p.after_record,I.selected[p.role].record),"literal selected role "+p.role);
    let body=old.body;
    for(const s of p.steps){
      U.assertIdentity(id(body),s.before_record,"forward stage");
      ok(body.slice(s.offset,s.offset+s.removed.length)===s.removed,"exact removed span "+s.label);
      ok(U.utf8Encode(body.slice(0,s.offset),33554432).length===s.utf8_offset,"UTF-8 source offset "+s.label);
      body=body.slice(0,s.offset)+s.inserted+body.slice(s.offset+s.removed.length);
      U.assertIdentity(id(body),s.after_record,"forward result");ok(true,"forward identity "+s.label);
    }
    ok(body===cur.body,"complete forward "+p.role);
    for(const s of [...p.steps].reverse()){
      U.assertIdentity(id(body),s.after_record,"inverse stage");
      ok(body.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"exact inverse span "+s.label);
      body=body.slice(0,s.offset)+s.removed+body.slice(s.offset+s.inserted.length);
      U.assertIdentity(id(body),s.before_record,"inverse result");ok(true,"inverse identity "+s.label);
    }
    ok(body===old.body,"complete inverse "+p.role);
  }
  const H=I.selected.controller.body,H0=B.controller.body;
  const W=I.selected.workflow.body,W0=B.workflow.body;
  const A=JSON.parse(I.selected.inactive.body),A0=JSON.parse(B.inactive.body);
  const C=JSON.parse(I.selected.contract.body),C0=JSON.parse(B.contract.body);
  const P=JSON.parse(I.selected.recipe.body),P0=JSON.parse(B.recipe.body);
  const AP=JSON.parse(I.selected.approval_template.body),AP0=JSON.parse(B.approval_template.body);
  const S=JSON.parse(B.spec.body);
  ok(B.controller.record.computed_git_blob==="45773c4078cc7914dcd11568fb5a47a9355fa70d","literal availability-blocked predecessor");
  ok(B.spec.record.computed_git_blob==="dc0db8244c75f69925eca7dbc6ccc1b0e8034561","spec literal");
  ok(B.transport.record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","transport literal");
  ok(B.gate.record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","gate literal uninvoked");
  ok(B.exporter.record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","exporter literal uninvoked");
  contains(H0,'h.git(workspace,["cat-file","blob",pin],1024*1024)',"old local-only Root blob dependency retained");
  contains(W0,"fetch-depth: 2","historical shallow checkout");
  ok(!W0.includes("hash-object -w")&&!W0.includes("git fetch")&&!W0.includes("/git/blobs/"),"old workflow lacks document injection");
  const gitMethod=B.transport.body.slice(B.transport.body.indexOf("def git("),B.transport.body.indexOf("def current_environment("));
  contains(gitMethod,'subprocess.run(["git", *args]',"literal helper is local subprocess wrapper");
  ok(!gitMethod.includes("fetch")&&!gitMethod.includes("urlopen"),"local helper has no fetch fallback");
  const root=H.slice(H.indexOf("def root_document("),H.indexOf("def source_preflight("));
  contains(H,"import ast\nimport base64\n","only added stdlib import");
  contains(root,"def root_document(pin,label,encoded):","explicit whole original argument");
  contains(root,'re.fullmatch("[0-9a-f]{40}",pin)',"existing exact Git pin shape");
  contains(root,"type(encoded) is str and 0 < len(encoded) <= 21848 and encoded.isascii()","encoded bound and ASCII");
  contains(root,"base64.b64decode(encoded,validate=True)","strict base64 decoding");
  contains(root,"0 < len(raw) <= 16384","decoded original byte bound");
  contains(root,'base64.b64encode(raw).decode("ascii") == encoded',"canonical complete base64");
  contains(root,'record["computed_git_blob"] == pin',"whole original pin authentication");
  contains(root,"return original_json(raw,label),record","unchanged original JSON parser");
  ok(root.indexOf("len(encoded) <= 21848")<root.indexOf("base64.b64decode"),"allocation bounded before decoding");
  ok(root.indexOf("len(raw) <= 16384")<root.indexOf("record = identity(raw)"),"decoded size bounded before identity");
  ok(root.indexOf('record["computed_git_blob"] == pin')<root.indexOf("original_json(raw,label)"),"identity before original parse");
  ok(!root.includes("h.git")&&!root.includes("urllib")&&!root.includes("subprocess")&&!root.includes("open("),"document delivery has no filesystem/process/network fallback");
  const parser=H.slice(H.indexOf("def original_json("),H.indexOf("def load_spec("));
  const oldparser=H0.slice(H0.indexOf("def original_json("),H0.indexOf("def load_spec("));
  ok(parser===oldparser,"whole original JSON parsing remains literal");
  contains(parser,'raw.decode("utf-8", errors="strict")',"UTF-8 validity checked after whole byte authentication");
  contains(parser,"Duplicate key","duplicate original keys rejected");
  const pf=H.slice(H.indexOf("def source_preflight("),H.indexOf("class OlderHighOriginalData("));
  const pf0=H0.slice(H0.indexOf("def source_preflight("),H0.indexOf("class OlderHighOriginalData("));
  contains(pf,'read_json(workspace/safe_relative(w["activation_path"]),65536)',"unchanged activation byte limit");
  contains(pf,'"root_document_bodies"}',"single added exact field");
  contains(pf,'delivery = activation["root_document_bodies"]',"delivery from bound activation");
  contains(pf,'type(delivery) is dict and set(delivery) == {"root_host_review","fresh_carrier_clearance"}',"exact two document roles");
  contains(pf,'fresh_carrier_clearance=None,root_document_bodies=None)',"inactive projection nulls only delivery metadata");
  contains(pf,'root_document(activation["root_host_review"],"DATA-only source review",\n                                         delivery["root_host_review"])',"approval whole original to exact existing pin");
  contains(pf,'root_document(activation["fresh_carrier_clearance"],"separate DATA first intake",\n                                               delivery["fresh_carrier_clearance"])',"clearance whole original to exact existing pin");
  const semanticStart='    require(review["schema"] == ';
  ok(pf.slice(pf.indexOf(semanticStart))===pf0.slice(pf0.indexOf(semanticStart)),"all Root semantic/source/clearance/request predicates remain byte-identical");
  contains(pf,'clearance["base_commit"] == activation["base_commit"]',"immediate clean base remains mandatory");
  contains(pf,'clearance["data_intake_requests"] == 0 and clearance["archive_body_held"] is False',"first DATA intake remains mandatory");
  contains(pf,'provider_requests_before_source_gate=0',"source gate request count remains truthful zero");
  contains(pf,'{w["active_path"]:"A",w["activation_path"]:"M"}',"exact two activation paths remain mandatory");
  contains(pf,'"--parents","-n","1","HEAD"',"exact immediate parent remains mandatory");
  ok(pf.indexOf("root_document(")<pf.indexOf("source.update("),"documents must validate before successful source gate");
  const marker="class OlderHighOriginalData(";
  ok(H.slice(H.indexOf(marker))===H0.slice(H0.indexOf(marker)),"entire acquisition/authentication/export/collection/main remains literal");
  ok(H.slice(H.indexOf("def load_spec("),H.indexOf("def root_document("))===H0.slice(H0.indexOf("def load_spec("),H0.indexOf("def root_document(")),"all spec and prior authority functions remain literal");
  ok(count(H,'root_document(')===3,"one definition and exactly two original roles");
  ok(!H.includes('["cat-file","blob",pin]'),"newly generated document local-object assumption removed");
  ok(W===W0.replace(B.controller.record.computed_git_blob,I.selected.controller.record.computed_git_blob),"workflow only controller pin");
  ok(A.controller_git_blob===I.selected.controller.record.computed_git_blob&&A.workflow_git_blob===I.selected.workflow.record.computed_git_blob,"inactive dependent pins");
  const acheck={...A};delete acheck.root_document_bodies;acheck.controller_git_blob=A0.controller_git_blob;acheck.workflow_git_blob=A0.workflow_git_blob;
  ok(eq(acheck,A0),"inactive only dependent pins and one map field");
  ok(A.root_document_bodies===null&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"all current activation authority unbound");
  ok(A.state==="INACTIVE_SOURCE_ONLY","inactive state unchanged");
  ok(Object.keys(A).length===Object.keys(A0).length+1,"exactly one activation-field addition");
  const apcheck=JSON.parse(JSON.stringify(AP));apcheck.selected.controller=AP0.selected.controller;apcheck.selected.workflow=AP0.selected.workflow;
  ok(eq(apcheck,AP0),"approval template only selected record pins");
  ok(AP.status==="SOURCE_TEMPLATE_NOT_ROOT_APPROVED"&&AP.independent_source_review===null&&AP.source_checks_record===null,"approval remains uncreated");
  ok(eq(AP.selected.controller,I.selected.controller.record)&&eq(AP.selected.workflow,I.selected.workflow.record),"approval pins selected whole sources");
  ok(eq(AP.selected.spec,B.spec.record),"approval spec literal");
  const delivery=C.activation.root_document_delivery;
  ok(delivery.maximum_decoded_bytes_per_document===16384&&delivery.maximum_base64_characters_per_document===21848,"contract exact finite original bounds");
  ok(delivery.unchanged_activation_maximum_bytes===65536&&delivery.metadata_http_requests===0,"contract unchanged activation bound and zero metadata delivery requests");
  ok(delivery.local_git_object_database_required===false&&C.activation.original_approval_and_clearance_bodies_must_be_published_in_clean_base===false,"impossible clean-base premise explicitly retired");
  ok(eq(delivery.exact_roles,["root_host_review","fresh_carrier_clearance"]),"contract exact roles");
  const ccheck=JSON.parse(JSON.stringify(C));ccheck.selected=C0.selected;delete ccheck.activation.root_document_delivery;
  ccheck.activation.original_approval_and_clearance_bodies_must_be_published_in_clean_base=true;
  ok(eq(ccheck,C0),"contract outside narrow delivery metadata remains exact");
  ok(eq(C.selected.controller,I.selected.controller.record)&&eq(C.selected.workflow,I.selected.workflow.record)&&eq(C.selected.inactive,I.selected.inactive.record),"contract selected pins");
  ok(eq(C.selected.spec,B.spec.record),"contract spec literal");
  const pcheck=JSON.parse(JSON.stringify(P));pcheck.root_only_activation.approval_template=P0.root_only_activation.approval_template;
  pcheck.root_only_activation.steps=P0.root_only_activation.steps;pcheck.source_review.note=P0.source_review.note;pcheck.construction.note=P0.construction.note;
  ok(eq(pcheck,P0),"recipe only new exact delivery order and historical qualification");
  ok(P.root_only_activation.source_commit===null&&P.root_only_activation.base_commit===null&&P.root_only_activation.root_approval===null&&P.root_only_activation.fresh_data_clearance===null,"recipe future identities remain null");
  contains(P.source_review.note,"Historical author280","old source gate is not promoted");
  contains(P.root_only_activation.steps.join("\n"),"without reserialization","recipe preserves complete original bytes");
  contains(P.root_only_activation.steps.join("\n"),"no HTTP metadata request","metadata delivery accounting explicit");
  const maxBase64=4*Math.ceil(16384/3);
  ok(maxBase64===21848,"base64 bound derives from raw bound");
  const conservativeActivationBound=id(I.selected.inactive.body).bytes+3*42+128+2*maxBase64+128;
  ok(conservativeActivationBound<65536,"both maximal encodings fit existing activation read bound with conservative fixed overhead");
  ok(S.source_files.length===9&&S.source_preflight_count===12,"unchanged source closure 9 supplied and 12 preflight");
  ok(C.directory===C0.directory&&eq(S.limits,JSON.parse(B.spec.body).limits),"directory and all native/archive/output limits literal");
  ok(C.transport.wrapper_provider_endpoint_request_limit===1&&C.transport.storage_transfer_limit===1&&C.transport.current_jobs_metadata_limit===1,"one wrapper/storage/current-job request limits unchanged");
  ok(eq(C.raw_export,C0.raw_export)&&eq(C.output_budget,C0.output_budget),"raw output contract and envelope unchanged");
  for(const v of Object.values(F.operations))ok(v===0,"source construction external operation zero");
  ok(B.current_execution===null&&B.current_root_approval===null&&B.current_first_data_clearance===null,"no current authority bodies fabricated");
  return {schema:"p196-older-high-root-document-delivery-source-checks-v1",
    status:"PASS_SOURCE_ONLY_INLINE_ROOT_DOCUMENT_DELIVERY_PENDING_ROOT_REVIEW",
    selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.record])),
    spec:B.spec.record,complete_inverse:I.full_inverse.record,
    bounds:{maximum_original_utf8_bytes:16384,maximum_canonical_base64_characters:21848,
      activation_limit_bytes:65536,conservative_activation_bound_bytes:conservativeActivationBound},
    counts:{pairs:6,stages:11,pool_bodies:17,source_supplied:9,source_preflight:12,runtime:13,
      metadata_delivery_http_requests:0,wrapper_endpoint_limit:1,storage_transfer_limit:1},
    original_availability_finding:"NO_BOOTSTRAP_IN_45773_2D6F_CFAC; PRIOR_411_AVAILABILITY_APPLICABILITY_WITHDRAWN",
    operations:{python:0,native:0,actual_reader:0,decoder:0,fixture:0,original_requests:0,ref_or_activation:0},
    checks,check_count:checks.length};
}