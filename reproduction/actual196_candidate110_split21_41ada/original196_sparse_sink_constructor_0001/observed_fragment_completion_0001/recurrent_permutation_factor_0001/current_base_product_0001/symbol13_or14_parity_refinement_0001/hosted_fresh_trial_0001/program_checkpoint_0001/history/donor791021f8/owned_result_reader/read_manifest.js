function readHostedRecurrentContinuation0001Manifest(raw, binding, identity, utf8Bytes) {
  const out = {schema:"p196.original196.recurrent_product_continuation0001.manifest_read.v1",
    status:"REJECTED", manifest_JSON_parses:0, payload_JSON_parses:0,
    ordered_files:null, unique_parts:null, declared_receipts:null, manifest_locator:null,
    original_requests:0, archive_requests:0, subject_calls:0, proof_acceptance:false,
    all_file_bytes_verified:false, semantic_acceptance:false, original196_resolved:false, errors:[]};
  const SCOPE="original196-recurrent-product-continuation-hosted-0001";
  const PREFIX="reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/saved_state_continuation_0001/hosted_continuation_0001/result_publication_0001";
  const BRANCH="research/41ada-original196-recurrent-product-continuation-hosted-0001";
  const WORKFLOW=".github/workflows/research-41ada-original196-recurrent-product-continuation-hosted-0001.yml";
  const MIB=1048576, PART=262144, TOTAL=603979776;
  function need(v,m){if(!v)throw Error(m);}
  function obj(v){return v!==null&&typeof v==="object"&&!Array.isArray(v);}
  function nat(v,lo=0,hi=Number.MAX_SAFE_INTEGER){return Number.isSafeInteger(v)&&!Object.is(v,-0)&&v>=lo&&v<=hi;}
  function h40(v){return typeof v==="string"&&/^[0-9a-f]{40}$/.test(v);}
  function h64(v){return typeof v==="string"&&/^[0-9a-f]{64}$/.test(v);}
  function keys(v,a){need(obj(v)&&Object.keys(v).length===a.length&&a.every(k=>Object.prototype.hasOwnProperty.call(v,k)),"EXACT_OBJECT_KEYS");}
  function same(a,b){
    if(typeof a!==typeof b||a===null||b===null)return a===b;
    if(typeof a!=="object")return Object.is(a,b);
    if(Array.isArray(a)!==Array.isArray(b))return false;
    if(Array.isArray(a))return a.length===b.length&&a.every((x,i)=>same(x,b[i]));
    const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();
    return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&same(a[k],b[k]));
  }
  function pin(p,cap=TOTAL){keys(p,["bytes","sha256","git_blob"]);need(nat(p.bytes,0,cap)&&h64(p.sha256)&&h40(p.git_blob),"EXACT_PIN");}
  function path(p){
    need(typeof p==="string"&&p.length>0&&p.length<=4096&&/^[\x21-\x7e]+$/.test(p)&&
      !p.includes("\\")&&!p.includes(":")&&!p.startsWith("/")&&!p.endsWith("/")&&
      p.split("/").every(x=>x&&x!=="."&&x!==".."),"SAFE_RELATIVE_PATH");
    return p;
  }
  function stringOK(s){
    for(let i=0;i<s.length;i++){
      const c=s.charCodeAt(i);
      if(c>=0xd800&&c<=0xdbff){need(i+1<s.length&&s.charCodeAt(i+1)>=0xdc00&&s.charCodeAt(i+1)<=0xdfff,"PAIRED_UTF16");i++;}
      else need(c<0xdc00||c>0xdfff,"PAIRED_UTF16");
    }
  }
  function canonical(v,depth=0){
    need(depth<=48,"CANONICAL_DEPTH");
    if(v===null)return "null";
    if(typeof v==="boolean")return v?"true":"false";
    if(typeof v==="number"){need(nat(v),"CANONICAL_SAFE_NONNEGATIVE_INTEGER");return String(v);}
    if(typeof v==="string"){stringOK(v);return JSON.stringify(v);}
    const indent="  ".repeat(depth),inner=indent+"  ";
    if(Array.isArray(v))return v.length?"[\n"+v.map(x=>inner+canonical(x,depth+1)).join(",\n")+"\n"+indent+"]":"[]";
    need(obj(v),"CANONICAL_JSON_TYPE");
    const names=Object.keys(v).sort();
    need(names.every(k=>/^[\x20-\x7e]*$/.test(k)&&!["__proto__","prototype","constructor"].includes(k)),"ASCII_SAFE_METADATA_KEYS");
    return names.length?"{\n"+names.map(k=>inner+JSON.stringify(k)+": "+canonical(v[k],depth+1)).join(",\n")+"\n"+indent+"}":"{}";
  }
  function structuralBound(s){
    let depth=0,tokens=0,quoted=false,escape=false;
    for(let i=0;i<s.length;i++){
      const c=s[i];
      if(quoted){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}
      if(c==='"'){quoted=true;tokens++;}
      else if(c==="["||c==="{"){depth++;tokens++;need(depth<=48,"STRUCTURAL_DEPTH");}
      else if(c==="]"||c==="}"){depth--;need(depth>=0,"STRUCTURAL_BALANCE");}
      else if(c===","||c===":")tokens++;
      need(tokens<=250000,"STRUCTURAL_TOKEN_BOUND");
    }
    need(!quoted&&!escape&&depth===0,"COMPLETE_STRUCTURAL_BOUNDARY");
  }
  function actual(a,role){
    keys(a,["candidate_sha","source_parent","run_id","job_id","attempt","event","branch","workflow_path","job_name"]);
    need(h40(a.candidate_sha)&&h40(a.source_parent)&&nat(a.run_id,1)&&nat(a.job_id,1)&&
      a.attempt===1&&a.event==="push"&&a.branch===BRANCH&&a.workflow_path===WORKFLOW&&a.job_name===role,"CURRENT_ACTUAL_TUPLE");
  }
  try {
    need(obj(binding)&&binding.schema==="p196.original196.recurrent_product_continuation0001.reader_binding.v1"&&
      binding.status==="ROOT_RESERVED_ONE_EXACT_SAVED_MANIFEST_READER"&&binding.execution_authorized===true&&
      h40(binding.Root_reader_reservation_commit)&&binding.original_invocations===1&&binding.observer_invocations===1&&
      binding.prior_reader_invocations===0&&binding.reader_invocation_limit===1&&
      binding.external_guard_closed_before_entry===true,"DISTINCT_READER_RESERVATION");
    need(typeof raw==="string"&&typeof utf8Bytes==="function"&&obj(identity)&&
      identity.status==="EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_MANIFEST_PARSE","WHOLE_IDENTITY_BEFORE_PARSE");
    pin(binding.result_manifest,4*MIB);
    need(binding.result_manifest.bytes>0&&identity.bytes===binding.result_manifest.bytes&&
      identity.sha256===binding.result_manifest.sha256&&identity.git_blob===binding.result_manifest.git_blob&&
      utf8Bytes(raw).length===binding.result_manifest.bytes,"EXACT_SAVED_MANIFEST_BYTES");
    structuralBound(raw);
    out.manifest_JSON_parses=1;
    const m=JSON.parse(raw);
    need(canonical(m)+"\n"===raw,"EXACT_PYTHON_SORTED_INDENT2_LF_ROUNDTRIP");
    keys(m,["schema","status","scope","repository","results_prefix","candidate_parent","subject_actual","export_actual",
      "plan","Root_reservation","Root_copy_reservation_commit","Root_publication_reservation_commit","source_authority",
      "input_descriptor","subject_snapshot_manifest","verified_artifact","import_receipt","disposition","files","file_count",
      "file_bytes","unique_part_count","part_bytes","complete_plan_before_any_POST",
      "later_network_ledgers_excluded_and_always_upload_retained","computed_whole_Git_is_not_an_uploaded_blob",
      "result_JSON_parsed","subject_calls_in_export","proof_acceptance","original196_resolved"]);
    need(m.schema==="p196.original196.recurrent_product_continuation0001.parts_manifest.v1"&&
      m.status==="COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION"&&m.scope===SCOPE&&
      m.repository==="taco-jpg/p196-algorithm"&&m.results_prefix===PREFIX&&binding.result_prefix===PREFIX,"CURRENT_MANIFEST_PROTOCOL");
    need(h40(binding.result_commit)&&h40(binding.result_tree)&&h40(binding.result_parent)&&h40(m.candidate_parent),"IMMUTABLE_RESULT_LOCATORS");
    actual(m.subject_actual,"continue-recurrent-product");actual(m.export_actual,"publish-continuation");
    need(same(m.subject_actual,binding.subject_actual)&&same(m.export_actual,binding.export_actual)&&
      m.subject_actual.candidate_sha===m.export_actual.candidate_sha&&
      m.subject_actual.source_parent===m.export_actual.source_parent&&m.subject_actual.run_id===m.export_actual.run_id&&
      m.subject_actual.job_id!==m.export_actual.job_id&&binding.result_parent===m.subject_actual.candidate_sha&&
      m.candidate_parent===m.subject_actual.source_parent,"EXACT_SUBJECT_EXPORT_AND_PARENT_BINDINGS");
    for(const k of ["plan","Root_reservation","source_authority","input_descriptor"])
      need(same(m[k],binding[k]),"CURRENT_FIXED_BINDING_"+k);
    for(const k of ["Root_copy_reservation_commit","Root_publication_reservation_commit"])
      need(h40(m[k])&&m[k]===binding[k],"CURRENT_RESERVATION_"+k);
    pin(m.plan,4*MIB);pin(m.Root_reservation,MIB);pin(m.subject_snapshot_manifest,4*MIB);pin(m.import_receipt,MIB);
    need(m.part_bytes===PART&&m.complete_plan_before_any_POST===true&&
      m.later_network_ledgers_excluded_and_always_upload_retained===true&&
      m.computed_whole_Git_is_not_an_uploaded_blob===true&&m.result_JSON_parsed===false&&
      m.subject_calls_in_export===0&&m.proof_acceptance===false&&m.original196_resolved===false,"BYTE_CUSTODY_ONLY_FLAGS");
    keys(m.verified_artifact,["id","name","bytes","sha256"]);
    need(nat(m.verified_artifact.id,1)&&nat(m.verified_artifact.bytes,1,TOTAL)&&h64(m.verified_artifact.sha256)&&
      m.verified_artifact.name==="p196-original196-recurrent-product-continuation-hosted-0001-"+m.subject_actual.run_id+"-1","DECLARED_ARTIFACT_SELECTOR");
    keys(m.disposition,["status","complete_result_claim","reported_status","result_JSON_parsed",
      "mathematical_acceptance","whole_presence_alone_does_not_establish_producer_completion"]);
    const disposition=m.disposition, statuses=["FINITE_COMPLETION_PARTIAL_UNVERIFIED","FINITE_COMPLETION_LABEL_CONFLICT_UNVERIFIED","FINITE_COMPLETION_CLOSED_UNVERIFIED"];
    need(typeof disposition.complete_result_claim==="boolean"&&disposition.result_JSON_parsed===false&&
      disposition.mathematical_acceptance===false&&disposition.whole_presence_alone_does_not_establish_producer_completion===true,
      "UNVERIFIED_DISPOSITION_FLAGS");
    need(disposition.complete_result_claim?
      disposition.status==="COMPLETE_UNVERIFIED_CONTINUATION_RESULT_BYTES"&&statuses.includes(disposition.reported_status):
      disposition.status==="DIAGNOSTICS_ONLY_NO_COMPLETE_CONTINUATION_RESULT_ADMISSION"&&disposition.reported_status===null,
      "EXACT_DECLARED_DISPOSITION");
    need(Array.isArray(m.files)&&m.files.length>0&&m.files.length<=1088,"COMPLETE_BOUNDED_FILE_LIST");
    const files=new Map(),parts=new Map();let total=0,references=0;
    for(const d of m.files){
      keys(d,["path","bytes","sha256","computed_git_blob","git_blob","representation","parts","semantic_acceptance"]);
      const name=path(d.path);
      need(["output/","controls/","subject_preparation/","publication_input/"].some(p=>name.startsWith(p))&&
        !files.has(name)&&nat(d.bytes,0,TOTAL)&&h64(d.sha256)&&h40(d.computed_git_blob)&&
        d.semantic_acceptance===false,"EXACT_DECLARED_FILE");
      need(Array.isArray(d.parts)&&d.parts.length>0&&d.parts.length<=3392,"ORDERED_PARTS");
      let offset=0;
      for(let i=0;i<d.parts.length;i++){
        const p=d.parts[i];keys(p,["ordinal","offset","bytes","sha256","git_blob","path"]);
        need(nat(p.ordinal,1)&&p.ordinal===i+1&&nat(p.offset)&&p.offset===offset&&
          nat(p.bytes,0,PART)&&h64(p.sha256)&&h40(p.git_blob)&&p.path==="parts/"+p.git_blob+".raw","EXACT_PART_DESCRIPTOR");
        need(d.bytes===0?d.parts.length===1&&p.bytes===0:
          p.bytes>0&&(i===d.parts.length-1||p.bytes===PART),"CANONICAL_PART_LENGTHS");
        offset+=p.bytes;references++;
        need(nat(offset,0,TOTAL)&&references<=3392,"AGGREGATE_PART_REFERENCE_BOUND");
        const old=parts.get(p.git_blob), q={path:p.path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};
        if(old)need(same(old,q),"SAME_GIT_PART_DESCRIPTOR");
        else parts.set(p.git_blob,q);
      }
      need(offset===d.bytes,"EXACT_CONTIGUOUS_WHOLE_LENGTH");
      if(d.parts.length===1){
        need(d.representation==="WHOLE_GIT_BLOB"&&d.git_blob===d.computed_git_blob&&
          d.git_blob===d.parts[0].git_blob&&d.sha256===d.parts[0].sha256&&d.bytes===d.parts[0].bytes,
          "EXACT_SINGLE_PART_WHOLE_IDENTITY");
      }else need(d.representation==="ORDERED_GIT_PARTS"&&d.git_blob===null,"MULTIPART_NOT_WHOLE_BLOB");
      total+=d.bytes;need(nat(total,0,TOTAL),"AGGREGATE_WHOLE_BYTES");files.set(name,d);
    }
    need(nat(m.file_count,1,1088)&&m.file_count===files.size&&nat(m.file_bytes,0,TOTAL)&&m.file_bytes===total&&
      nat(m.unique_part_count,1,3392)&&m.unique_part_count===parts.size,"EXACT_AGGREGATE_COUNTS");
    function declaredJoin(name,p,cap=TOTAL){
      pin(p,cap);const d=files.get(name);
      need(d&&d.bytes===p.bytes&&d.sha256===p.sha256&&d.computed_git_blob===p.git_blob,"DECLARED_LOGICAL_FILE_PIN_"+name);
      return d;
    }
    need(Array.isArray(binding.expected_control_files)&&binding.expected_control_files.length>0&&
      binding.expected_control_files.length<=129,"CURRENT_AUTHENTIC_CONTROL_PINS");
    const seenControls=new Set();
    for(const d of binding.expected_control_files){
      keys(d,["path","bytes","sha256","git_blob"]);path(d.path);
      need(d.path.startsWith("controls/")&&!seenControls.has(d.path),"UNIQUE_CURRENT_CONTROL_PIN");
      seenControls.add(d.path);declaredJoin(d.path,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
    }
    for(const name of ["controls/hosted_plan.json","controls/Root_execution_reservation.json",
      "controls/independent_operations_review.json","controls/Root_operations_adoption.json","controls/workflow.yml"])
      need(seenControls.has(name),"MANDATORY_AUTHENTIC_CONTROL_"+name);
    declaredJoin("controls/hosted_plan.json",m.plan,4*MIB);
    declaredJoin("controls/Root_execution_reservation.json",m.Root_reservation,MIB);
    const importReceipt=declaredJoin("publication_input/snapshot_import_receipt.json",m.import_receipt,MIB);
    const snapshot=declaredJoin("publication_input/subject_snapshot_manifest.json",m.subject_snapshot_manifest,4*MIB);
    const receiptNames=["output/execution_receipt.json","output/node_receipt.json","output/startup_receipt.json",
      "output/local_input_admission.json","output/continuation_summary.json"];
    if(disposition.complete_result_claim){
      const result=files.get("output/continuation_result.json");
      need(result&&result.bytes>0&&result.bytes<=64*MIB,"COMPLETE_DECLARED_RESULT_BOUND");
      for(const name of receiptNames){const d=files.get(name);need(d&&d.bytes>0&&d.bytes<=MIB,"COMPLETE_DECLARED_RECEIPT_BOUND_"+name);}
    }
    const base={repository:"taco-jpg/p196-algorithm",commit:binding.result_commit,tree:binding.result_tree,prefix:PREFIX};
    const ordered=m.files.map(d=>({...d,whole_bytes_verified_here:false,
      parts:d.parts.map(p=>({...p,locator:{...base,path:PREFIX+"/"+p.path},bytes_verified_here:false}))}));
    const unique=Array.from(parts.values()).map(p=>({...p,locator:{...base,path:PREFIX+"/"+p.path},bytes_verified_here:false}));
    const declared={import_receipt:importReceipt,subject_snapshot_manifest:snapshot,
      result:files.get("output/continuation_result.json")||null,
      subject_receipts:receiptNames.map(name=>({path:name,descriptor:files.get(name)||null})),
      dynamic_pins_are_manifest_declarations_not_self_authenticating_byte_acceptance:true};
    out.ordered_files=ordered;out.unique_parts=unique;out.declared_receipts=declared;
    out.manifest_locator={...base,path:PREFIX+"/product_manifest.json",...binding.result_manifest};
    out.file_count=files.size;out.file_bytes=total;out.part_reference_count=references;out.unique_part_count=parts.size;
    out.declared_disposition=disposition;out.declared_artifact=m.verified_artifact;
    out.current_control_pin_joins=seenControls.size;out.duplicate_keys_rejected_by_exact_roundtrip=true;
    out.current_actuals={subject:m.subject_actual,export:m.export_actual};
    out.requires_complete_part_and_whole_byte_verification=true;
    out.requires_separate_saved_receipt_semantic_review=true;
    out.status="PASS_EXACT_COMPLETE_MANIFEST_METADATA_ONLY";
    return out;
  }catch(e){
    out.status="REJECTED";out.ordered_files=null;out.unique_parts=null;out.declared_receipts=null;out.manifest_locator=null;
    out.declared_disposition=null;out.declared_artifact=null;out.current_actuals=null;
    out.errors.push(String(e&&e.message||e).slice(0,2000));
    return out;
  }
}
