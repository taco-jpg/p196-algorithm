function reviewConstructorOfficialDecoder(input,H) {
  const checks=[],check=(id,condition)=>checks.push({id,pass:condition===true});
  const equal=(a,b)=>H.json(a)===H.json(b);
  const files=input.files,manifest=JSON.parse(files["source_manifest.json"].raw),request=JSON.parse(files["review_request.json"].raw);
  const contract=JSON.parse(files["decoder_contract.json"].raw),derivation=JSON.parse(files["decoder_derivation.json"].raw);
  const current=files["decode_owned_stdout.js"].raw,parent=files["parent/decode_owned_stdout.js"].raw,producer=files["producer_source.py"].raw;
  const peer=JSON.parse(files["parent/independent_review.json"].raw),parentContract=JSON.parse(files["parent/decoder_contract.json"].raw);
  check("exact-reviewed-commit",input.source_commit==="b199380db115cd2651ec40a62bc6e88478cb89a3");
  check("fifteen-source-texts",Object.keys(files).length===15&&manifest.files.length===14);
  const seen=new Set();
  for(const row of manifest.files){
    check("unique-path:"+row.path,!seen.has(row.path));seen.add(row.path);
    const actual=H.identity(files[row.path].raw);
    for(const field of ["sha256","bytes","git_blob"])check("raw-"+field+":"+row.path,actual[field]===row[field]);
  }
  check("parent-consumer-status",peer.status==="PASS_PROFILE_ORIGINAL_NUMERIC_EXTENSION_OWNED_FIRST_OFFICIAL_STDOUT_DECODER_SOURCE");
  check("parent-review-pin",H.identity(files["parent/independent_review.json"].raw).sha256===contract.parent_accepted_source_review_sha256);
  check("parent-source-pin",H.identity(parent).sha256===contract.parent_accepted_source_sha256&&peer.decoder_sha256===contract.parent_accepted_source_sha256);
  check("parent-contract-pin",H.identity(files["parent/decoder_contract.json"].raw).sha256===peer.decoder_contract_sha256);
  for(const [field,value] of Object.entries({decoder_sha256:H.identity(current).sha256,decoder_bytes:H.identity(current).bytes,producer_git_blob:H.identity(producer).git_blob,producer_sha256:H.identity(producer).sha256,producer_bytes:H.identity(producer).bytes})){
    check("contract-"+field,contract[field]===value);
    if(field in request)check("request-"+field,request[field]===value);
  }
  check("request-contract-hash",request.contract_sha256===H.identity(files["decoder_contract.json"].raw).sha256);
  const positions=(s,q)=>{if(typeof q!=="string"||q.length===0)throw Error("Nonempty derivation literal required");const out=[];let p=0;for(;;){const at=s.indexOf(q,p);if(at<0)break;out.push(at);p=at+q.length;}return out;};
  let text=parent,substitutions=0;
  for(const [i,op] of derivation.operations.entries()){
    check("forward-input-"+i,H.identity(text).sha256===op.input_sha256);
    const hits=positions(text,op.from);check("forward-offsets-"+i,equal(hits,op.positions_in_input));check("forward-count-"+i,hits.length===op.count);
    text=text.split(op.from).join(op.to);substitutions+=hits.length;
    check("forward-output-"+i,H.identity(text).sha256===op.output_sha256);
    for(const at of op.positions_in_output)check("output-literal-"+i+"-"+at,text.slice(at,at+op.to.length)===op.to);
  }
  check("exact-forward",text===current);check("operation-count",derivation.operations.length===5&&derivation.operation_count===5);
  check("substitution-count",substitutions===7&&derivation.replacement_count===7);
  let inverse=current;
  for(const [i,op] of derivation.operations.slice().reverse().entries()){
    check("inverse-input-"+i,H.identity(inverse).sha256===op.output_sha256);
    for(const at of op.positions_in_output.slice().reverse()){
      check("inverse-literal-"+i+"-"+at,inverse.slice(at,at+op.to.length)===op.to);
      inverse=inverse.slice(0,at)+op.from+inverse.slice(at+op.to.length);
    }
    check("inverse-output-"+i,H.identity(inverse).sha256===op.input_sha256);
  }
  check("exact-inverse",inverse===parent);
  const span=(raw,start,end)=>{const a=raw.indexOf(start),b=end===null?raw.indexOf("\n",a):raw.indexOf(end,a+start.length);if(a<0||b<=a)throw Error("Missing helper delimiters");return raw.slice(a,end==="  for(const line"?b-1:b);};
  const helperSpecs=[["sha256Bytes","function sha256Bytes(input) {","function decode"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const ROOT="],["sameObject","  function sameObject(a,b) {","  function header(v) {"],["header","  function header(v) {","  for(const line"]];
  const helpers=helperSpecs.map(([name,start,end])=>{const body=span(current,start,end),old=span(parent,start,end);check("unchanged-helper:"+name,body===old);const pin=H.identity(body),accepted=peer.unchanged_helper_spans.find(x=>x.name===name);check("accepted-helper:"+name,pin.sha256===accepted.sha256&&pin.bytes===accepted.bytes);return {name,...pin};});
  const jsConstants={},pyConstants={workspace:"/home/runner/work/p196-algorithm/p196-algorithm"};
  const literal=(expr,env,join)=>{const parts=expr.trim().split(join);return parts.map((part,index)=>{part=part.trim();if(/^'[A-Za-z0-9_./-]*'$/.test(part))return part.slice(1,-1);if(/^[A-Z]+$/.test(part)&&Object.prototype.hasOwnProperty.call(env,part))return env[part];throw Error("Nonliteral path expression "+part);}).join(join==="+"?"":"/");};
  for(const m of current.matchAll(/^  const (ROOT|D|STATE|GATE|ATTEMPT|PACKAGE)=(.+);$/gm))jsConstants[m[1]]=literal(m[2],jsConstants,"+");
  for(const m of producer.matchAll(/^(PACKAGE|ROOT|D|STATE|GATE|ATTEMPT) = (.+)$/gm)){
    let e=m[2];if(e.startsWith("Path(")&&e.endsWith(")"))e=e.slice(5,-1);
    pyConstants[m[1]]=literal(e,pyConstants," / ");
  }
  pyConstants.package=pyConstants.workspace+"/"+pyConstants.PACKAGE;
  check("all-path-constants",Object.keys(jsConstants).length===6&&Object.keys(pyConstants).length===8);
  for(const k of ["ROOT","D","STATE","GATE","ATTEMPT"])check("producer-decoder-constant:"+k,jsConstants[k]===pyConstants[k]);
  check("package-constant",jsConstants.PACKAGE===pyConstants.package);
  const jsTable=span(current,"  const selections=[","  ];"),pyTable=span(producer,"    selections = [","    ]");
  const jsRows=[...jsTable.matchAll(/\['([a-z_]+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:jsConstants[m[2]]+m[3]}));
  const pyRows=[...pyTable.matchAll(/\('([a-z_]+)', ([A-Za-z]+) \/ '([^']+)', (ROOT|workspace)\)/g)].map(m=>({role:m[1],path:pyConstants[m[2]]+"/"+m[3]}));
  check("fixed-25-rows",jsRows.length===25&&pyRows.length===25&&contract.fixed_roles.length===25);
  for(let i=0;i<25;i++){check("producer-role:"+i,equal(jsRows[i],pyRows[i]));check("contract-role:"+i,equal(jsRows[i],contract.fixed_roles[i]));}
  check("unique-roles",new Set(jsRows.map(x=>x.role)).size===25);
  check("unique-paths",new Set(jsRows.map(x=>x.path)).size===25);
  check("protocol-exact",current.includes("v.schema==='"+contract.protocol+"'")&&producer.includes("'schema': '"+contract.protocol+"'"));
  check("decoder-function",current.includes("function "+contract.function+"(log) {"));
  check("producer-file-bound",producer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024"));
  check("producer-total-bound",producer.includes("MAX_TOTAL_BYTES = 16 * 1024 * 1024"));
  check("producer-chunk-bound",producer.includes("CHUNK_BYTES = 3072"));
  check("parser-file-bound",current.includes("v.bytes<=4194304"));
  check("parser-total-bound",current.includes("total+v.bytes<=16777216"));
  check("parser-chunk-bound",current.includes("Math.ceil(v.bytes/3072)"));
  for(const [k,v] of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072})){check("contract-bound:"+k,contract[k]===v);check("request-bound:"+k,request[k]===v);check("parent-bound:"+k,parentContract[k]===v);}
  for(const k of ["original_source_commit","original_run_id","original_job_id","original_attempt","original_log_sha256","original_log_bytes","actual_decoder_binding"])check("future-unbound:"+k,contract[k]===null);
  for(const k of ["actual_original_official_source","actual_run","actual_job","actual_attempt","actual_log_sha256","actual_log_bytes"])check("request-unbound:"+k,request[k]===null);
  check("producer-commit-separate",contract.producer_source_commit===null&&contract.producer_publication_bound_by_raw_sha_until_hosted_commit===true);
  const original=contract.original_compiled_evidence;
  const strict=input.actual_strict_review;
  check("strict-peer-status",strict.status==="PASS_NATIVE_SEED196_CONSTRUCTOR_ORIGINAL_STRICT_COMPILE");
  check("separate-genuine-strict-origin",original.source_commit===strict.source_commit&&original.run_id===strict.original_compile.run_id&&original.job_id===strict.original_compile.job_id&&original.attempt===strict.original_compile.attempt);
  check("strict-custody",original.custody_commit===strict.reviewed_commit);
  check("strict-object",original.object_sha256===strict.object_sha256&&original.object_bytes===strict.object_bytes);
  check("strict-source",original.source_sha256===strict.source_sha256);
  check("strict-receipt",original.compile_receipt_sha256===strict.compile_receipt_sha256);
  check("closed-original-intake",original.original_log_and_decode_closed===true&&original.original_artifact_unread===true&&strict.original_intake_closed===true&&strict.original_artifact_reads===0);
  check("no-official-inference",original.official_acceptance===false&&contract.proof_acceptance===false&&contract.original_proof_stage_status==="NOT_INFERRED");
  for(const k of ["source_evaluations","decoder_invocations","original_log_reads"])check("contract-zero:"+k,contract[k]===0);
  for(const k of ["decoder_invocations","original_log_reads","archive_reads","proof_calls"])check("request-zero:"+k,request[k]===0);
  const trees={};
  for(const row of input.directory)if(row.type==="file")trees[row.name]={sha:row.sha,size:row.size,mode:"100644"};
  for(const [path,t]of Object.entries(input.subtrees)){check("scoped-tree-complete:"+path,t.truncated===false);const base=input.directory.find(r=>r.name===path);check("scoped-tree-pin:"+path,base.sha===t.sha);for(const r of t.tree)if(r.type==="blob")trees[path+"/"+r.path]=r;}
  check("fifteen-scoped-paths",Object.keys(trees).length===15);
  for(const [path,body]of Object.entries(files)){const pin=H.identity(body.raw),row=trees[path];check("scoped-identity:"+path,Boolean(row)&&row.sha===pin.git_blob&&row.size===pin.bytes&&row.mode==="100644");}
  const pd=JSON.parse(files["producer_derivation.json"].raw),pp=files["parent/producer_source.py"].raw;
  const ppReview=JSON.parse(files["parent/producer_independent_review.json"].raw);
  check("parent-producer-review-status",ppReview.status==="PASS_PROFILE_CHECKED_NUMERIC_CHARACTERIZATION_FIRST_REPLAY_SOURCE_REVIEW"&&ppReview.hosted_status==="PASS_PROFILE_CHECKED_NUMERIC_CHARACTERIZATION_HOSTED_FIRST_OFFICIAL_PACKET");
  check("parent-producer-reviewed-source",ppReview.reviewed_commit==="301b2db67d4c525c3f26cee1475e566ae46649e1");
  check("parent-producer-pin",H.identity(pp).sha256===pd.parent_sha256&&H.identity(pp).bytes===pd.parent_bytes);
  let produced=pp,pcount=0;
  for(const [i,op]of pd.operations.entries()){
    check("producer-input:"+i,H.identity(produced).sha256===op.input_sha256);
    const at=positions(produced,op.from);check("producer-positions:"+i,equal(at,op.positions_in_input));check("producer-count:"+i,at.length===op.count);
    produced=produced.split(op.from).join(op.to);pcount+=at.length;
    check("producer-output:"+i,H.identity(produced).sha256===op.output_sha256);
    for(const n of op.positions_in_output)check("producer-output-literal:"+i+":"+n,produced.slice(n,n+op.to.length)===op.to);
  }
  check("producer-forward-exact",produced===producer);
  check("producer-five-operations",pd.operation_count===5&&pd.operations.length===5&&pd.replacement_count===5&&pcount===5);
  for(const [i,op]of pd.operations.slice().reverse().entries()){
    check("producer-inverse-input:"+i,H.identity(produced).sha256===op.output_sha256);
    for(const at of op.positions_in_output.slice().reverse()){
      check("producer-inverse-literal:"+i+":"+at,produced.slice(at,at+op.to.length)===op.to);
      produced=produced.slice(0,at)+op.from+produced.slice(at+op.to.length);
    }
    check("producer-inverse-output:"+i,H.identity(produced).sha256===op.input_sha256);
  }
  check("producer-inverse-exact",produced===pp);
  for(const name of ["emit","exact_regular_bytes"]){
    const cut=(src,n)=>{const start=src.indexOf("def "+n+"("),end=src.indexOf("\ndef ",start+1);return src.slice(start,end<0?src.length:end);};
    check("unchanged-producer-body:"+name,cut(producer,name)===cut(pp,name));
  }
  check("producer-no-extra-imports",equal(producer.match(/^import .+$|^from .+$/gm),pp.match(/^import .+$|^from .+$/gm)));
  check("decoder-no-execution-constructs",!/\b(?:eval|fetch|XMLHttpRequest|require|process|spawn|exec)\s*\(/.test(current));
  return {schema:"p196-independent-native-seed196-constructor-official-decoder-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,helpers,exact_roles:jsRows,source_evaluations:0,decoder_invocations:0,fixture_calls:0,original_log_reads:0,archive_reads:0,proof_calls:0};
}
return reviewConstructorOfficialDecoder;