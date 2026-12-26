function validateLookupProtocolAndCounts(F,C,H) {
 const checks=[],check=(id,ok)=>checks.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=JSON.parse(F["decoder/decoder_contract.json"]),e=JSON.parse(F["stdout_export_contract.json"]),index=JSON.parse(F["checkout_payload_index.json"]),requirements=JSON.parse(F["requirements.json"]);
 const decoder=F["decoder/decode_owned_official_stdout.js"],producer=F["print_retained_diagnostics.py"],restorer=F["restore_inputs.py"],coordinator=F["run_first_official.py"];
 const oldDecoder=F["history/accepted_edge_official_80e626d5/decoder/decode_owned_official_stdout.js"];
 const packageRoot="/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix;
 const base={ROOT:C.root,D:C.root+"/"+C.d,STATE:C.root+"/"+C.d+"/hosted_first_official",GATE:C.root+"/"+C.d+"/official_gate",ATTEMPT:C.root+"/"+C.d+"/official_gate/transport_kernel_verification/"+C.group+"/attempt_0001",PACKAGE:packageRoot,package:packageRoot};
 function resolve(expression,separator){return expression.trim().split(separator).map(term=>{term=term.trim();if(Object.hasOwn(base,term))return base[term];if(/^'[^']*'$/.test(term))return term.slice(1,-1);throw Error("Literal path expression only: "+term);}).join(separator===" / "?"/":"");}
 const decoderBlock=decoder.split("const selections=[")[1].split("];")[0];
 const decoderRows=[...decoderBlock.matchAll(/^\s*\['([^']+)',(.+?)\],?\s*$/gm)].map(m=>({role:m[1],path:resolve(m[2],"+")}));
 const producerBlock=producer.split("    selections = [")[1].split("\n    ]")[0];
 const producerRows=[...producerBlock.matchAll(/^\s*\('([^']+)', (.+), (workspace|ROOT)\),\s*$/gm)].map(m=>({role:m[1],path:resolve(m[2]," / ")}));
 check("25-decoder-records",decoderRows.length===25);check("25-producer-records",producerRows.length===25);
 for(let i=0;i<25;i++){check("ordered-role-path-"+i,eq(decoderRows[i],producerRows[i])&&eq(decoderRows[i],c.fixed_roles[i])&&eq(c.fixed_roles[i],e.fixed_roles[i]));}
 const declarations=[
  ["decoder-root",decoder.includes("const ROOT='"+C.root+"'")],
  ["decoder-d",decoder.includes("const D=ROOT+'/"+C.d+"'")],
  ["decoder-state",decoder.includes("const STATE=D+'/hosted_first_official'")],
  ["decoder-gate",decoder.includes("const GATE=D+'/official_gate'")],
  ["decoder-attempt",decoder.includes("const ATTEMPT=GATE+'/transport_kernel_verification/"+C.group+"/attempt_0001'")],
  ["decoder-package",decoder.includes("const PACKAGE='"+packageRoot+"'")],
  ["producer-package",producer.includes("PACKAGE = '"+C.prefix+"'")],
  ["producer-root",producer.includes("ROOT = Path('"+C.root+"')")],
  ["producer-d",producer.includes("D = ROOT / '"+C.d+"'")],
  ["producer-attempt",producer.includes("ATTEMPT = GATE / 'transport_kernel_verification/"+C.group+"/attempt_0001'")]
 ];
 for(const [id,ok]of declarations)check(id,ok);
 const spans=[
  ["sha256Bytes","function sha256Bytes(","function decode"],
  ["encode","  function encode(bytes) {","  function decode(value) {"],
  ["decode","  function decode(value) {","  const ROOT="],
  ["sameObject","  function sameObject(a,b) {","  function header(v) {"],
  ["header","  function header(v) {","  const files={}"]
 ];
 const helperPins=[];
 for(const [name,start,end]of spans){const get=s=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Helper boundary "+name);return s.slice(a,b);};const before=get(oldDecoder),after=get(decoder);check("unchanged-byte-helper-"+name,before===after);helperPins.push({name,...H(after),exact_parent_equal:before===after});}
 const bound=s=>s.slice(s.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),s.indexOf("  const alphabet="));
 const currentBound=bound(decoder);check("complete-input-bound-unchanged",currentBound===bound(oldDecoder));
 check("input-bound-before-split-json",decoder.indexOf("for(const point of log)")<decoder.indexOf("log.split(")&&decoder.indexOf("for(const point of log)")<decoder.indexOf("JSON.parse("));
 check("input-bound-64MiB",currentBound.includes("67108864")&&c.maximum_original_log_utf8_bytes===67108864&&e.maximum_original_log_utf8_bytes===67108864);
 check("surrogate-refusal",currentBound.includes("code>=0xD800&&code<=0xDFFF")&&c.unpaired_utf16_surrogates_refused===true);
 check("raw-output-caps",c.maximum_file_bytes===4194304&&c.maximum_total_bytes===16777216&&c.chunk_bytes===3072&&e.maximum_file_bytes===4194304&&e.maximum_total_bytes===16777216&&e.chunk_bytes===3072);
 check("destination-guard",restorer.includes("len(rows) == len({x['path'] for x in rows}) == int('"+requirements.required_paths+"')"));
 check("distinct-payload-guard",restorer.includes("len(contents) == int('"+requirements.distinct_payloads+"')"));
 check("requirements-path-guard",restorer.includes("requirements['required_paths'] == int('"+requirements.required_paths+"')"));
 check("checkout-count-guard",restorer.includes("len(index['entries']) == "+index.entry_count+",")&&restorer.includes("index['entry_count'] == "+index.entry_count+" and"));
 check("checkout-total-guard",restorer.includes("index['total_payload_bytes'] == "+index.total_payload_bytes+" and"));
 check("checkout-maximum-guard",restorer.includes("index['maximum_payload_bytes'] == "+index.maximum_payload_bytes+","));
 check("current-plan-review-count",coordinator.includes("review['protected_paths'] == "+requirements.required_paths+" and"));
 check("original-source-count",coordinator.includes("len(parent_inventory['files']) == 216,"));
 check("current-three-imported-audits",coordinator.includes("invocation['fresh_endpoint_audits'] == 3,"));
 for(const p of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])check("consumed-helper-"+p,restorer.includes("self.package / '"+p+"'"));
 for(const key of ["original_source_commit","original_run_id","original_job_id","original_attempt","original_log_sha256","original_log_bytes","actual_decoder_binding"])check("future-decoder-null-"+key,c[key]===null&&e[key]===null);
 check("known-compile-distinct",c.original_compiled_evidence.source_commit===C.original_source&&c.original_compiled_evidence.object_sha256===C.object_sha256&&c.original_compiled_evidence.root_strict_review_commit===C.root_adoption_commit&&c.original_compiled_evidence.original_log_and_decode_closed===true);
 check("strict-bound-official-pending",c.genuine_strict_acceptance_bound===true&&c.official_acceptance===false&&c.proof_acceptance===false);
 return {schema:"p196-native-lookup-official-protocol-and-consumed-counts-validation-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,helper_pins:helperPins,complete_input_bound:H(currentBound),ordered_roles:decoderRows,source_only:true,source_evaluations:0,decoder_calls:0,fixture_calls:0,subject_calls:0,original_calls:0};
}

