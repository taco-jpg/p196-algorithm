return function check(X,H,decodeUtf8) {
 const rows=[]; const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function need(ok,label,detail=null){rows.push({label,passed:!!ok,...(detail===null?{}:{detail})});}
 function oneReplace(body,old,value,label){need(body.split(old).length===2,label);return body.replace(old,value);}
 const oldA=JSON.parse(X.original_activation.content),a=JSON.parse(X.selected_activation.content);
 const helper=X.selected["stage_one_exact_blob.py"].content,entry=X.selected["stage_original_blob.py"].content;
 const policy=JSON.parse(X.selected["ORIGINAL_LARGE_BLOB_POLICY.json"].content),workflow=X.selected["workflow.yml"].content;
 const oldHelper=X.original["stage_one_exact_blob.py"].content;
 const request=X.prospective_identity.wire;
 for(const[scope,files]of Object.entries({selected:X.selected,original:X.original})){
  for(const[n,row]of Object.entries(files))need(equal(H.pin(row.content),row.pin),scope+" whole body "+n);
 }
 need(equal(H.pin(X.original_activation.content),X.original_activation.pin),"original manifest identity");
 need(equal(H.pin(X.selected_activation.content),X.selected_activation.pin),"selected manifest identity");
 need(equal(H.pin(X.unchanged_guard.content),X.unchanged_guard.pin),"guard whole identity");
 need(equal(H.pin(X.unchanged_common.content),X.unchanged_common.pin),"common whole identity");
 need(X.unchanged_guard.pin.git_blob==="2b44087b2b74cee86505cca80771d16870f10a18","literal accepted guard");
 need(X.unchanged_common.pin.git_blob==="f11b611f6815f44ae6f966712e0df0a22e49fc83","literal shared common");
 let inv=helper;
 for(const[k,hunks]of [["utf8",X.exact_hunks.utf8],["diagnostic",X.exact_hunks.diagnostic]]){
  for(let i=hunks.length-1;i>=0;i--){const[o,n]=hunks[i];inv=oneReplace(inv,n,o,"helper inverse "+k+" "+i);}
 }
 need(inv===oldHelper,"combined whole inverse recovers executed base64 helper");
 let entryInv=entry;
 for(let i=X.entry_hunks.length-1;i>=0;i--){const[o,n]=X.entry_hunks[i];entryInv=oneReplace(entryInv,n,o,"entry exact inverse "+i);}
 need(entryInv===X.original["stage_original_blob.py"].content,"entry whole inverse");
 let workflowInv=workflow;
 for(let i=X.workflow_hunks.length-1;i>=0;i--){const h=X.workflow_hunks[i];need(workflowInv.split(h.new).length-1===h.count,"workflow inverse occurrence "+i);workflowInv=workflowInv.split(h.new).join(h.old);}
 need(workflowInv===X.original["workflow.yml"].content,"workflow whole inverse");
 function functions(s){const out={},starts=[...s.matchAll(/^(?:(?:def|class) ([A-Za-z_]\w*)[(:]|[A-Z][A-Z0-9_]*\s*=|if __name__)/gm)];for(let i=0;i<starts.length;i++){const m=starts[i];if(!m[1])continue;const end=i+1<starts.length?starts[i+1].index:s.length;out[m[1]]=s.slice(m.index,end).trim();}return out;}
 const before=functions(oldHelper),after=functions(helper);
 for(const[n,body]of Object.entries(before))if(n!=="post_single_blob")need(after[n]===body,"whole unchanged helper definition "+n);
 need(equal(Object.keys(after).filter(n=>!(n in before)).sort(),["exact_utf8_request","safe_blob_error","safe_github_message"]),"exact three added helper functions");
 need((helper.match(/conn\.putrequest\("POST", BLOB_ENDPOINT/g)||[]).length===1,"one fixed POST definition");
 need((helper.match(/^        post_single_blob\(raw, token, deadline, receipt, work\)$/gm)||[]).length===1,"one actual helper POST call");
 need(helper.includes('exact(raw, MEMBER, "PRE_POST_COMPLETE_MEMBER")\n    payload = exact_utf8_request(raw)'),'member verified before UTF8 request');
 need(helper.indexOf('payload = exact_utf8_request(raw)')<helper.indexOf('receipt["post_attempts"] = 1'),'request checked before POST attempt credit');
 need(helper.includes('raw.decode("utf-8", "strict")')&&helper.includes('text.encode("utf-8", "strict") == raw'),'strict original UTF8 roundtrip');
 need(helper.includes('ensure_ascii=False, separators=(",", ":"), allow_nan=False'),'selected deterministic Python wire format');
 need(helper.includes('exact(payload, POST_REQUEST, "EXACT_MEASURED_UTF8_REQUEST")'),'entire measured request checked');
 need(request.bytes===46185155&&request.sha256==="05333ee44d58ca9c7603b872b7f6a553d695b35af50dcb66ef04e6563d06d0d6"&&request.git_blob==="89bc6decea7238f2a83ec99b19bbc8f2887da2d1","prospective exact request pin");
 need(X.prospective_identity.size.old_base64_request_bytes-request.bytes===10488303,"material exact request reduction");
 need(request.bytes<X.prospective_identity.size.old_base64_request_bytes*0.82,"request reduction exceeds18percent");
 need(X.prospective_identity.no_size_cause_inference===true&&X.prospective_identity.no_POST===true,"no causal or transport inference");
 need(equal(H.pin(X.encoder.content),X.encoder.pin)&&X.prospective_identity.encoder_hash_code===X.encoder.pin.git_blob,"actual encoder code locator, not transcribed original error");
 const receipt=X.actual_original_receipt.value;
 need(receipt.post_attempts===1&&receipt.post_http_status===422,"original actual one POST422");
 need(receipt.status==="POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY","original uncertain-outcome qualification");
 need(receipt.member.git_blob==="e00539a1bf4aafd88ddd473e78fc7b32e30d89e8","same fixed original member");
 need(!Object.prototype.hasOwnProperty.call(receipt,"post_error_diagnostic"),"old diagnostic body absent, not fabricated");
 need(helper.includes('if response.status != 201:\n            receipt["post_error_diagnostic"] = safe_blob_error'),'diagnostic precedes fixed failure');
 need(helper.includes('read_response(response, conn, JSON_RESPONSE_MAX, deadline, body.extend)')&&helper.includes("JSON_RESPONSE_MAX = 65536"),"bounded diagnostic body");
 need(helper.includes('for item in errors[:8]:')&&helper.includes('"error_items_omitted"'),"eight diagnostic entries and explicit omission");
 need(helper.includes('HTTPStatus(response.status).phrase')&&!helper.includes('reason = response.reason'),"canonical local reason only");
 need(helper.includes('"raw_response_persisted": False')&&helper.includes('"request_content_persisted": False')&&helper.includes('"response_headers_persisted": False'),"no raw response/request/header retention");
 need(helper.includes('"ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED"'),"unknown diagnostic strings omitted explicitly");
 need(helper.includes('"OVERSIZE_NOT_READ"')&&helper.includes('"UNEXPECTED_ENCODING_NOT_READ"'),"oversized or encoded diagnostic body rejected");
 need(helper.includes('validate_response(response, 201, JSON_RESPONSE_MAX)')&&helper.includes('readback == raw'),"success still needs201 plus exact full raw readback");
 const fixtures=JSON.parse(X.selected["UTF8_REQUEST_FIXTURES.json"].content);
 function unbase64(s){const table="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let acc=0,bits=0,n=0;for(const c of s){if(c==="=")break;const v=table.indexOf(c);if(v<0)throw Error("fixture base64");acc=(acc<<6)|v;bits+=6;if(bits>=8){bits-=8;out[n++]=(acc>>bits)&255;}}if(n!==out.length)throw Error("fixture size");return out;}
 need(fixtures.length===4,"four independent finite wire fixtures");
 for(let i=0;i<fixtures.length;i++){const f=fixtures[i],raw=decodeUtf8(unbase64(f.raw_base64)),wire=decodeUtf8(unbase64(f.expected_wire_base64));need(JSON.stringify({encoding:"utf-8",content:raw})===wire,"V8 independent wire fixture "+i);need(equal(H.pin(wire),f.expected_wire_pin),"fixture whole wire pin "+i);need(JSON.parse(wire).content===raw,"fixture exact original text "+i);}
 const tests=X.selected["test_original_blob_transport.py"].content;
 need((tests.match(/^    def test_/gm)||[]).length===9,"exact nine Python test methods");
 for(const name of ["independent_utf8_wire_fixtures","invalid_utf8_fails_before_any_transport","valid_but_wrong_request_identity_fails_closed","declared_safe_validation_fields","unknown_message_and_arbitrary_fields_never_escape","oversized_body_is_not_read","unexpected_content_encoding_is_not_read","error_array_has_fixed_eight_item_cap","non_json_body_is_not_retained"])need(tests.includes("def test_"+name+"("),"meaningful pure test "+name);
 need(!/\b(?:stage|post_single_blob|get_exact_blob|connection)\(/.test(tests),"tests do not call transport");
 need(entry.includes('run_transport_tests(activation, policy, checkout, evidence)')&&entry.indexOf('        run_transport_tests(')<entry.indexOf('        authorization = {'),"actual pure tests precede authorization");
 need(entry.includes('require(result.wasSuccessful() and result.testsRun == 9\n            and not result.skipped'),'skipped or failed tests block POST');
 need(entry.includes('"COLLECTION.json", "TRANSPORT_TESTS.json"')&&entry.includes('atomic_json(evidence / "TRANSPORT_TESTS.json", record)'),"actual bounded test receipt exported");
 need(equal(policy.pure_tests.test,X.selected["test_original_blob_transport.py"].pin)&&equal(policy.pure_tests.fixtures,X.selected["UTF8_REQUEST_FIXTURES.json"].pin),"policy exact test fixtures");
 need(equal(policy.post_request_identity,request)&&policy.post_encoding==="utf-8","policy exact wire");
 need(policy.limits.post_request_bytes===request.bytes&&policy.limits.post_attempts===1&&policy.limits.automatic_retries===0,"one fixed POST bound remains");
 const oldPolicy=JSON.parse(X.original["ORIGINAL_LARGE_BLOB_POLICY.json"].content);
 for(const k of ["repository","operation","original_run","original_artifact","relay_run","custody_packet","custody_commit","original_member","carrier","layout","preserved_disabled_helper","preserved_disabled_packet","preserved_request_rejection","independent_review_required","permissions","permission_qualification","post_endpoint","readback","original_bytes","future_maintenance"])need(equal(policy[k],oldPolicy[k]),"literal policy "+k);
 for(const k of ["wall_seconds","cpu_seconds","address_space_bytes","file_bytes","post_attempts","automatic_retries","job_minutes"])need(policy.limits[k]===oldPolicy.limits[k],"unchanged resource "+k);
 const pins={...Object.fromEntries(Object.entries(X.selected).map(([n,r])=>[n,r.pin])), "guard.py":X.unchanged_guard.pin,"native_common.py":X.unchanged_common.pin};
 const boot=[...workflow.matchAll(/"([^"\n]+(?:\.py|\.json))":"([0-9a-f]{64})"/g)];
 need(boot.length===11,"all eleven workflow bootstrap pins");
 for(let i=0;i<boot.length;i++)need(pins[boot[i][1]]?.sha256===boot[i][2],"workflow bootstrap "+i+" "+boot[i][1]);
 need((workflow.match(/contents: write/g)||[]).length===1&&!/actions: (?:read|write)/.test(workflow),"same job-onlyContents permission");
 need(workflow.includes("fetch-depth: 8")&&workflow.includes("persist-credentials: false"),"bounded shallow checkout unchanged");
 need(workflow.includes("timeout-minutes: 25")&&workflow.includes("timeout-minutes: 22"),"same finite job/stage caps");
 const base="ef68abcc95f731c37f18798947f42eac46222388";
 need(a.base_commit===base&&equal(a.parents,[base])&&a.event_before===base,"same exact current forward lease");
 need(a.mode==="maintenance_only"&&a.independent_control_review.status==="PENDING","unreviewed candidate fails entry before POST");
 need(entry.includes('BASE = "'+base+'"')&&policy.activation_base===base,"entry/policy lease exact");
 const deltaNames=a.delta.map(r=>r.path).sort(),actualNames=X.candidate_compare.files.map(r=>r.filename).sort();
 need(equal(deltaNames,actualNames)&&deltaNames.length===6,"actual compare exact six paths");
 need(X.candidate_compare.ahead_by===1&&X.candidate_compare.behind_by===0,"single detached successor, no unrelated commits");
 need(X.candidate_commit.sha==="0fe3ac8830518a63252fd3c6030228c25732c395"&&X.candidate_commit.tree.sha==="7182986e09d68fdcac5f825994217a9c19148dd8","actual selected commit/tree");
 need(equal(X.candidate_commit.parents.map(x=>x.sha),[base]),"actual sole parent");
 need(X.candidate_commit.message.endsWith("Terminal-CI-Manifest: "+X.selected_activation.pin.git_blob),"actual manifest trailer");
 let retained=0;
 for(const[path,pin]of Object.entries(oldA.reviewed_files)){
  if(deltaNames.includes(path))continue;
  retained++;need(equal(a.reviewed_files[path],pin),"unchanged execution row "+path);
 }
 need(retained===63&&Object.keys(a.reviewed_files).length===69,"exact63 inherited plus6 selected");
 for(const field of ["unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs","unknown_prior_runs_untouched"])need(equal(a[field],oldA[field]),"literal complete field "+field);
 for(const row of a.delta){const old=oldA.reviewed_files[row.path],selected=a.reviewed_files[row.path];need(equal(row.old,old?{mode:old.mode,git_blob:old.git_blob}:null),"old delta identity "+row.path);need(equal(row.new,{mode:selected.mode,git_blob:selected.git_blob}),"new delta identity "+row.path);const leaf=X.tree_leaf_checks.find(x=>x.path===row.path);need(leaf?.exact===true&&leaf.mode==="100644"&&leaf.blob===selected.git_blob,"actual complete leaf mode/blob "+row.path);}
 need(a.preserved_prior_attempts.length===oldA.preserved_prior_attempts.length+1,"one original run7 history addition");
 need(equal(a.preserved_prior_attempts.slice(0,-1),oldA.preserved_prior_attempts),"every earlier original attempt literal");
 need(a.preserved_prior_attempts.at(-1).evidence_packet===X.original_failure_packet&&a.preserved_prior_attempts.at(-1).raw_lookup_status===404,"actual422 and explicit404 preserved");
 need(X.execution.Python==="NOT_RUN_OFFLINE"&&X.execution.POST==="NOT_RUN"&&X.execution.ref_mutations===0,"no offline Python/network execution claim");
 let testInverse=tests;
 for(const[o,n]of [...X.test_portability.hunks].reverse())testInverse=oneReplace(testInverse,n,o,"test portability inverse "+o.slice(0,35));
 need(testInverse===X.preserved_prior_candidate.selected["test_original_blob_transport.py"].content,"whole original test preserved");
 need(tests.includes("from http import HTTPStatus")&&tests.includes('self.assertEqual(result["canonical_http_reason"], HTTPStatus(422).phrase)'),"local canonical422 phrase, no interpreter-version literal");
 for(const n of ["stage_one_exact_blob.py","stage_original_blob.py","UTF8_REQUEST_FIXTURES.json"])need(equal(X.selected[n],X.preserved_prior_candidate.selected[n]),"portability successor leaves body literal "+n);
 const pp=JSON.parse(X.preserved_prior_candidate.selected["ORIGINAL_LARGE_BLOB_POLICY.json"].content),sp=JSON.parse(X.selected["ORIGINAL_LARGE_BLOB_POLICY.json"].content);
 sp.pure_tests.test=pp.pure_tests.test;need(equal(sp,pp),"portability policy only test pin changed");
 let pw=workflow;
 for(const n of ["test_original_blob_transport.py","ORIGINAL_LARGE_BLOB_POLICY.json"])pw=pw.replace(X.selected[n].pin.sha256,X.preserved_prior_candidate.selected[n].pin.sha256);
 need(pw===X.preserved_prior_candidate.selected["workflow.yml"].content,"portability workflow only two dependent digests");
 return {schema:"p196.original-blob.utf8-diagnostics.author-checks.v1",status:rows.every(r=>r.passed)?"PASS_SOURCE_AND_METADATA_PYTHON_PENDING":"FINDINGS",passed:rows.filter(r=>r.passed).length,failed:rows.filter(r=>!r.passed).length,checks:rows,python_tests:"NOT_RUN_OFFLINE_MANDATORY_BEFORE_POST",POST:0,native:0,ref_mutations:0};
};