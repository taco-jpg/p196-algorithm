const checks=[]; const ok=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const O=I.original,N=I.selected,A=I.selected_activation,B=I.original_activation;
const pin=s=>H.pin(s);const head="9ab4ecbc53a3f0e954a1f43498aa4373720f1c7f";
const marker="UNTRUSTED_ERROR_VALUE_3F260AC2_MUST_NOT_ESCAPE";
ok("old test fixed identity",pin(O["test_original_blob_transport.py"]).git_blob==="cdaaafdc6220050d4477942dfc563e1afea34617");
ok("only two complete test literals",N["test_original_blob_transport.py"]===O["test_original_blob_transport.py"].replaceAll('"OMIT"','"'+marker+'"'));
ok("exact original two literals",O["test_original_blob_transport.py"].split('"OMIT"').length===3);
ok("new marker does not collide",!I.unchanged_helper.content.includes(marker));
ok("old marker collision source witness",I.unchanged_helper.content.includes("ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED"));
ok("nine tests remain", (N["test_original_blob_transport.py"].match(/    def test_/g)||[]).length===9);
ok("entry only base replacement",N["stage_original_blob.py"]===O["stage_original_blob.py"].replace('BASE = "ef68abcc95f731c37f18798947f42eac46222388"','BASE = "'+head+'"'));
const oldP=JSON.parse(O["ORIGINAL_LARGE_BLOB_POLICY.json"]),newP=JSON.parse(N["ORIGINAL_LARGE_BLOB_POLICY.json"]);
oldP.activation_base=head;oldP.pure_tests.test=pin(N["test_original_blob_transport.py"]);
ok("only policy base and test pin",eq(oldP,newP));
let workflow=O["workflow.yml"];for(const n of ["test_original_blob_transport.py","stage_original_blob.py","ORIGINAL_LARGE_BLOB_POLICY.json"]){workflow=workflow.replaceAll(pin(O[n]).sha256,pin(N[n]).sha256);}
ok("only derived workflow checksums",workflow===N["workflow.yml"]);
ok("helper exact baseline",pin(I.unchanged_helper.content).git_blob==="422e1280707d486eda2cfbecad2727429d7d7e97");
ok("fixtures exact baseline",pin(I.unchanged_fixtures.content).git_blob==="8bf9d57df48c12fe4b081bc8f7a08be8fc237aaa");
for(const [path,row]of Object.entries(A.reviewed_files)){if(A.delta.some(x=>x.path===path))continue;ok("literal execution:"+path,eq(row,B.reviewed_files[path]));}
for(const field of ["unchanged_policy_files","reviewed_maintenance_files","prospective_utf8_request","workflow","unknown_prior_runs_untouched"]){ok("literal "+field,eq(A[field],B[field]));}
ok("four exact modified paths",I.actual_compare.files.length===4 && I.actual_compare.files.every(f=>A.delta.some(d=>d.path===f.filename&&d.new.git_blob===f.sha)&&f.status==="modified"));
ok("actual candidate commit",I.actual_commit.sha==="263ae9484b7e80c4dd5538a6a56356a4ae157684");
ok("actual tree",I.actual_commit.tree.sha==="beeb79851bf82f85e37da95bd673bb0137902793");
ok("sole actual parent",I.actual_commit.parents.length===1&&I.actual_commit.parents[0].sha===head);
ok("live branch unchanged",I.actual_ref.object.sha===head);
ok("manifest exact leases",A.base_commit===head&&eq(A.parents,[head])&&A.event_before===head);
ok("manifest maintenance only",A.mode==="maintenance_only");
ok("review-only pending",A.independent_control_review.status==="PENDING");
ok("manifest trailer",I.actual_commit.message.endsWith("Terminal-CI-Manifest: fee4bb3dd22c8762185a40db91d26b7a44bb18b2"));
ok("helper permission unchanged",eq(newP.permissions,JSON.parse(O["ORIGINAL_LARGE_BLOB_POLICY.json"]).permissions));
ok("one POST no retry",newP.limits.post_attempts===1&&newP.limits.automatic_retries===0);
ok("all tests gate before authorization",N["stage_original_blob.py"].indexOf("        run_transport_tests(activation, policy, checkout, evidence)")<N["stage_original_blob.py"].indexOf("        authorization = {"));
ok("no skip/failure bypass",N["stage_original_blob.py"].includes("require(result.wasSuccessful() and result.testsRun == 9")&&N["stage_original_blob.py"].includes("and not result.skipped"));
return {checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length};
