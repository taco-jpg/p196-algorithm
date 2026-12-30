return function(H,admissionRaw,sourceRaw,peerRaw,old48,currentManifest,currentIdentities){
const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(admissionRaw),P=JSON.parse(peerRaw).accepted_supplier,m=A.module,O=currentManifest.objects.find(x=>x.module===m),old=old48.objects.find(x=>x.module===m),id=currentIdentities.objects.find(x=>x.module===m),accepted=A.modules.find(x=>x.module===m).object;
ck("original Reflected admission exact genuine supplier pin",eq(H.fingerprint(admissionRaw),P.root_admission));
ck("original Reflected source exact accepted binding",eq(H.fingerprint(sourceRaw),A.source_binding)&&eq(A.source_binding,P.source));
ck("selected raw object equals original admission",["bytes","sha256","git_blob_sha1"].every(k=>O.expected_object[k]===accepted[k]));
ck("saved original three-pass authority retained",A.status==="THREE_PASS_COMPONENT"&&A.saved_compile_default_replay_session===45161&&A.successful_full_audit_session===50425);
ck("selected carrier exact original closed48 archive",eq(O,old)&&O.provenance.archive_sha256===A.native_evidence.sha256);
ck("retained historical raw identity equals admission",["bytes","sha256","git_blob_sha1"].every(k=>id[k]===accepted[k]));
return {schema:"p196-native245-original-reflected-donor-joins-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),observations:rows,native_or_original_suite_execution:0,carrier_retrieval_decode:0,source_proof_review:0};
};