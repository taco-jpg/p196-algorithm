return function verifyCurrentNewDonorJoins(H,rawByScope,sourceByScope,selectedManifest){
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>rows.push({name,pass:!!pass});
for(const scope of Object.keys(rawByScope)){
 const R=rawByScope[scope],A=JSON.parse(R.admission.raw),T=JSON.parse(R.transport.raw),S=sourceByScope[scope],O=selectedManifest.objects.find(x=>x.module===A.module);
 for(const k of ["admission","transport","receipt"])ck(scope+" exact complete "+k,eq(H.fingerprint(R[k].raw),R[k].pin));
 ck(scope+" admitted and transported object",eq(A.actual_generated_object,T.original_object));
 ck(scope+" selected exact admitted object",eq(O.expected_object,{module:A.module,...T.original_object}));
 ck(scope+" selected exact original parts",eq(O.parts,T.parts.map(p=>({...p,commit:R.transport.commit}))));
 const receipt=H.fingerprint(R.receipt.raw),bound=A.transport.manifest.public_receipt;
 ck(scope+" opaque receipt original admission",receipt.bytes===bound.bytes&&receipt.sha256===bound.sha256&&receipt.git_blob_sha1===bound.git_blob_sha1);
 ck(scope+" original source hash and import",A.exact_source===S.pin.git_blob_sha1&&eq(H.fingerprint(S.raw),S.pin));
 ck(scope+" admitted three gates recorded",eq(A.actual_gate_commands.map(g=>[g.kind,g.returncode]),[["compile",0],["default_replay",0],["full_literal_audit",0]]));
 ck(scope+" transport same original run",T.original_native_run_id===A.native.run_id);
}
return {schema:"p196-current-new-donor-join-observations-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),observations:rows,original_provider_execution:0,opaque_receipt_parse:0,prior_suites_repeated:0};
};