/* Exact genuine Actual369 input assembly only; no decoder or actual verifier call. */
function loadIndependentActual369Input(bodies,U){
 const expected={"template":{"bytes":1040185,"computed_git_blob":"82c1c6867613da01a2115d26664b2191a1223a1e","sha256":"90c9efd8e153b6f24c9fd8cad4b5993dd6bf0f661641ca5050cfe7963afcba98"},"handoff":{"bytes":2615,"computed_git_blob":"07234cd12f094fafd6d6fd155ad3b0e08168b0ab","sha256":"6aa6f624f0e6c14cb3de0594dba34af6d05e2194f83852e1a2444102132d2cd4"},"native_input":{"bytes":1821617,"computed_git_blob":"8e4f9acc6b978696adf42b993b4690a3b0a583a9","sha256":"d5092c4c177cc5cd93732f77f999709594b247d7f46e1aaccf9b9444dfad02ce"},"native_result":{"bytes":4865835,"computed_git_blob":"49325996df1d5c4c4afbec0999a2f2df4ad21554","sha256":"d6ab6c3b89ac678405dfc51b899d6168c9a2f1c02a0bf96512a28eb1d4d0abd2"},"host_input":{"bytes":3833374,"computed_git_blob":"e3937bcd25dbe704dc94c0c67d4ea2e320e3191c","sha256":"8f1acb7d64f506b573a87c2a06b513888fdd4ebc3536d27697acf1f215a04a5c"},"host_result":{"bytes":44894,"computed_git_blob":"dcf05cce5d5fdcc25d3860fbf0846473f6f0f77c","sha256":"5413eb7402e8335bf324302e37c5dd2bc8d44ae8733379488aa24f2d09b0ce9a"},"assembled_input":{"bytes":12259466,"computed_git_blob":"99e187d9e34d992e35db882dedcc5e964062120d","sha256":"581383d13e35f227f54238d2024d0e6cca5207f6d45cd0b462771d7d00019a18"}};
 const rec=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 for(const k of ["template","handoff","native_input","native_result","host_input","host_result"]){
  if(typeof bodies[k]!=="string")throw Error("Missing complete "+k);
  U.assertIdentity(rec(bodies[k]),expected[k],"Complete "+k);
 }
 const I=JSON.parse(bodies.template),H=JSON.parse(bodies.handoff);
 I.status="GENUINE_ROOT_SUPPLIED_CURRENT_ORIGINALS";
 for(const k of ["native_input","native_result","host_input","host_result"])I.originals[k]={body:bodies[k],record:expected[k]};
 I.expected_execution=H.expected_execution;I.expected_original_log=H.expected_original_log;I.expected_wrapper_records=H.expected_wrapper_records;
 U.assertIdentity(rec(JSON.stringify(I,null,2)+"\n"),expected.assembled_input,"Complete independent Actual369 input");
 return I;
}
