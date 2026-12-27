function assembleWitnessReviewInput(files,transport,hashAndSourcePrelude){
  const {H,U}=new Function(hashAndSourcePrelude+"return {H,U};")();
  const input={
    schema:"p196-independent-finite-center-witness-review-input-v1",
    subject:{module:"P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness",source_packet:"5dce58647acc386f7e6000188a324d9b0a3394c9",source:"7aad3f2ab55cacc0dca5a73b93be6a3b79441984",audit:"291d4cc4a37ba57547790871d679756fec12e154",expected_public_arguments:[0,0,0]},
    source_raw:files["GroupThreeFiniteCenterWitness.lean"],
    audit_raw:files["full_type_audit.lean"],
    foundation_raw:files["Foundation.lean"],
    foundation_api_raw:files["FOUNDATION_API.json"],
    provenance_raw:files["PROVENANCE.json"],
    packet_raw:files["SOURCE_PACKET.json"],
    transport:[10488,10489,10490,10491].map(seq=>({seq,raw:transport[seq]})),
    inspection_history:[{stage:"read-only audit/Foundation inspection",status:"TOOL_SCRIPT_PARSE_ERROR",error:"SyntaxError: Unexpected token ':'",correction:"Removed an unused malformed ternary in the metadata-only marker display.",source_or_audit_changed:false,reviewer_executed:false}],
    reviewer_history:[],
    method:"Independent BigInt decimal reversal and column arithmetic derived from the literal source. The author builder, author report, graph input and model search are not executed.",
    boundaries:{native:0,host:0,github_get:0,provider_original:0,ref:0,lease:0}
  };
  const raw=U.json(input),pin=H.textPin(raw);
  if(pin.git_blob!=="08b66069363afc3491af401844ae9809f68c95f1"||pin.bytes!==371493||pin.sha256!=="ec8acba1181160a6cfb1742ccc188623db16a086b0d3dd603e81d87f3260347f")throw Error("Input assembly mismatch");
  return raw;
}
