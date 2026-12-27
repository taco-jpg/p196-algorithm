function retainSmall11CompressedOriginals(auth,H){
if(auth.failed.length||auth.passed!==280||auth.envelopes.length!==3||auth.raw_object_decode_performed!==false)throw Error("Original metadata authentication prerequisite");
const outputs=[];
for(const row of auth.envelopes){
 const data=H.decode(row.base64),pin=H.pinBytes(data);
 if(pin.bytes!==row.compressed_bytes||pin.sha256!==row.compressed_sha256||pin.bytes>67108864)throw Error("Compressed original identity "+row.module);
 if(data[0]!==31||data[1]!==139||data[2]!==8)throw Error("Original gzip envelope header "+row.module);
 if(H.encode(data)!==row.base64)throw Error("Canonical original base64 "+row.module);
 outputs.push({module:row.module,pin,base64:row.base64,original_envelope:row.envelope,declared_raw_object:row.raw_object,compressed_identity:"EXACT",raw_decode_and_identity_verification:"MANDATORY_PENDING_BEFORE_NEW_INSTALL"});
}
return{schema:"p196-small11-compressed-originals-retention-v1",status:"THREE_ORIGINAL_COMPRESSED_IDENTITIES_EXACT",outputs,base64_decodes:3,gzip_decodes:0,raw_object_installs:0,original_endpoint_requests:0,source_invocations:0,canonical_acceptance:false,ledger_adoption:false};
}
