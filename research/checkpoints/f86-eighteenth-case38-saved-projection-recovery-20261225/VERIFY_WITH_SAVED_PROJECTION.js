"use strict";
function verifyCase59WithSavedProjection(input,H,verifierSource,codecSource,saved,bindings) {
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const requireBound=(pass,message)=>{if(!pass)throw Error(message);};
 requireBound(H.fingerprint(verifierSource).sha256===bindings.verifier_sha256,"Verifier identity mismatch");
 requireBound(H.fingerprint(codecSource).sha256===bindings.codec_sha256,"Codec identity mismatch");
 requireBound(H.fingerprint(input.original_log).sha256===bindings.original_log_sha256,"Original log identity mismatch");
 requireBound(eq(input.context.compact_decoder.expected_projection,bindings.expected_projection),"Expected projection changed");
 requireBound(eq(saved.receipt,bindings.projection_receipt),"Saved projection receipt changed");
 requireBound(saved.files.length===bindings.files.length,"Saved file count changed");
 const C0=new Function(codecSource+";return {compactBase64Decode,compactUTF8};")();
 for(let i=0;i<saved.files.length;i++) {
  const f=saved.files[i],p=bindings.files[i];
  requireBound(eq(Object.fromEntries(Object.entries(f).filter(([k])=>k!=="base64")),bindings.projection_receipt.files[i]),"Saved file complete metadata changed");
  requireBound(f.path===p.path&&f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob_sha1===p.git_blob_sha1,"Saved file metadata changed");
  const bytes=C0.compactBase64Decode(f.base64,f.bytes);
  requireBound(bytes.length===p.bytes&&H.sha256bytes(bytes)===p.sha256,"Saved file bytes changed");
 }
 let cachedProjectionReturns=0;
 const C={compactBase64Decode:C0.compactBase64Decode,compactUTF8:C0.compactUTF8,
  decodeCompactProjection(log,providedH,expected) {
   requireBound(cachedProjectionReturns===0,"Saved projection requested twice");
   requireBound(log===input.original_log&&providedH===H&&eq(expected,bindings.expected_projection),"Saved projection request changed");
   cachedProjectionReturns++;
   return saved;
  }};
 const result=new Function(verifierSource+";return verifyCase59Original;")()(input,H,C);
 requireBound(cachedProjectionReturns===1,"Verifier did not retrieve saved projection exactly once");
 return {result,adapter_receipt:{schema:1,cached_projection_returns:cachedProjectionReturns,compact_decoder_invocations:0,original_provider_requests:0,native_processes:0,unchanged_verifier_sha256:bindings.verifier_sha256,unchanged_codec_sha256:bindings.codec_sha256}};
}
