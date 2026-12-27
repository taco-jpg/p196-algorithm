function compareCurrentDecoderSpans(donor,current,H){
 const spec=[["sha256Bytes","function sha256Bytes(input) {","\nfunction decodeSavedTableCanonicalPath"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const ROOT="],["sameObject","  function sameObject(a,b) {","  function header(v) {"],["header","  function header(v) {","  const files="],["whole_UTF8_gate","  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet="]];
 return spec.map(([name,a,b])=>{
  const left=donor.indexOf(a),right=donor.indexOf(b,left),newLeft=current.indexOf(a),newRight=current.indexOf(b,newLeft);
  if(Math.min(left,right,newLeft,newRight)<0)throw Error("Missing exact current decoder span "+name);
  const oldRaw=donor.slice(left,right),newRaw=current.slice(newLeft,newRight);
  return{name,donor_utf16_offset:left,current_utf16_offset:newLeft,donor:H.pinText(oldRaw),current:H.pinText(newRaw),status:oldRaw===newRaw?"PASS":"FAIL"};
 });
}
