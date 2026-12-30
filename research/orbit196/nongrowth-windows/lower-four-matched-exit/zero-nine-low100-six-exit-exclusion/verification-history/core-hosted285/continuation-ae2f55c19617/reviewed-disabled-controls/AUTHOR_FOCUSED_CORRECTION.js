function checkNative285DonorBindingCorrection(I){
 const ad=JSON.parse(I.baseline.admission.body),addon=JSON.parse(I.addon.body);
 const fields=["bytes","sha256","git_blob_sha1","permissions"];
 const rows=[
  {id:"actual_object_identity",pass:fields.every(k=>addon.carrier.expected_object[k]===ad.object[k]&&addon.identity[k]===ad.object[k])&&addon.carrier.expected_object.module===ad.module&&addon.identity.module===ad.module},
  {id:"exact_original_nine_part_records",pass:addon.carrier.encoding===ad.object.encoding&&addon.carrier.parts.length===ad.object.parts.length&&addon.carrier.parts.every((part,i)=>{const p={...part};delete p.commit;return JSON.stringify(p)===JSON.stringify(ad.object.parts[i])&&part.commit===addon.identity.root_admission.commit;})}
 ];
 return{schema:"p196-native285-focused-donor-selector-correction-v1",count:2,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows};
}
