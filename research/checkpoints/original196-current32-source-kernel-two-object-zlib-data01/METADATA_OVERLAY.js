
function applySourceKernelDataOverlay(controller,decoder,H){
 const replacements=[
 ['    descriptor = {"schema": "p196-exact-zlib-object-carrier-v1", "original_path": OBJECT_MEMBER,',
  '    descriptor = {"schema": "p196-exact-zlib-source-kernel-object-carrier-v1", "original_path": OBJECT_MEMBER,'],
 ['                  "original_full_PASS_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION}',
  '                  "original_source_compile_kernel_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION,\n                  "imported_driver_status": "IMPORTED_AXIOM_AUDIT_REJECTED", "no_acceptance_credit": True}'],
 ['    receipt = {"schema": "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1", "status": "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION",',
  '    receipt = {"schema": "P196_SOURCE_KERNEL_OBJECT_ZLIB_DATA_RECEIPT_V1", "status": "EXACT_SOURCE_KERNEL_OBJECT_COMPRESSED_DATA_ONLY",'],
 ['               "original_full_PASS_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION,',
  '               "original_source_compile_kernel_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION,\n               "imported_driver_status": "IMPORTED_AXIOM_AUDIT_REJECTED", "no_acceptance_credit": True,']
 ];
 const spans=replacements.map(([before,after])=>{const at=controller.indexOf(before);if(at<0||controller.indexOf(before,at+1)>=0)throw Error("Unique exact metadata span");return{offset:at,before,after};}).sort((a,b)=>a.offset-b.offset);
 let code=controller;for(const s of spans.slice().reverse())code=code.slice(0,s.offset)+s.after+code.slice(s.offset+s.before.length);
 let shift=0;const inverse=spans.map(s=>{const out={offset:s.offset+shift,before:s.after,after:s.before};shift+=s.after.length-s.before.length;return out;});
 let fn=decoder.slice(decoder.indexOf("function zlibTransport("));
 if(!fn.startsWith("function zlibTransport(")||!fn.trim().endsWith("}"))throw Error("Exact inherited zlib decoder boundary");
 const decoderReplacements=[
 ["function zlibTransport(","function sourceKernelZlibTransport("],
 ["original_full_PASS_receipt","original_source_compile_kernel_receipt"],
 ["p196-exact-zlib-object-carrier-v1","p196-exact-zlib-source-kernel-object-carrier-v1"],
 ["EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION","EXACT_SOURCE_KERNEL_OBJECT_COMPRESSED_DATA_ONLY"],
 ['if(!sameIdentity(d.identity,complete.descriptor)',
  'if(descriptor.imported_driver_status!=="IMPORTED_AXIOM_AUDIT_REJECTED"||receipt.imported_driver_status!=="IMPORTED_AXIOM_AUDIT_REJECTED"||descriptor.no_acceptance_credit!==true||receipt.no_acceptance_credit!==true||receipt.schema!=="P196_SOURCE_KERNEL_OBJECT_ZLIB_DATA_RECEIPT_V1"||Object.hasOwn(descriptor,"original_full_PASS_receipt")||Object.hasOwn(receipt,"original_full_PASS_receipt"))throw Error("Partial-proof DATA classification");if(!sameIdentity(d.identity,complete.descriptor)'],
 ["P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1","P196_SOURCE_KERNEL_ZLIB_DATA_ROOT_RECONSTRUCTION_V1"],
 ['mode:"BOUNDED_ZLIB_GIT",run:','mode:"BOUNDED_ZLIB_GIT",imported_driver_status:"IMPORTED_AXIOM_AUDIT_REJECTED",no_acceptance_credit:true,run:']
 ];
 for(const [before,after]of decoderReplacements){if(!fn.includes(before))throw Error("Missing decoder exact counterpart");fn=fn.split(before).join(after);}
 const outputDecoder=decoder.slice(0,decoder.indexOf("function zlibTransport("))+fn;
 return {controller:code,decoder:outputDecoder,delta:{schema:"P196_SOURCE_KERNEL_DATA_METADATA_OVERLAY_V1",offset_unit:"UTF16 code units",baseline:H(controller),result:H(code),spans,inverse_spans:inverse,
 decoder_baseline:H(decoder),decoder_result:H(outputDecoder),decoder_replacements:decoderReplacements,
 scope:"Only descriptor/receipt metadata classification changes in recover;12 other functions and all extraction/network/chunk/resource/native-counter code remain literal."}};
}
