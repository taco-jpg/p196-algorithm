return function verifyWholeStrongWireInverse(H,originalRaw,currentRaw,derivationRaw){
"use strict";const D=JSON.parse(derivationRaw),checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error("STRONG_WIRE_INVERSE:"+id);},eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
ck("exact-derivation",H.pin(derivationRaw).git_blob==="5c8fa60682536de4943951b241daec08b5308ba6"&&D.conditions===77&&D.checks.every(x=>x.pass===true));
ck("complete-original-identity",eq(H.pin(originalRaw),D.original_binding)&&D.original_binding.git_blob==="3e55bc099ac800808c0fb438fa81212f2127fdba");
ck("complete-current-identity",eq(H.pin(currentRaw),D.current_binding)&&D.current_binding.git_blob==="e350b1eb73bdc61234f9e8aa69421b25222eec37");
ck("ASCII-byte-offset-domain",/^[\x00-\x7f]*$/.test(originalRaw)&&/^[\x00-\x7f]*$/.test(currentRaw));
ck("exact-three-whole-fields",D.wire_spans.length===3&&JSON.stringify(D.wire_spans.map(x=>x.path))===JSON.stringify([["binding_metadata","compiler_policy_execution"],["binding_metadata","control_files"],["expanded_identity"]])&&D.wire_inverse_spans.length===3);
let out="",pos=0,shift=0;
for(let i=0;i<3;i++){const s=D.wire_spans[i],inv=D.wire_inverse_spans[i];ck("nonoverlap/"+i,Number.isSafeInteger(s.offset)&&s.offset>=pos);ck("literal-before/"+i,originalRaw.slice(s.offset,s.offset+s.removed_utf8.length)===s.removed_utf8);ck("paired-inverse/"+i,inv.offset===s.offset+shift&&inv.removed_utf8===s.inserted_utf8&&inv.inserted_utf8===s.removed_utf8);out+=originalRaw.slice(pos,s.offset)+s.inserted_utf8;pos=s.offset+s.removed_utf8.length;shift+=s.inserted_utf8.length-s.removed_utf8.length;}
out+=originalRaw.slice(pos);ck("whole-forward-byte-equality",out===currentRaw);let inverse=currentRaw;
for(const [i,s]of D.wire_inverse_spans.slice().reverse().entries()){ck("literal-after/"+i,inverse.slice(s.offset,s.offset+s.removed_utf8.length)===s.removed_utf8);inverse=inverse.slice(0,s.offset)+s.inserted_utf8+inverse.slice(s.offset+s.removed_utf8.length);}
ck("whole-inverse-byte-equality",inverse===originalRaw);
const O=JSON.parse(originalRaw),C=JSON.parse(currentRaw);
ck("all-top-level-keys-literal",JSON.stringify(Object.keys(O))===JSON.stringify(Object.keys(C)));
for(const k of Object.keys(O).filter(x=>!["binding_metadata","expanded_identity"].includes(x)))ck("whole-unchanged-field/"+k,JSON.stringify(O[k])===JSON.stringify(C[k]));
ck("all-binding-metadata-keys-literal",JSON.stringify(Object.keys(O.binding_metadata))===JSON.stringify(Object.keys(C.binding_metadata)));
for(const k of Object.keys(O.binding_metadata).filter(x=>!["compiler_policy_execution","control_files"].includes(x)))ck("whole-unchanged-binding/"+k,JSON.stringify(O.binding_metadata[k])===JSON.stringify(C.binding_metadata[k]));
ck("exact-native-index-counts",C.tracked_rows.length===68450&&C.directories.length===10425&&C.native_indices.length===8185&&C.mathematical_indices.length===8181&&C.module_indices.length===7492);
return{schema:"p196.strong-full-complete-wire-inverse-check.v1",status:"PASS_WHOLE_THREE_SPAN_FORWARD_INVERSE",conditions:checks.length,checks,original:D.original_binding,current:D.current_binding,derivation:H.pin(derivationRaw),wire_spans:3,entire_unmodified_wire_fields_literal:true,expanded_identity_recomputed_here:false,current_Python:null,current_cache_census:null,current_native:null,qualification:"This bounded pass verifies both complete wire identities and the exact three-span whole inverse. The separately sealed77-condition constructor also verifies expanded codec identities; this pass does not relabel that earlier computation as a fresh expansion."};
};