const r=(function(input){
const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
for(const[k,p]of Object.entries(input.pins))if(H.textPin(input[k]).git_blob!==p.git_blob)throw Error("input "+k);
const names=["same_canonical_next_columns","same_actual_adjacent_columns"];
const helpers=names.map(name=>{const n="private theorem "+name,a=input.donor.indexOf(n),b=input.donor.indexOf("\nprivate theorem ",a+n.length);if(a<0||b<a||input.original.includes(n))throw Error("helper "+name);return input.donor.slice(a,b).trimEnd()+"\n\n";});
const point=input.original.indexOf("\ntheorem actual196_older_third_group3_matched_nine_exit");if(point<0)throw Error("insertion");
const directImport="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n";
const attribution="\n-- Literal reuse of both private helpers from source303eaf571b1e1b77d43416c8ff470e9959ecffad.\n";
const insertion=attribution+helpers.join(""),source=directImport+input.original.slice(0,point)+insertion+input.original.slice(point+1);
if(source.slice(directImport.length).replace(insertion,"\n")!==input.original)throw Error("inverse");
if(U.signature(source,"actual196_older_third_group3_matched_nine_exit").source_type!==U.signature(input.original,"actual196_older_third_group3_matched_nine_exit").source_type)throw Error("type");
return{source,audit:input.audit,helpers,diagnostic:{schema:"p196-rich-exit-r2-repair-v1",status:"SOURCE_ONLY_UNCOMPILED",original:input.pins.original,donor:input.pins.donor,audit:input.pins.audit,local_helpers:names,public_type_unchanged:true,audit_unchanged:true,exact_inverse:true,direct_import:directImport.trim(),public_provider:"bddb63494cb05566e4013ecc37bb0ad00c35c7d6",provider_key:"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9",old_R1:"9b649b4f8bbf69b3bf6aabf9de24de19bcdeb086",old_R1_status:"STATIC_NESTED_PRIVATE_HELPER_BLOCKED",native:0}};

})(input);
const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
const old="  exact ⟨hRich.1, ⟨matchedStop, hMatched⟩, matchedStop, ⟨hMatched, hExit⟩, hMid⟩", replacement="  obtain ⟨hSixFrame, hMatch8, hEightCases, hMSevenNotZero, hMSevenNotNine,\n    hNineConditional⟩ := hRich.1\n  exact ⟨hSixFrame, hMatch8, hEightCases, hMSevenNotZero, hMSevenNotNine,\n    hNineConditional, ⟨matchedStop, hMatched⟩, matchedStop, ⟨hMatched, hExit⟩, hMid⟩";
if(r.source.split(old).length!==2)throw Error("unique constructor");
const source=r.source.replace(old,replacement);
if(source.replace(replacement,old)!==r.source)throw Error("proof inverse");
if(U.signature(source,"actual196_older_third_group3_matched_nine_exit").source_type!==U.signature(r.source,"actual196_older_third_group3_matched_nine_exit").source_type)throw Error("type");
return {source,audit:r.audit,diagnostic:{...r.diagnostic,schema:"p196-rich-exit-r3-proof-constructor-repair-v1",previous_source:H.textPin(r.source),previous_status:"STATIC_FINAL_CONJUNCTION_CONSTRUCTOR_BLOCKED",proof_only_change:true,public_type_unchanged:true,audit_unchanged:true,old_constructor:old,new_constructor:replacement,old35_six_fields_preserved:true,native:0}};
