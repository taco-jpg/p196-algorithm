function buildCurrentAuthority(base) {
 let s=base.slice(base.indexOf("def validate_original_authority("),base.indexOf("def validate_third_column_boundary(")));
 const original=s,groups=[];
 const replacements=[
 ["validate_reviewed_original49","validate_reviewed_original50"],["original49/","original50/"],
 ["FOURTEEN_ACCEPTED_COMPONENT.json","THIRD_ACCEPTED_COMPONENT.json"],["r64-fourteen-plateau-repaired","r64-fourteen-third-column"],
 ["20116","22137"],["cbdcb2b4bb07699474a8ae60b9ae64e86058fd124f7ca8c40aa7d0ac6c13f2ed","0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380"],
 ["ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE","GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"],
 ["c840d53f89c33f012649545d4534907fc8390eb2","b568a091038ad26a1f957cf95ae7071ac2d71d60"],
 ["a0038d8ebc98c28df799ff3dc0d99317bf7ff1cd","78164cada82a735f77e049a846429a92a23a0236"],
 ["afb63fc02714097425ecdcfe94abe0e7d636ba18","1e29247b64bb17ecbb956800844514164753bdc3"],
 ["51988424699","51999213758"],["160740787970","160775213218"],["469460061","469535778"],
 ["45fb78ec09aed157bb123bf5faafd56a42399be7","12da51bfd3a2ae595c46524fd09081efaa304511"],
 ["50159","50692"],["06979c08f44f74165071adcae8874fc924468e1ffe1eda435ae6f33062b8edcb","58ec554fad1cd676f8b4ad021230e41a373e97d40564b6502a64df341a6a1edb"],
 ["49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9","3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"],
 ["a9afaf20b088b68bc3b5fd28343c6acc64d53393559658206955b91319fdf3ac","a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf"],
 ["e0eb9c623f206b73dba5e08eb73a975fccd169daa9ac165a1e889a67f9640f83","e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce"],
 ["3da1c21b85a2ad7f3228dd405ad931fafb62840c","d2bba2f512ddcb61104cb56683a7eb53519301fb"],
 ['saved = read_json(custody_root/"ORIGINAL_SELECTED_BINDINGS.json")','saved = read_json(custody_root/"SELECTED_BODY_BINDINGS.json")["files"]'],
 ['         and row["original_acceptance"]["historical_failure"] == acceptance["historical_failure"]\n',""],
 ["fourteen_extension_authority","third_column_extension_authority"],
 ["ACCEPTED50_HANDOFF","ACCEPTED51_HANDOFF"],["GENUINE_ACCEPTED_FOURTEEN_ORIGINAL_REUSE_ONLY","GENUINE_ACCEPTED_THIRD_ORIGINAL_REUSE_ONLY"],
 ["EXPLICIT_FOURTEEN_NATIVE_ADMISSION_THIRD_COLUMN_SOURCE_ONLY","EXPLICIT_THIRD_NATIVE_ADMISSION_FOURTH_PRUNING_FIFTH_SOURCE_ONLY"],
 ["FOURTEEN_MODULE","THIRD_MODULE"],["FOURTEEN_ENDPOINT","THIRD_ENDPOINT"],
 ["original49_manifest_sha256","original50_manifest_sha256"],["accepted50_manifest_sha256","accepted51_manifest_sha256"],
 ["historical49_authority_unchanged","historical50_authority_unchanged"],["original49_records_and_providers_unchanged","original50_records_and_providers_unchanged"],
 ["GENUINE_ACCEPTED50_INPUT_BINDING","GENUINE_ACCEPTED51_INPUT_BINDING"],["root_fourteen_acceptance_commit","root_third_acceptance_commit"],
 ["Fourteen","ThirdColumn"],["accepted49","accepted50"]
 ];
 for(const[a,b]of replacements){const n=s.split(a).length-1;if(!n)throw Error("Missing exact authority span "+a);groups.push({before:a,after:b,occurrences:n});s=s.split(a).join(b);}
 const preNumeric=s;s=s.replace(/\b(49|50|51|87)\b/g,m=>({"49":"50","50":"51","51":"54","87":"90"}[m]));
 groups.push({method:"simultaneous bounded literal counts",before:preNumeric,after:s});
 return {original,partial:s,groups};
}