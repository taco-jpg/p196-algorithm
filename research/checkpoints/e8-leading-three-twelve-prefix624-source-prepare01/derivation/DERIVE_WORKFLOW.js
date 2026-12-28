function deriveLeading312Workflow(i){
 const once=(t,a,b)=>{if(t.split(a).length!==2)throw Error("Expected one workflow region: "+a);return t.replace(a,b);};
 let t=i.donor;
 const block=t.match(/          sparse-checkout: \|\n((?:            \/[^\n]+\n)+)/);
 if(!block)throw Error("Sparse checkout block absent");
 t=once(t,block[1],i.paths.map(p=>"            /"+p+"\n").join(""));
 const edits=[
 ["e8-postseven-late-foundation624-source-prepare02",i.config.slug],
 ["e8_postseven_late_foundation624_source_prepare02_v1",i.config.dir.split("/").at(-1)],
 ["e8-postseven-late-foundation624-checkout",i.config.checkout],
 ["postseven_late_foundation62402","leading_three_twelve_prefix62401"],
 ["FOUNDATION_PLAN_SHA256","PREFIX_PLAN_SHA256"],["FOUNDATION_ROOT","PREFIX_ROOT"],
 ["Foundation624","Prefix624"],["foundation624","prefix624"],
 ["PostSeven and Late","Leading3/12"],["PostSeven/Late","Leading3/12"],
 ["POSTSEVEN_LATE_SOURCE_PREPARATION_AND_PRESERVATION_PASS","LEADING_THREE_TWELVE_SOURCE_PREPARATION_AND_PRESERVATION_PASS"],
 [i.oldOuterSha,i.newOuterSha]
 ];
 for(const[a,b]of edits){if(!t.includes(a))throw Error("Unused workflow substitution "+a);t=t.split(a).join(b);}
 const prior="            ${{ github.workspace }}/"+i.config.checkout+"/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPostSevenPrefixRestrictions.lean\n"+
 "            ${{ github.workspace }}/"+i.config.checkout+"/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkFifteenPrefixExclusion.lean\n";
 const now="            ${{ github.workspace }}/"+i.config.checkout+"/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkThreeTwelvePrefixExclusion.lean\n";
 t=once(t,prior,now);
 if(/PostSeven|postseven|Foundation|foundation/.test(t))throw Error("Prior workflow profile residual");
 return{text:t,replacements:edits,sparse_before:block[1],sparse_after:i.paths.map(p=>"            /"+p+"\n").join(""),fallback_before:prior,fallback_after:now};
}
