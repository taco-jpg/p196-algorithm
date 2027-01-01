function buildReader32(before){
let s=before;const regions=[];
function all(label,from,to){let at;let count=0;while((at=s.indexOf(from))>=0){regions.push({label,start_utf16:at,before:from,after:to});s=s.slice(0,at)+to+s.slice(at+from.length);count++;}if(!count)throw Error(label);}
function one(label,from,to){const at=s.indexOf(from);if(at<0||s.indexOf(from,at+1)>=0)throw Error(label);regions.push({label,start_utf16:at,before:from,after:to});s=s.slice(0,at)+to+s.slice(at+from.length);}
all("new reader identifier","addedResult31","addedResult32");
all("new adopted descriptor","adopted_guard31","adopted_guard32");
all("new original labels","Original31","Original32");all("new original lower labels","original31","original32");all("new original schema","GUARD31","GUARD32");
one("four-object result label","Exact one-object original32 copy result","Exact four-object original32 copy result");
one("adoption name","Original32 exact one-admission authority","Original32 exact four-admission authority");
one("adoption status","VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION","VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
one("original comparisons","adoption?.comparisons===1658","adoption?.comparisons===2106");
one("original prior50","adoption?.original_provider_count===49","adoption?.original_provider_count===50");
one("current54","adoption?.provider_count_after_admission===50","adoption?.provider_count_after_admission===54");
one("four admissions","adoption?.source_and_type_admissions?.length===1","adoption?.source_and_type_admissions?.length===4");
one("two rejections","adoption?.rejected_sources?.length===1","adoption?.rejected_sources?.length===2");
one("six consumed","adoption?.consumed?.length===2","adoption?.consumed?.length===6");
one("eleven uninvoked","adoption?.uninvoked?.length===12","adoption?.uninvoked?.length===11");
one("new object bytes","adoption?.new_original_object_bytes===544112","adoption?.new_original_object_bytes===2132680");
one("original inventory counts","{files:245,chunks:532,raw_bytes:12683917,binary_files:13}","{files:315,chunks:698,raw_bytes:16239878,binary_files:20}");
one("unique original blobs","inventory.published_unique_blobs.length===222","inventory.published_unique_blobs.length===279");
one("inventory file count","inventory?.files?.length===245","inventory?.files?.length===315");
all("prior50 labels","prior49 rows","prior50 rows");
one("six entry indices","b?.results?.map(x=>x.index),[0,1]","b?.results?.map(x=>x.index),[0,1,2,3,4,15]");
one("six exact outcomes",'b?.results?.map(x=>x.status),["PASS","REJECTED"]','b?.results?.map(x=>x.status),["PASS","PASS","PASS","REJECTED","REJECTED","PASS"]');
one("eleven uninvoked indices","[2,3,4,5,6,7,8,9,10,11,12,13]","[5,6,7,8,9,10,11,12,13,14,16]");
one("six source invocations","b?.source_compiler_invocations===2","b?.source_compiler_invocations===6");
one("six guard invocations","b?.new_guard_source_compiler_invocations===2","b?.new_guard_source_compiler_invocations===6");
one("four type invocations","b?.imported_type_audit_compiler_invocations===1","b?.imported_type_audit_compiler_invocations===4");
one("four exact original objects","Original32 exact one fresh original object","Original32 exact four fresh original objects");
one("actual nonconsecutive object indices",'index:j,origin:"ORIGINAL_GUARD32_SOURCE_BUILD"','index:p.original_index,origin:"ORIGINAL_GUARD32_SOURCE_BUILD"');
one("315 unique paths","originalMembers.size===245","originalMembers.size===315");
one("preserve latest31 snapshot",'"guard30_consumption_snapshot","saved_affine_snapshot"','"guard30_consumption_snapshot","guard31_consumption_snapshot","saved_affine_snapshot"');
one("source result by original index","qualified0,b?.results?.[j]","qualified0,b?.results?.find(x=>x.index===p.original_index)");
one("indices50 through53","p.index===49+j&&p.original_index===j","p.index===50+j&&p.original_index===[0,1,2,15][j]&&admitted?.index===p.original_index");
one("per-provider original type and audit scope","p.public_type_count===13&&p.ordered_audits.length===11","p.public_type_count===[15,6,7,1][j]&&p.ordered_audits.length===[11,5,4,1][j]");
one("four retained labels","The original32 Growth object fully retained and emitted","The four original32 objects fully retained and emitted");
one("current54 label","Exactly50 prior providers after one original32 Growth copy","Exactly54 prior providers after four original32 copies");
one("current54 readiness","restored.length===50&&ready.size===50","restored.length===54&&ready.size===54");
one("new-scope note","The additional original32 Growth object, its source and complete type-driver text, exact original receipts and streams are read in full. It retains the original13 full types and11 audits without new proof credit, and never uses the original38 payload-omission shortcut.","The four additional original32 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain29 original full types and21 audits without new proof credit. Original source indices0,1,2,15 remain distinct from four-row admission/type order, and none uses the original38 payload-omission shortcut.");
return {source:s,regions};
}
