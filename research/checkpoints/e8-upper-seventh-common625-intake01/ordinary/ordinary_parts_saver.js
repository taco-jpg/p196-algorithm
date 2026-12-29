async function preserve627Parts(role,text,partLimit=280000){
 const F=eval(load("F627_helperSource")),save=eval("("+load("F627_saveSource")+")"),whole=F.G.textPin(text),parts=[];
 for(let start=0,index=0;start<text.length;index++){let end=Math.min(start+partLimit,text.length);if(end<text.length&&/[\uD800-\uDBFF]/.test(text[end-1]))end--;const pin=await save(role+"_part_"+index,text.slice(start,end));parts.push({index,start_utf16:start,end_utf16:end,pin});start=end;}
 const index={schema:"p196.e8-common627-complete-ordinary-parts.v1",role,whole_computed_pin:whole,whole_remote_object_not_created:true,whole_get_or_create_forbidden:true,parts,instructions:"Concatenate exact ordered text parts and verify complete Git, SHA256 and byte identity; never fetch or create the computed standalone whole."};
 const ip=await save(role+"_parts_index",JSON.stringify(index,null,2)+"\n");
 F.register(role+"_reconstructed",text,whole,"RECONSTRUCTED_FROM_VERIFIED_ORDERED_PARTS_NO_STANDALONE_GET_OR_CREATE");
 store("F627_parts_"+role,index);return{index:ip,whole,part_count:parts.length};
}