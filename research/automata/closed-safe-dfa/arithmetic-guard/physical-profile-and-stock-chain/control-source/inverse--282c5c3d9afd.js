function makeGuard26Inverse(component,before,after,operations,H){
 let s=before;
 for(const r of operations){if(s.slice(r.offset_utf16,r.offset_utf16+r.before.length)!==r.before)throw Error(component+" forward coordinate");s=s.slice(0,r.offset_utf16)+r.after+s.slice(r.offset_utf16+r.before.length);}
 if(s!==after)throw Error(component+" forward whole");
 for(const r of operations.slice().reverse()){if(s.slice(r.offset_utf16,r.offset_utf16+r.after.length)!==r.after)throw Error(component+" reverse coordinate");s=s.slice(0,r.offset_utf16)+r.before+s.slice(r.offset_utf16+r.after.length);}
 if(s!==before)throw Error(component+" reverse whole");
 return{schema:"P196_GUARD26_COMPLETE_COMPONENT_INVERSE_V1",component,parent:H.textPin(before),previous:{...H.textPin(before),text:before},current:{...H.textPin(after),text:after},offset_unit:"UTF16_SEQUENTIAL_INTERMEDIATE",operations,forward_and_reverse_exact:true,execution_by_author:0};
}
