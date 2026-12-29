function deriveSavedOriginalReassemblers(input,G){
 const derive=function derivePositionedText(base,edits,G){
 if(typeof base!=="string"||!Array.isArray(edits)||!G||typeof G.textPin!=="function")throw Error("Complete source, selected spans and integrity helper required");
 const selected=edits.map((e,index)=>({...e,index})).sort((a,b)=>a.start_utf16-b.start_utf16||a.end_utf16-b.end_utf16);
 let oldAt=0,newAt=0,current="",previousEnd=0;const groups=[];
 for(const e of selected){
  if(!Number.isInteger(e.start_utf16)||!Number.isInteger(e.end_utf16)||e.start_utf16<previousEnd||e.end_utf16<e.start_utf16||e.end_utf16>base.length)throw Error("Overlapping or invalid edit span: "+e.id);
  if(typeof e.before!=="string"||typeof e.after!=="string"||base.slice(e.start_utf16,e.end_utf16)!==e.before)throw Error("Exact old span mismatch: "+e.id);
  if(e.before===e.after)throw Error("No-op group is not a disclosed change: "+e.id);
  const unchanged=base.slice(oldAt,e.start_utf16);current+=unchanged;newAt+=unchanged.length;
  groups.push({id:e.id,kind:e.kind??"fixed_text",baseline_start_utf16:e.start_utf16,baseline_end_utf16:e.end_utf16,current_start_utf16:newAt,current_end_utf16:newAt+e.after.length,before:e.before,after:e.after,before_pin:G.textPin(e.before),after_pin:G.textPin(e.after)});
  current+=e.after;newAt+=e.after.length;oldAt=e.end_utf16;previousEnd=e.end_utf16;
 }
 current+=base.slice(oldAt);
 let reversed=current;for(const e of [...groups].reverse()){
  if(reversed.slice(e.current_start_utf16,e.current_end_utf16)!==e.after)throw Error("Selected current span mismatch: "+e.id);
  reversed=reversed.slice(0,e.current_start_utf16)+e.before+reversed.slice(e.current_end_utf16);
 }
 if(reversed!==base)throw Error("Complete inverse did not recover baseline bytes");
 let forwarded=base;for(const e of [...groups].reverse()){
  if(forwarded.slice(e.baseline_start_utf16,e.baseline_end_utf16)!==e.before)throw Error("Selected baseline span mismatch");
  forwarded=forwarded.slice(0,e.baseline_start_utf16)+e.after+forwarded.slice(e.baseline_end_utf16);
 }
 if(forwarded!==current)throw Error("Complete forward derivation mismatch");
 return {source:current,inverse:{schema:"p196.e8-exact-positioned-text-inverse.v1",baseline:G.textPin(base),current:G.textPin(current),groups,forward_full_bytes_equal:true,reverse_full_bytes_equal:true,scope:"Selected UTF-16 spans; unselected prefix occurrences retained verbatim."}};
};
 function edits(text,groups){const out=[];for(const group of groups){let start=0,count=0;while(true){const at=text.indexOf(group.before,start);if(at<0)break;out.push({id:group.id+"_"+count,kind:"fixed_original_identity",start_utf16:at,end_utf16:at+group.before.length,before:group.before,after:group.after});start=at+group.before.length;count++;}if(count!==group.count)throw Error("Exact selected occurrence count: "+group.id);}return out;}
 return {upper:derive(input.baseline,edits(input.baseline,input.upper_groups),G),seventh:derive(input.baseline,edits(input.baseline,input.seventh_groups),G)};
}
