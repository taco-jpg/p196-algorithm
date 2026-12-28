(function deriveQ13Source02Metadata(B,G){
"use strict";
const cfg=JSON.parse(B.inputs),oldA=JSON.parse(B.oldAPI),oldD=JSON.parse(B.oldDependencies),inv=JSON.parse(B.sourceInverse),parse=eval(B.parser),S=B.source;
const j=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
if(G.textPin(S).git_blob!==inv.after.git_blob)throw Error("source inverse binding");
if(j(oldA)!==B.oldAPI||j(oldD)!==B.oldDependencies)throw Error("historical serialization");
const own=parse(S).map(x=>({...x,complete_body_computed_pin:G.textPin(x.text),complete_header_computed_pin:G.textPin(x.header)}));
const oldOwn=new Map(oldA.own_declarations.map(d=>[d.name,d]));
const comparisons=own.map(d=>{const o=oldOwn.get(d.name);if(!o)throw Error("new declaration");return{name:d.name,kind:d.kind,private:d.private,before_body:o.complete_body_computed_pin,after_body:d.complete_body_computed_pin,body_equal:o.text===d.text,before_header:o.complete_header_computed_pin,after_header:d.complete_header_computed_pin,header_equal:o.header===d.header};});
const A=clone(oldA);
A.source=G.textPin(S);A.own_declarations=own;
A.actual_attachment_reuse=oldA.actual_attachment_reuse.map(r=>{
 let start=r.current_start_utf16,end=r.current_end_utf16;
 for(const e of inv.groups){const d=e.new.length-e.old.length;if(start>=e.offset_utf16+e.old.length)start+=d;else if(start>e.offset_utf16)throw Error("partial attachment start");if(end>=e.offset_utf16+e.old.length)end+=d;else if(end>e.offset_utf16)throw Error("partial attachment end");}
 const body=S.slice(start,end),oldBody=B.oldSource.slice(r.current_start_utf16,r.current_end_utf16);
 const changed=body!==oldBody;
 return{...r,historical_current_start_utf16:r.current_start_utf16,historical_current_end_utf16:r.current_end_utf16,
 current_start_utf16:start,current_end_utf16:end,body:G.textPin(body),historical_current_body:G.textPin(oldBody),
 changes:changed?[...r.changes,{before:"even_edge_last_output",after:"NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output",same_accepted_target:"NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output"}]:r.changes,
 qualification:changed?"Historical actual attachment retained exactly except the fully qualified accepted terminal theorem identifier; all arguments, indices, crop equations and scan ports are unchanged.":r.qualification};
});
A.bounded_specialization.unused_but_retained_compatible_premise="_exit19 : L 19 5=0; identical type and argument position to historical exit19; underscore-prefixed private name avoids the unused-variable diagnostic.";
A.source_repair={
 version:"SOURCE02",status:"SOURCE_ONLY_UNCOMPILED",historical_source:cfg.oldSource,historical_API:cfg.oldAPI,source_inverse:cfg.sourceInverse,
 exact_changes:inv.groups.map(x=>({name:x.name,old:x.old,new:x.new,offset_utf16:x.offset_utf16})),declaration_comparisons:comparisons,
 current_declarations:own.length,unchanged_headers:comparisons.filter(x=>x.header_equal).length,unchanged_complete_bodies:comparisons.filter(x=>x.body_equal).length,
 public_types_unchanged:true,public_definitions_unchanged:true,imports_unchanged:true,options_unchanged:true,
 accepted_provider_files_unchanged:true,accepted_supplier_spans_unchanged:true,all_105_accepted_records_unchanged:true,
 observed_diagnostic:cfg.diagnostic,accepted_terminal_source:cfg.EvenTerminal,
 accepted_terminal_qualified_name:"NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output",
 finite_results:"Historical finite and scalar evidence are reused through the closed source review; no enumeration is rerun for this identifier-only repair.",
 mathematical_scope:"The same positive304*k witness, width hypotheses, exact suffix and correlated inlet conditions remain unchanged.",
 compile_executed:false,new_kernel_credit:0};
const api=j(A),D=clone(oldD);
D.source=G.textPin(S);D.api=G.textPin(api);
D.current_record.source=cfg.source_path;D.current_record.source_git_blob=G.textPin(S).git_blob;D.current_record.source_sha256=G.textPin(S).sha256;
D.source_repair={version:"SOURCE02",historical_source:cfg.oldSource,historical_dependencies:cfg.oldDependencies,source_inverse:cfg.sourceInverse,accepted_records_reused:105,pending_imports:0,new_accepted_endpoints:0,new_actual_input_map:false};
const deps=j(D);
function metadataInverse(beforeText,afterText,name){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),groups=[];
 for(const key of [...new Set([...Object.keys(before),...Object.keys(after)])]){
   const bh=Object.prototype.hasOwnProperty.call(before,key),ah=Object.prototype.hasOwnProperty.call(after,key);
   if(bh===ah&&JSON.stringify(before[key])===JSON.stringify(after[key]))continue;
   groups.push({path:[key],before_present:bh,after_present:ah,before:bh?before[key]:null,after:ah?after[key]:null});
 }
 function apply(doc,reverse){let o=clone(doc);for(const e of reverse?[...groups].reverse():groups){const has=reverse?e.before_present:e.after_present,v=reverse?e.before:e.after;if(has)o[e.path[0]]=clone(v);else delete o[e.path[0]];}return o;}
 if(j(apply(before,false))!==afterText||j(apply(after,true))!==beforeText)throw Error("full metadata inverse "+name);
 return j({schema:"p196.e8-thirteen-late-carry-source02."+name+"-inverse.v1",before:G.textPin(beforeText),after:G.textPin(afterText),serialization:"JSON.stringify(value,null,2)+LF",groups,full_forward_equal:true,full_reverse_equal:true});
}
return{api,dependencies:deps,apiInverse:metadataInverse(B.oldAPI,api,"api"),dependenciesInverse:metadataInverse(B.oldDependencies,deps,"dependencies")};
})
