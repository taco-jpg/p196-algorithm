(function deriveQ13Source02(B,G){
"use strict";
const input=JSON.parse(B.inputs);
const before=B.oldSource;
if(G.textPin(before).git_blob!==input.old_source.git_blob)throw Error("old source identity");
const edits=[
 {name:"unused_private_parameter_name",old:"    (exit19 : L 19 5=0) (exit21 : L 21 5=0)\n    (start : (A 17 2=8 ∨ A 17 2=9)",new:"    (_exit19 : L 19 5=0) (exit21 : L 21 5=0)\n    (start : (A 17 2=8 ∨ A 17 2=9)"},
 {name:"accepted_even_terminal_namespace",old:"    have ht := even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)",new:"    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)"}
];
let current=before;const groups=[];
for(const e of edits){
 const pos=current.indexOf(e.old);
 if(pos<0||current.indexOf(e.old,pos+1)!==-1)throw Error("nonunique "+e.name);
 groups.push({...e,offset_utf16:pos,old_bytes:G.textPin(e.old).bytes,new_bytes:G.textPin(e.new).bytes});
 current=current.slice(0,pos)+e.new+current.slice(pos+e.old.length);
}
let inverse=current;
for(const e of [...groups].reverse()){
 if(inverse.slice(e.offset_utf16,e.offset_utf16+e.new.length)!==e.new)throw Error("inverse selected region");
 inverse=inverse.slice(0,e.offset_utf16)+e.old+inverse.slice(e.offset_utf16+e.new.length);
}
if(inverse!==before)throw Error("complete inverse");
const inverseDoc={
 schema:"p196.e8-thirteen-late-carry-source02.exact-source-inverse.v1",
 status:"SOURCE_ONLY_UNCOMPILED",
 before:G.textPin(before),after:G.textPin(current),
 group_count:groups.length,offset_convention:"Sequential UTF16 offsets against the prior intermediate source; reverse in reverse order.",
 groups,full_forward_equal:true,full_reverse_equal:true,
 scope:{public_types_changed:0,imports_changed:0,options_changed:0,accepted_records_changed:0,new_axioms:0,compiler_invocations:0},
 diagnosis:input.diagnostic,
 private_parameter:"Only the unused private binder name gains an underscore. Its type and position, every actual exit19 derivation and all callers remain unchanged.",
 terminal_supplier:"The exact accepted public theorem is selected by its complete namespace; all arguments and actual-row equations remain unchanged."
};
return{source:current,inverse:JSON.stringify(inverseDoc,null,2)+"\n"};
})
