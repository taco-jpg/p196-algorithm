function applyExactMetadataEdits(parent, edits, describe) {
 let text=parent; const operations=[];
 for(const [before,after] of edits){if(before===after)continue;const count=text.split(before).length-1;if(!count)continue;const next=text.split(before).join(after);operations.push({before,after,occurrences:count});text=next;}
 let reversed=text;for(const op of operations.slice().reverse()){const n=reversed.split(op.after).length-1;if(n!==op.occurrences)throw Error("Ambiguous inverse "+op.before);reversed=reversed.split(op.after).join(op.before);}
 if(reversed!==parent)throw Error("Exact inverse differs");
 return {text,derivation:{schema:"p196-exact-literal-source-derivation-v1",parent:describe(parent),output:describe(text),operations,operation_count:operations.length,substitutions:operations.reduce((s,x)=>s+x.occurrences,0),forward_exact:true,inverse_exact:true,subject_calls:0}};
}
