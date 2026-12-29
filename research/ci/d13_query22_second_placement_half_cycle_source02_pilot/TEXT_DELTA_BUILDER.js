function makeExactTextDelta(name,before,replacements,baseline,currentPath){
 let text=before;const regions=[];
 for(const [oldValue,newValue,label]of replacements){if(oldValue===newValue)continue;let from=0,found=0;while(true){const i=text.indexOf(oldValue,from);if(i<0)break;regions.push({index:i,old:oldValue,new:newValue,label});text=text.slice(0,i)+newValue+text.slice(i+oldValue.length);from=i+newValue.length;found++;}if(!found)throw Error("Missing exact donor region: "+label);}
 let inverse=text;for(const r of [...regions].reverse()){if(inverse.slice(r.index,r.index+r.new.length)!==r.new)throw Error("Inverse mismatch");inverse=inverse.slice(0,r.index)+r.old+inverse.slice(r.index+r.new.length);}
 if(inverse!==before)throw Error("Whole inverse mismatch");
 const id=eval("("+load("row41_bounded_utf8_identity_function")+")")(text),current={...id,path:currentPath};
 return {text,current,delta:{schema:"p196.exact-control-source-delta.v1",role:name,index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline,current,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false}};
}
