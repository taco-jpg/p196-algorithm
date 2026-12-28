function buildRemaining28Source03Workflow(before,input){
 let out=before;const edits=[];
 function replaceAllExact(old,value,label){if(old===value)return;let found=0;for(let index=out.indexOf(old);index!==-1;index=out.indexOf(old,index+value.length)){edits.push({index,old,new:value,label});out=out.slice(0,index)+value+out.slice(index+old.length);found++;}if(!found)throw Error("Missing workflow operand "+label);}
 const indent=t=>t.replace(/\n$/,"").split("\n").map(s=>"          "+s).join("\n");
 replaceAllExact(indent(input.baseline_checkout_text),indent(input.checkout_text),"whole exact depth38 checkout");
 replaceAllExact(indent(input.baseline_preflight_text),indent(input.preflight_text),"whole exact current publication preflight");
 replaceAllExact(input.baseline_package,input.config.package,"fresh package");
 replaceAllExact(input.baseline_output,input.config.output_prefix,"fresh branch workflow output and report");
 for(const [old,value,label]of input.identity_replacements)replaceAllExact(old,value,label);
 let inverse=out;for(const e of edits.slice().reverse()){if(inverse.slice(e.index,e.index+e.new.length)!==e.new)throw Error("Workflow inverse operand");inverse=inverse.slice(0,e.index)+e.old+inverse.slice(e.index+e.new.length);}
 if(inverse!==before)throw Error("Whole workflow inverse");
 if(!out.includes(indent(input.checkout_text))||!out.includes(indent(input.preflight_text)))throw Error("Embedded source mismatch");
 return{text:out,edits,forward_exact:true,inverse_exact:true};
}
