function decodeFresh51Comparisons(encodedText,deltaText){
 const encoded=JSON.parse(encodedText),delta=JSON.parse(deltaText);
 const values=encoded.values.map(x=>JSON.parse(x));
 const before={...encoded.template};
 before.checks=encoded.records.map(([label,pass,a,e])=>({label,pass,actual:values[a],expected:values[e]}));
 before.failures=encoded.failure_indices.map(i=>before.checks[i]);
 const blocks=new Map(delta.replacement_blocks.map(b=>[b.index,b]));
 const after={...before,status:delta.current_status,counts:delta.current_counts};
 after.checks=before.checks.flatMap((r,i)=>{const b=blocks.get(i);if(!b)return[r];if(JSON.stringify(b.old)!==JSON.stringify(r))throw Error("namespace delta base mismatch");return b.replacement;});
 after.failures=delta.failures;
 return{before:JSON.stringify(before,null,2)+"\n",current:JSON.stringify(after,null,2)+"\n"};
}
