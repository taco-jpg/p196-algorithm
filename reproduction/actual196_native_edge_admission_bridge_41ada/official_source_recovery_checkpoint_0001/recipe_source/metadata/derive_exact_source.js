function deriveExactSource(input,changes,H,origin) {
 let current=input;const operations=[];
 for(const c of changes){if(typeof c.from!=="string"||!c.from||typeof c.to!=="string"||c.from===c.to)throw Error("Exact nonempty source edit");const count=current.split(c.from).length-1;if(count<1||(c.count!==undefined&&count!==c.count))throw Error("Occurrence "+c.label+": "+count);current=current.split(c.from).join(c.to);operations.push({label:c.label,from:c.from,to:c.to,count});}
 let inverse=current;for(const c of [...operations].reverse()){const count=inverse.split(c.to).length-1;if(count!==c.count)throw Error("Inverse occurrence "+c.label+": "+count);inverse=inverse.split(c.to).join(c.from);}if(inverse!==input)throw Error("Inverse bytes");
 return{output:current,derivation:{schema:"p196-exact-source-derivative-v1",input:H(input),output:H(current),operations,operation_count:operations.length,substitution_count:operations.reduce((n,x)=>n+x.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0,subject_calls:0,...origin}};
}
