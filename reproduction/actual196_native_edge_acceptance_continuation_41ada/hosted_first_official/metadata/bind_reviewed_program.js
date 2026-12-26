function bindReviewedProgram(parent,values) {
 const lines=parent.match(/[^\n]*\n|[^\n]+$/g)||[],edits=[],seen=new Set();
 for(const line of lines){let next=line;for(const [token,value]of Object.entries(values))if(next.includes(token))next=next.split(token).join(String(value));if(next!==line&&!seen.has(line)){const from="\n"+line,to="\n"+next;edits.push({from,to,count:parent.split(from).length-1});seen.add(line);}}
 let result=parent;for(const e of edits){if(e.count<1||result.split(e.from).length-1!==e.count)throw Error("Anchored forward multiplicity");result=result.split(e.from).join(e.to);}
 let inverse=result;for(const e of [...edits].reverse()){if(inverse.split(e.to).length-1!==e.count)throw Error("Anchored inverse multiplicity");inverse=inverse.split(e.to).join(e.from);}
 if(inverse!==parent)throw Error("Exact inverse mismatch");
 return {result,edits,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),exact_forward:true,exact_inverse:true};
}
