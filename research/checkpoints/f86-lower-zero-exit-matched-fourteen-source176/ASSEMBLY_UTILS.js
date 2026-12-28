function declaration(text,name){
 const start=text.indexOf("theorem "+name+"\n"); if(start<0)throw new Error("Missing theorem "+name);
 const begin=start+("theorem "+name).length;let depth=0,colon=-1;
 for(let i=begin;i<text.length;i++){const ch=text[i];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){colon=i;break;}}
 const proof=text.indexOf(" := by",colon);if(colon<0||proof<0)throw new Error("Bad theorem boundary "+name);
 const telescope=text.slice(begin,colon),args=[];depth=0;let group=-1;
 for(let i=0;i<telescope.length;i++){const ch=telescope[i];if(ch==="("){if(depth===0)group=i+1;depth++;}else if(ch===")")depth--;else if(ch===":"&&depth===1&&group>=0){args.push(...telescope.slice(group,i).trim().split(/\s+/));group=-1;}}
 return {start,colon,proof,telescope,conclusion:text.slice(colon+1,proof).trim(),args};
}
function literal(text){
 text=text.replace(/\bMatched A V (\([^()]+\)|[A-Za-z0-9_]+) ([A-Za-z0-9_]+)/g,(_,i,b)=>"(A "+i+" = "+b+" + 9 * carry A (V - "+i+") ∧ carry A ("+i+" + 1) = carry A (V - "+i+"))");
 for(const [name,low,high]of [["LowerMismatch","1","0"],["UpperMismatch","0","1"]]){
  text=text.replace(new RegExp("\\b"+name+" A V (\\([^()]+\\)|[A-Za-z0-9_]+)","g"),(_,i)=>"(A "+i+" = 9 ∧ carry A ("+i+" + 1) = "+low+" ∧ carry A (V - "+i+") = "+high+")");
 }
 if(/\b(?:Matched|LowerMismatch|UpperMismatch)\b/.test(text))throw new Error("Unexpanded ancestor predicate");
 return text;
}
return {declaration,literal};