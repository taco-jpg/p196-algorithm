function fields(input){
 const s=input.replace(/\/-[\s\S]*?-\//g," ").trim();
 if(s.startsWith("∃ ")){let depth=0,at=-1;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(s[i]===","&&depth===0){at=i;break;}}if(at<0)throw Error("existential");const names=s.slice(1,at).trim().split(/\s+/);return names.map(x=>({exists:x})).concat(fields(s.slice(at+1)));}
 let depth=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(s[i]==="∧"&&depth===0)return[{field:s.slice(0,i).trim()}].concat(fields(s.slice(i+1)));}
 return [{field:s}];
}