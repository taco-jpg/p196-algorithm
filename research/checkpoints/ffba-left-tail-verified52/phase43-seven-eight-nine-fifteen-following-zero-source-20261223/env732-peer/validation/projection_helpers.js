(T=>{
const splitAnd=function splitAnd(input){const s=T.strip(input);let round=0,square=0,brace=0;for(let i=0;i<s.length;i++){const c=s[i];if(c==="(")round++;else if(c===")")round--;else if(c==="[")square++;else if(c==="]")square--;else if(c==="{")brace++;else if(c==="}")brace--;else if(c==="∧"&&!round&&!square&&!brace)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return null;};
const project=function project(s,path){for(const step of path){const a=splitAnd(s);if(!a)throw Error("Expected conjunction at projection "+path.join("."));s=a[step-1];}return T.strip(s);};
const arrowTail=function arrowTail(s){s=T.strip(s);let dep=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))dep++;else if(")]}".includes(s[i]))dep--;else if(s[i]==="→"&&!dep)return T.strip(s.slice(i+1));}throw Error("Missing outer arrow");};
const rhs=d=>d.complete.slice(d.complete.indexOf(":=")+2).trim();
const existsFields=function existsFields(s){s=T.strip(s);if(!s.startsWith("∃"))throw Error("Expected exists");let dep=0;for(let i=1;i<s.length;i++){if("([{".includes(s[i]))dep++;else if(")]}".includes(s[i]))dep--;else if(s[i]===","&&!dep)return{binders:s.slice(1,i).trim(),fields:T.andParts(s.slice(i+1))};}throw Error("Missing exists comma");};
return{splitAnd,project,arrowTail,rhs,existsFields};
})
