(function PreparationDerivationToolsV2(){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function py(v){return JSON.stringify(v,null,4).replace(/"(?:\\.|[^"\\])*"|\b(?:true|false|null)\b/g,m=>m[0]==='"'?m:({true:"True",false:"False",null:"None"})[m]);}
 function assignment(text,name){
  const re=new RegExp("^"+name+" = ","gm"),all=[...text.matchAll(re)];
  if(all.length!==1)throw Error("one assignment "+name);
  const start=all[0].index+all[0][0].length;let q=null,escape=false,stack=[],i=start;
  for(;i<text.length;i++){
   const ch=text[i];if(q){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch===q)q=null;continue;}
   if(ch==='"'||ch==="'"){q=ch;continue;}
   if("[({".includes(ch))stack.push(ch);
   else if("])}".includes(ch)){if(!stack.length)throw Error("unbalanced "+name);stack.pop();if(!stack.length){i++;break;}}
   else if(ch==="\n"&&!stack.length)break;
  }
  if(q||stack.length)throw Error("unterminated "+name);
  return{start,end:i,text:text.slice(start,i)};
 }
 function editor(original){
  let text=original;const groups=[];
  function replace(label,before,after,expected){
   if(!before)throw Error("empty region "+label);const positions=[];let p=0;
   while((p=text.indexOf(before,p))!==-1){positions.push(p);p+=before.length;}
   if(!positions.length||(expected!==undefined&&positions.length!==expected))throw Error("count "+label+" "+positions.length+"/"+expected);
   const afterpos=positions.map((p,i)=>p+i*(after.length-before.length));
   for(const p of [...positions].reverse())text=text.slice(0,p)+after+text.slice(p+before.length);
   groups.push({label,before,after,before_offsets:positions,after_offsets:afterpos,count:positions.length});return api;
  }
  const api={replace,assign(label,name,value){const r=assignment(text,name);return replace(label,r.text,py(value),1);},get(){return text;},finish(){return{text,groups};}};return api;
 }
 function apply(text,groups,reverse=false){
  for(const g of reverse?[...groups].reverse():groups){
   const from=reverse?g.after:g.before,to=reverse?g.before:g.after,at=reverse?g.after_offsets:g.before_offsets;
   for(const p of [...at].reverse()){if(text.slice(p,p+from.length)!==from)throw Error("exact region "+g.label);text=text.slice(0,p)+to+text.slice(p+from.length);}
  }return text;
 }
 function jsonDelta(a,b,path=[]){
  if(same(a,b))return[];
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>{
    const ap=Object.hasOwn(a,k),bp=Object.hasOwn(b,k);
    return ap&&bp?jsonDelta(a[k],b[k],[...path,k]):[{path:[...path,k],before_present:ap,after_present:bp,...(ap?{before:a[k]}:{}),...(bp?{after:b[k]}:{})}];
   });
  }return[{path,before_present:true,after_present:true,before:a,after:b}];
 }
 return{py,assignment,editor,apply,jsonDelta};
})()