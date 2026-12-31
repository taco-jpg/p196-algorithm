function rightSpineFields(body,mask){
 const s=mask(body).trim();
 function split(t){
  t=t.trim();const stack=[];
  if(t.startsWith("∃")){
   let cut=-1;
   for(let i=1;i<t.length;i++){const x=t[i];if("([{⟨".includes(x))stack.push(x);else if(")]}⟩".includes(x))stack.pop();else if(x===","&&!stack.length){cut=i;break;}}
   if(cut<0)throw Error("no existential comma");
   const names=t.slice(1,cut).trim().split(/\s+/);if(!names.every(n=>/^[A-Za-z_]\w*$/.test(n)))throw Error("unsupported existential binder");
   return names.map(name=>({kind:"exists",name})).concat(split(t.slice(cut+1)));
  }
  for(let i=0;i<t.length;i++){const x=t[i];if("([{⟨".includes(x))stack.push(x);else if(")]}⟩".includes(x))stack.pop();else if(x==="∧"&&!stack.length)return [{kind:"field",text:t.slice(0,i).trim()}].concat(split(t.slice(i+1)));}
  return [{kind:"field",text:t}];
 }
 return split(s);
}
function proofTupleNames(body,marker,last=false){
 const start=last?body.lastIndexOf(marker):body.indexOf(marker);if(start<0)throw Error("tuple marker missing");const open=body.indexOf("⟨",start),close=body.indexOf("⟩",open);if(open<0||close<0)throw Error("tuple missing");
 const text=body.slice(open+1,close);if(/[⟨⟩]/.test(text))throw Error("nested tuple");
 return text.split(",").map(x=>x.trim());
}
