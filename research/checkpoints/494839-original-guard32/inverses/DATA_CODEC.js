function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function object(v){return v!==null&&typeof v==="object"&&!Array.isArray(v);}
function keyer(a,b){
 for(const k of ["qualified_name","module","name","path"]){
  if(a.concat(b).every(x=>object(x)&&typeof x[k]==="string")&&
     new Set(a.map(x=>x[k])).size===a.length&&new Set(b.map(x=>x[k])).size===b.length)return x=>x[k];
 }return null;
}
function delta(a,b){
 if(same(a,b))return null;
 if(Array.isArray(a)&&Array.isArray(b)){
  const key=keyer(a,b),lookup=key?new Map(a.map((x,i)=>[key(x),i])):null,used=new Set(),items=[];
  for(let j=0;j<b.length;j++){
   const i=key?lookup.get(key(b[j])):(j<a.length?j:undefined);
   if(i===undefined)items.push({added:b[j]});
   else{used.add(i);items.push({from:i,change:delta(a[i],b[j])});}
  }
  return {op:"array",before_length:a.length,after_length:b.length,items,
    removed:a.flatMap((x,i)=>used.has(i)?[]:[{index:i,value:x}])};
 }
 if(object(a)&&object(b)){
  const fields={};for(const k of new Set(Object.keys(a).concat(Object.keys(b)))){
   if(!Object.hasOwn(a,k))fields[k]={op:"added",value:b[k]};
   else if(!Object.hasOwn(b,k))fields[k]={op:"removed",value:a[k]};
   else{const d=delta(a[k],b[k]);if(d!==null)fields[k]=d;}
  }
  return {op:"object",before_keys:Object.keys(a),after_keys:Object.keys(b),fields};
 }
 return {op:"replace",before:a,after:b};
}
function applyDelta(value,d,reverse=false){
 if(d===null)return value;
 if(d.op==="replace"){
  const expected=reverse?d.after:d.before;if(!same(value,expected))throw Error("replacement input");
  return reverse?d.before:d.after;
 }
 if(d.op==="object"){
  const out={},keys=reverse?d.before_keys:d.after_keys;
  if(!object(value))throw Error("object input");
  for(const k of keys){const e=d.fields[k];
   if(!e)out[k]=value[k];
   else if(e.op==="added"){if(!reverse)out[k]=e.value;}
   else if(e.op==="removed"){if(reverse)out[k]=e.value;}
   else out[k]=applyDelta(value[k],e,reverse);
  }return out;
 }
 if(d.op==="array"){
  if(!Array.isArray(value)||value.length!==(reverse?d.after_length:d.before_length))throw Error("array input");
  if(!reverse)return d.items.map(x=>Object.hasOwn(x,"added")?x.added:applyDelta(value[x.from],x.change,false));
  const out=new Array(d.before_length);
  for(let j=0;j<d.items.length;j++){const x=d.items[j];if(Object.hasOwn(x,"from"))out[x.from]=applyDelta(value[j],x.change,true);}
  for(const x of d.removed)out[x.index]=x.value;
  if(out.some(x=>x===undefined))throw Error("incomplete inverse");return out;
 }
 throw Error("unknown structured delta");
}
