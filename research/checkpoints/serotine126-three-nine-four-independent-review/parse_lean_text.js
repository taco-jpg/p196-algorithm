function parseReviewLean(text) {
 const marks=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)];
 const declarations=marks.map((m,i)=>{
  const start=m.index,print=text.indexOf("\n#print axioms",start),next=i+1<marks.length?marks[i+1].index:text.length;
  const end=print>=0&&print<next?print:next,whole=text.slice(start,end),split=whole.indexOf(":=");
  if(split<0)throw Error("Declaration without definition: "+m[3]);
  return{name:m[3],private:!!m[1],kind:m[2],start,end,whole,raw:whole.slice(m[0].length,split),body:whole.slice(split+2)};
 });
 function argumentsOf(raw){
  const out=[];let at=0;
  while(at<raw.length){while(/\s/.test(raw[at]||""))at++;if(raw[at]!=="(")break;
   const first=++at;let depth=1;while(at<raw.length&&depth){if(raw[at]==="(")depth++;if(raw[at]===")")depth--;at++;}
   if(depth)throw Error("Open explicit binder");const binder=raw.slice(first,at-1),colon=binder.indexOf(":");if(colon<0)throw Error("Untyped binder");
   out.push(...binder.slice(0,colon).trim().split(/\s+/));
  }return out;
 }
 const examples=[...text.matchAll(/^example\b/gm)].map(m=>{const start=m.index+m[0].length,end=text.indexOf(":=",start);return{raw:text.slice(start,end),body:text.slice(end+2)};});
 return{declarations,argumentsOf,examples,imports:[...text.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),axioms:[...text.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1])};
}
